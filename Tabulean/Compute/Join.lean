import Tabulean.Compute.GroupBy

/-! Hash join (inner / left) por uma coluna-chave de cada lado.

* Lado direito: agrupa as linhas por chave (tabela hash de `GroupBy`), e ordena as linhas
  por grupo de forma estável (counting sort) — cada chave aponta para um intervalo de linhas
  em ordem crescente.
* Lado esquerdo: para cada linha, procura a chave; emite os pares (linha esquerda, linha
  direita) **na ordem das linhas da esquerda e, dentro delas, das da direita**. No left join,
  linhas sem par saem com o lado direito nulo. Chaves nulas nunca casam (como polars).
* O resultado tem schema `σ ++ τ` (colunas da esquerda e depois as da direita, inclusive a
  chave direita), sem renomear: nomes iguais nos dois lados ficam repetidos, e o escritor Parquet
  os recusa. O `join` da API acrescenta o sufixo `_right`.

Semântica (especificação em `Tests/MemCheck.lean`, `joinSpec`):
`inner = [(i, j) | i ← esquerda, j ← direita, kᵢ = kⱼ ≠ null]` (compreensão de listas, nessa
ordem); left = idem, com `(i, null)` quando não há `j`.
**Dívida de prova**: sem teorema; teste diferencial contra `joinSpec` e checksum contra polars. -/

namespace Tabulean
open Raw Hash

namespace Cols
/-- Concatena as colunas de dois schemas. -/
def append : {σ τ : Schema} → {n : Nat} → Cols σ n → Cols τ n → Cols (σ ++ τ) n
  | [], _, _, .nil, b => b
  | _ :: _, _, _, .cons nm c rest, b => .cons nm c (append rest b)

theorem row_append {σ τ : Schema} {n : Nat} (a : Cols σ n) (b : Cols τ n) (i : Fin n) :
    Row.splitL σ ((append a b).row i) = a.row i ∧ Row.splitR σ ((append a b).row i) = b.row i := by
  induction a with
  | nil => exact ⟨rfl, rfl⟩
  | cons nm c rest ih => exact ⟨congrArg (Prod.mk _) (ih b i).1, (ih b i).2⟩
end Cols

namespace Column
variable {t : DType} {n : Nat}

/-- Gather com índice opcional: linha `j` é `c[idx j]` se `ok j`, senão nula. -/
@[specialize] def gatherOpt {m : Nat} (c : Column t n) (idx : Fin m → Fin n) (ok : Fin m → Bool)
    (h : m * 8 < USize.size) : Column t m :=
  { data := t.gather c.data idx h,
    valid := some (Bitmap.ofFn m (fun j => ok j && c.validAt (idx j)) h) }

theorem get_gatherOpt {m : Nat} (c : Column t n) (idx : Fin m → Fin n) (ok : Fin m → Bool) (h) (j : Fin m) :
    (c.gatherOpt idx ok h).get j = if ok j then c.get (idx j) else none := by
  rw [get_eq_validAt (c := c)]
  simp only [gatherOpt, get, Bitmap.get_ofFn, DType.load_gather]
  cases ok j <;> cases c.validAt (idx j) <;> rfl

/-- Chaves de 64 bits (ver `DType.sortKey`) materializadas num buffer. -/
def keyBuf (c : Column t n) (h : n * 8 < USize.size) : Option ByteArray :=
  match t, c.data with
  | .bool, d => some (Buf.ofFn (α := UInt64) n (fun i => DType.keyBool d i) h).bytes
  | .int32, d => some (Buf.ofFn (α := UInt64) n (fun i => DType.keyI32 d i) h).bytes
  | .int64, d => some (Buf.ofFn (α := UInt64) n (fun i => DType.keyI64 d i) h).bytes
  | .float64, d => some (Buf.ofFn (α := UInt64) n (fun i => DType.keyF64 d i) h).bytes
  | .float32, d => some (Buf.ofFn (α := UInt64) n (fun i => DType.keyF32 d i) h).bytes
  | .timestamp, d => some (Buf.ofFn (α := UInt64) n (fun i => DType.keyI64 d i) h).bytes
  | .utf8, _ => none  -- strings: sem chave de 64 bits exata; use o join de referência da API

end Column

namespace Cols
/-- `gatherOpt` em todas as colunas; colunas de `n = 0` linhas viram só nulos. -/
@[specialize] def gatherOpt : {σ : Schema} → {n m : Nat} → Cols σ n → (Fin m → Option (Fin n)) →
    (Fin m → Bool) → m * 8 < USize.size → Cols σ m
  | [], _, _, .nil, _, _, _ => .nil
  | _ :: _, n, m, .cons nm c rest, idx, ok, h =>
    let c' := if hn : 0 < n then
        c.gatherOpt (fun j => (idx j).getD ⟨0, hn⟩) ok h
      else Column.ofFn m (fun _ => none) h
    .cons nm c' (gatherOpt rest idx ok h)
end Cols

namespace Join

/-- Reinsere os grupos `[g, ng)` exceto `skip` (grupo nulo). -/
def rehashSkip (keys : ByteArray) (g ng skip : USize) (mask : USize) (slots : ByteArray) : ByteArray :=
  if g < ng then
    if g == skip then rehashSkip keys (g + 1) ng skip mask slots
    else
      let k := rd64 keys g
      let p := probe slots keys k ((mix k).toUSize &&& mask) mask (mask.toNat + 1)
      rehashSkip keys (g + 1) ng skip mask (wr32 slots p (g + 1).toUInt32)
  else slots
termination_by ng.toNat - g.toNat
decreasing_by
  all_goals (have h : g < ng := by assumption
             rw [usize_toNat_succ g ng h]; have := USize.lt_iff_toNat_lt.mp h; omega)

/-- Contagem por grupo das linhas direitas. -/
def counts (gids : ByteArray) (r nr : USize) (cnt : ByteArray) : ByteArray :=
  if r < nr then
    let g := (rd32 gids r).toUSize
    counts gids (r + 1) nr (wr32 cnt g (rd32 cnt g + 1))
  else cnt
termination_by nr.toNat - r.toNat
decreasing_by
  have h : r < nr := by assumption
  rw [usize_toNat_succ r nr h]; have := USize.lt_iff_toNat_lt.mp h; omega

/-- Prefixos exclusivos (u32) de `cnt[0..ng)` → `off[0..ng]`. -/
def offsets (cnt : ByteArray) (g ng : USize) (acc : UInt32) (off : ByteArray) : ByteArray :=
  if g < ng then offsets cnt (g + 1) ng (acc + rd32 cnt g) (wr32 off g acc)
  else wr32 off ng acc
termination_by ng.toNat - g.toNat
decreasing_by
  have h : g < ng := by assumption
  rw [usize_toNat_succ g ng h]; have := USize.lt_iff_toNat_lt.mp h; omega

/-- Linhas direitas ordenadas por grupo (estável). `pos` = cópia de `off`, avança. -/
def place (gids : ByteArray) (r nr : USize) (pos rows : ByteArray) : ByteArray :=
  if r < nr then
    let g := (rd32 gids r).toUSize
    let p := rd32 pos g
    place gids (r + 1) nr (wr32 pos g (p + 1)) (wr32 rows p.toUSize r.toUInt32)
  else rows
termination_by nr.toNat - r.toNat
decreasing_by
  have h : r < nr := by assumption
  rw [usize_toNat_succ r nr h]; have := USize.lt_iff_toNat_lt.mp h; omega

/-- Índice do lado direito pronto para sondagem. -/
structure Right where
  slots : ByteArray
  mask : USize
  keys : ByteArray
  off : ByteArray    -- u32, ng+1 entradas
  rows : ByteArray   -- u32, linhas direitas por grupo
  nullG : USize

@[specialize] def buildRight {n : Nat} (key : Fin n → UInt64) (valid : Fin n → Bool) (h : n < USize.size) : Right :=
  let nU := USize.ofNat n
  have hn : nU.toNat ≤ n := Nat.le_of_eq (USize.toNat_ofNat_of_lt' h)
  let L := assignHash key valid 0 nU 0 hn (zeros32 1024) 1023 (zeros64 64) (zeros32 64) (zeros32 n) 0 0 false
  -- tabela com capacidade ≥ 2·ng (potência de 2)
  let capN := (2 * L.ng.toNat + 2).nextPowerOfTwo
  let mask := USize.ofNat capN - 1
  let slots := rehashSkip L.keys 0 L.ng L.nullG mask (zeros32 capN)
  let cnt := counts L.gids 0 nU (zeros32 L.ng.toNat)
  let off := offsets cnt 0 L.ng 0 (zeros32 (L.ng.toNat + 1))
  let rows := place L.gids 0 nU off (zeros32 n)
  { slots, mask, keys := L.keys, off, rows, nullG := L.nullG }

def NONE : UInt32 := 0xFFFFFFFF

/-- Grupo direito de uma chave (ou `NONE`). -/
@[inline] def find (R : Right) (k : UInt64) : UInt32 :=
  let p := probe R.slots R.keys k ((mix k).toUSize &&& R.mask) R.mask (R.mask.toNat + 1)
  let s := rd32 R.slots p
  if s == 0 then NONE else s - 1

/-- Passada 1 (linhas esquerdas `[i, hi)`): grupo de cada linha e total de pares. -/
@[specialize] def pass1 {n : Nat} (R : Right) (key : Fin n → UInt64) (valid : Fin n → Bool) (leftJoin : Bool)
    (i hi base : USize) (hhi : hi.toNat ≤ n) (gl : ByteArray) (tot : UInt64) : ByteArray × UInt64 :=
  if h : i < hi then
    have hi' : i.toNat < n := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hhi
    let fi : Fin n := ⟨i.toNat, hi'⟩
    let g := if valid fi then find R (key fi) else NONE
    let c : UInt64 := if g == NONE then (if leftJoin then 1 else 0)
      else (rd32 R.off (g.toUSize + 1) - rd32 R.off g.toUSize).toUInt64
    pass1 R key valid leftJoin (i + 1) hi base hhi (wr32 gl (i - base) g) (tot + c)
  else (gl, tot)
termination_by n - i.toNat
decreasing_by rw [usize_toNat_succ i hi h]; have := USize.lt_iff_toNat_lt.mp h; omega

/-- Copia as linhas direitas `rows[a, b)` como pares `(i, r)`. -/
def emit (rows : ByteArray) (i : UInt32) (a b : USize) (li ri : ByteArray) (o : USize) :
    ByteArray × ByteArray × USize :=
  if a < b then emit rows i (a + 1) b (wr32 li o i) (wr32 ri o (rd32 rows a)) (o + 1)
  else (li, ri, o)
termination_by b.toNat - a.toNat
decreasing_by
  have h : a < b := by assumption
  rw [usize_toNat_succ a b h]; have := USize.lt_iff_toNat_lt.mp h; omega

/-- Passada 2: escreve os pares das linhas `[i, hi)` a partir de `o`. -/
def pass2 (R : Right) (gl : ByteArray) (leftJoin : Bool) (i hi base : USize) (li ri : ByteArray) (o : USize) :
    ByteArray × ByteArray :=
  if i < hi then
    let g := rd32 gl (i - base)
    if g == NONE then
      if leftJoin then pass2 R gl leftJoin (i + 1) hi base (wr32 li o i.toUInt32) (wr32 ri o NONE) (o + 1)
      else pass2 R gl leftJoin (i + 1) hi base li ri o
    else
      let a := (rd32 R.off g.toUSize).toUSize
      let b := (rd32 R.off (g.toUSize + 1)).toUSize
      let (li, ri, o) := emit R.rows i.toUInt32 a b li ri o
      pass2 R gl leftJoin (i + 1) hi base li ri o
  else (li, ri)
termination_by hi.toNat - i.toNat
decreasing_by
  all_goals (have h : i < hi := by assumption
             rw [usize_toNat_succ i hi h]; have := USize.lt_iff_toNat_lt.mp h; omega)

/-- Pares (esquerda, direita) como dois buffers `UInt32` de mesmo tamanho. -/
@[specialize] def pairs {n : Nat} (R : Right) (key : Fin n → UInt64) (valid : Fin n → Bool) (leftJoin : Bool)
    (T : Nat) (h : n < USize.size) : ByteArray × ByteArray :=
  let nU := USize.ofNat n
  have hn : nU.toNat ≤ n := Nat.le_of_eq (USize.toNat_ofNat_of_lt' h)
  if T ≤ 1 || n < 2 * blockSize then
    let (gl, tot) := pass1 R key valid leftJoin 0 nU 0 hn (zeros32 n) 0
    pass2 R gl leftJoin 0 nU 0 (zeros32 tot.toNat) (zeros32 tot.toNat) 0
  else
    let parts := (List.range T).toArray.map fun t =>
      let lo := USize.ofNat (t * n / T)
      let hi := USize.ofNat ((t + 1) * n / T)
      Task.spawn fun _ =>
        if hhi : hi.toNat ≤ n then
          let (gl, tot) := pass1 R key valid leftJoin lo hi lo hhi (zeros32 (hi - lo).toNat) 0
          pass2 R gl leftJoin lo hi lo (zeros32 tot.toNat) (zeros32 tot.toNat) 0
        else (ByteArray.empty, ByteArray.empty)
    let res := parts.map Task.get
    (res.foldl (fun acc p => acc ++ p.1) ByteArray.empty, res.foldl (fun acc p => acc ++ p.2) ByteArray.empty)

end Join

namespace DataFrame
variable {σ τ : Schema}

/-- Pares de linhas do join (buffers `UInt32`; `0xFFFFFFFF` = sem par à direita). -/
def joinPairs (l : DataFrame σ) (r : DataFrame τ) (lk rk : String) {t : DType} [HasCol σ lk t] [HasCol τ rk t]
    (leftJoin : Bool) (T : Nat) : Option (ByteArray × ByteArray) :=
  let cl := l.col lk
  let cr := r.col rk
  if h : l.nrows < 2 ^ 32 ∧ r.nrows < 2 ^ 32 then
    have hl : l.nrows < USize.size := Nat.lt_of_lt_of_le h.1 USize.le_size
    have hr : r.nrows < USize.size := Nat.lt_of_lt_of_le h.2 USize.le_size
    -- chaves materializadas (u64) — os laços abaixo ficam especializados, sem closures
    match cl.keyBuf l.small, cr.keyBuf r.small with
    | none, _ | _, none => none
    | some kl, some kr =>
    let R := match cr.valid with
      | none => Join.buildRight (n := r.nrows) (fun i => rd64 kr (USize.ofNat i.val)) (fun _ => true) hr
      | some v => Join.buildRight (n := r.nrows) (fun i => rd64 kr (USize.ofNat i.val)) (fun i => v.get i) hr
    some <| match cl.valid with
      | none => Join.pairs (n := l.nrows) R (fun i => rd64 kl (USize.ofNat i.val)) (fun _ => true) leftJoin T hl
      | some v => Join.pairs (n := l.nrows) R (fun i => rd64 kl (USize.ofNat i.val)) (fun i => v.get i) leftJoin T hl
  else none

/-- Monta o resultado do join a partir dos pares. -/
def joinOfPairs (l : DataFrame σ) (r : DataFrame τ) (li ri : ByteArray) (T : Nat := 1) : DataFrame (σ ++ τ) :=
  let m := li.size / 4
  if hm : m * 8 < USize.size ∧ 0 < l.nrows then
    let lidx : Fin m → Fin l.nrows := fun j =>
      let v := (rd32 li (USize.ofNat j.val)).toNat
      if h : v < l.nrows then ⟨v, h⟩ else ⟨0, hm.2⟩
    let rget : Fin m → Option (Fin r.nrows) := fun j =>
      let v := (rd32 ri (USize.ofNat j.val)).toNat
      if h : v < r.nrows then some ⟨v, h⟩ else none
    let rok : Fin m → Bool := fun j => (rd32 ri (USize.ofNat j.val)).toNat < r.nrows
    { nrows := m, small := hm.1,
      cols :=
        if T ≤ 1 then Cols.append (l.cols.gather lidx hm.1) (r.cols.gatherOpt rget rok hm.1)
        else
          let tr := Task.spawn fun _ => r.cols.gatherOpt rget rok hm.1
          let lc := l.cols.gatherT lidx hm.1 T
          Cols.append lc tr.get }
  else
    { nrows := 0, small := Nat.lt_of_lt_of_le (by decide) USize.le_size,
      cols := Cols.append (l.cols.gather (fun j => j.elim0) (Nat.lt_of_lt_of_le (by decide) USize.le_size))
        (r.cols.gatherOpt (fun j => j.elim0) (fun _ => false) (Nat.lt_of_lt_of_le (by decide) USize.le_size)) }

/-- Inner join `l.lk = r.rk` (ordem: linhas da esquerda, depois as da direita). -/
def innerJoin (l : DataFrame σ) (r : DataFrame τ) (lk rk : String) {t : DType} [HasCol σ lk t] [HasCol τ rk t]
    (T : Nat := 1) : Option (DataFrame (σ ++ τ)) :=
  (l.joinPairs r lk rk false T).map fun (li, ri) => l.joinOfPairs r li ri T

/-- Left join: linhas da esquerda sem par aparecem uma vez, com a direita nula. -/
def leftJoin (l : DataFrame σ) (r : DataFrame τ) (lk rk : String) {t : DType} [HasCol σ lk t] [HasCol τ rk t]
    (T : Nat := 1) : Option (DataFrame (σ ++ τ)) :=
  (l.joinPairs r lk rk true T).map fun (li, ri) => l.joinOfPairs r li ri T

end DataFrame
end Tabulean
