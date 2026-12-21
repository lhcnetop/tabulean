import Tabulean
open Tabulean DataFrame

/-! # Estudo B: run-length na memória (protótipo, fora da biblioteca)

`RunCol t n` guarda cada valor repetido em sequência uma vez, com o fim da sequência em 32 bits: é o Run-End Encoded do Arrow. Os nulos ficam
nos valores: uma sequência de nulos é uma sequência como as outras.

Provado: o que a coluna denota, a busca de uma linha, a soma de inteiros e o filtro por sequência. Os laços de `Seq`, que são os medidos, não
estão provados; `Estudo/BenchBS.lean` confere os resultados com os da biblioteca. -/

namespace Estudo

/-! ## A coluna e o que ela denota -/

structure RunCol (t : DType) (n : Nat) where
  k : Nat
  ends : Buf UInt32 k
  vals : Column t k

namespace RunCol
variable {t : DType} {n : Nat}

/-- Onde termina a sequência `j - 1`, isto é, onde começa a `j`. -/
def ate (c : RunCol t n) : (j : Nat) → j ≤ c.k → Nat
  | 0, _ => 0
  | j + 1, h => (c.ends.get ⟨j, h⟩).toNat

/-- Toda sequência tem ao menos uma linha, e a última termina na linha `n`. O código pode conferir em `k` passos. -/
structure Certo (c : RunCol t n) : Prop where
  cresce : ∀ j (h : j < c.k), c.ate j (by omega) < c.ate (j + 1) h
  fim : c.ate c.k (Nat.le_refl _) = n

/-- As linhas das primeiras `j` sequências. -/
def pref (c : RunCol t n) : (j : Nat) → j ≤ c.k → List (Option t.Val)
  | 0, _ => []
  | j + 1, h => c.pref j (by omega) ++ List.replicate (c.ate (j + 1) h - c.ate j (by omega)) (c.vals.get ⟨j, h⟩)

/-- Denotação: a lista das linhas. -/
def linhas (c : RunCol t n) : List (Option t.Val) := c.pref c.k (Nat.le_refl _)

theorem length_pref (c : RunCol t n) (hc : c.Certo) (j : Nat) (h : j ≤ c.k) : (c.pref j h).length = c.ate j h := by
  induction j with
  | zero => rfl
  | succ j ih => rw [pref, List.length_append, ih, List.length_replicate]; have := hc.cresce j h; omega

theorem length_linhas (c : RunCol t n) (hc : c.Certo) : c.linhas.length = n := by rw [linhas, length_pref c hc, hc.fim]

/-- **A linha `i` da sequência `j` tem o valor `j`.** É o que `take` e `get` usam. -/
theorem get_linhas (c : RunCol t n) (hc : c.Certo) (j : Nat) (hj : j < c.k) (i : Nat) (h1 : c.ate j (by omega) ≤ i) (h2 : i < c.ate (j + 1) hj) :
    c.linhas[i]? = some (c.vals.get ⟨j, hj⟩) := by
  have key : ∀ m (hm : m ≤ c.k), j < m → (c.pref m hm)[i]? = some (c.vals.get ⟨j, hj⟩) := by
    intro m
    induction m with
    | zero => intro _ h; omega
    | succ m ih =>
      intro hm hjm
      by_cases e : j = m
      · subst e
        rw [pref, List.getElem?_append_right (by rw [length_pref c hc]; exact h1), length_pref c hc, List.getElem?_replicate, ite_eq_left (by omega)]
      · have := ih (by omega) (by omega)
        rw [pref, List.getElem?_append_left (by
          have := (List.getElem?_eq_some_iff.mp this).1; exact this)]
        exact this
  exact key _ _ hj

/-! ## Busca da sequência de uma linha -/

/-- A primeira posição de `[lo, hi)` cujo fim passa de `i`, por busca binária. -/
def busca (fim : Nat → Nat) (i : Nat) (lo hi : Nat) : Nat :=
  if h : lo < hi then
    let m := (lo + hi) / 2
    if i < fim m then busca fim i lo m else busca fim i (m + 1) hi
  else lo
termination_by hi - lo

/-- **A busca acha a sequência certa**, se os fins crescem. -/
theorem busca_spec (fim : Nat → Nat) (i lo hi : Nat) (hle : lo ≤ hi) (mono : ∀ a b, a ≤ b → b ≤ hi → fim a ≤ fim b)
    (h1 : ∀ j, j < lo → fim j ≤ i) (h2 : i < fim hi) :
    i < fim (busca fim i lo hi) ∧ (∀ j, j < busca fim i lo hi → fim j ≤ i) ∧ busca fim i lo hi ≤ hi := by
  induction lo, hi using busca.induct (fim := fim) (i := i) with
  | case1 lo hi h m hm ih =>
    rw [busca, dite_eq_left h]; simp only
    rw [ite_eq_left hm]
    have := ih (by omega) (fun a b ha hb => mono a b ha (by omega)) h1 hm
    exact ⟨this.1, this.2.1, Nat.le_trans this.2.2 (by omega)⟩
  | case2 lo hi h m hm ih =>
    rw [busca, dite_eq_left h]; simp only
    rw [ite_eq_right hm]
    exact ih (by omega) mono (fun j hj => Nat.le_trans (mono j m (by omega) (by omega)) (by omega)) h2
  | case3 lo hi h =>
    rw [busca, dite_eq_right h]
    have : lo = hi := by omega
    subst this
    exact ⟨h2, h1, Nat.le_refl _⟩

/-! ## Contas por sequência -/

/-- A soma da biblioteca (`Column.sumI64Spec`), uma sequência por vez: comprimento vezes valor. -/
def somaSeq (c : RunCol .int64 n) : (j : Nat) → j ≤ c.k → Int64
  | 0, _ => 0
  | j + 1, h => c.somaSeq j (by omega) + Int64.ofNat (c.ate (j + 1) h - c.ate j (by omega)) * (c.vals.get ⟨j, h⟩).getD 0

theorem foldl_replicate (m : Nat) (x a : Int64) : (List.replicate m x).foldl (· + ·) a = a + Int64.ofNat m * x := by
  induction m generalizing a with
  | zero => simp
  | succ m ih => rw [List.replicate_succ, List.foldl_cons, ih, Int64.ofNat_add]; grind

/-- **A soma por sequência é a soma das linhas**, com o mesmo estouro em 64 bits. Para `float64` isto é falso: somar `x` mil vezes e somar
`1000 * x` arredondam de formas diferentes. -/
theorem soma_spec (c : RunCol .int64 n) : c.somaSeq c.k (Nat.le_refl _) = c.linhas.foldl (fun a o => a + o.getD 0) 0 := by
  have key : ∀ j (h : j ≤ c.k), c.somaSeq j h = (c.pref j h).foldl (fun a o => a + o.getD 0) 0 := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro h
      rw [somaSeq, pref, List.foldl_append, ← ih, ← List.foldl_map (f := fun o : Option Int64 => o.getD 0) (g := (· + ·)), List.map_replicate,
        foldl_replicate]
  exact key _ _

/-- **Filtrar pela própria coluna é escolher sequências inteiras.** -/
theorem filtro_spec (c : RunCol t n) (p : Option t.Val → Bool) (j : Nat) (h : j ≤ c.k) :
    (c.pref (j + 0) h).filter p = (List.finRange j).flatMap fun i =>
      if p (c.vals.get ⟨i.val, by omega⟩) then List.replicate (c.ate (i.val + 1) (by omega) - c.ate i.val (by omega)) (c.vals.get ⟨i.val, by omega⟩) else [] := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Fin.val_last, Fin.val_castSucc]
    rw [← ih (by omega)]
    show (c.pref (j + 1) h).filter p = _
    rw [pref, List.filter_append, List.filter_replicate]; rfl

end RunCol

/-! ## Os laços medidos -/

namespace Seq
open Raw

theorem passo (i hi : USize) (h : i < hi) : hi.toNat - (i + 1).toNat < hi.toNat - i.toNat := by
  have := USize.lt_iff_toNat_lt.mp h; rw [usize_toNat_succ i hi h]; omega

/-- Valor de 8 ou de 4 bytes. -/
@[inline] def le (w : Nat) (a : ByteArray) (i : USize) : UInt64 := if w == 8 then rd64 a i else (rd32 a i).toUInt64
@[inline] def esc (w : Nat) (a : ByteArray) (i : USize) (v : UInt64) : ByteArray := if w == 8 then wr64 a i v else wr32 a i v.toUInt32

/-- Sequências em bytes: fins em 32 bits e valores de `w` bytes. -/
structure S where
  n : Nat
  k : Nat
  w : Nat
  ends : ByteArray
  vals : ByteArray

/-- Quantas linhas de `[i, hi)` são diferentes da anterior. -/
@[specialize] def contaGo (rd : ByteArray → USize → UInt64) (a : ByteArray) (hi i : USize) (ant : UInt64) (c : USize) : USize :=
  if h : i < hi then let v := rd a i; contaGo rd a hi (i + 1) v (if v != ant then c + 1 else c) else c
termination_by hi.toNat - i.toNat
decreasing_by exact passo i hi h

def contaW (w : Nat) (a : ByteArray) (hi i : USize) (ant : UInt64) : USize :=
  if w == 8 then contaGo rd64 a hi i ant 0 else contaGo (fun a i => (rd32 a i).toUInt64) a hi i ant 0

/-- Começos e valores das sequências que começam em `[i, hi)`. -/
def escreveGo (w : Nat) (a : ByteArray) (hi i : USize) (ant : UInt64) (inis vals : ByteArray) (k : USize) : ByteArray × ByteArray :=
  if h : i < hi then
    let v := le w a i
    if v != ant || i == 0 then escreveGo w a hi (i + 1) v (wr32 inis k i.toUInt32) (esc w vals k v) (k + 1)
    else escreveGo w a hi (i + 1) v inis vals k
  else (inis, vals)
termination_by hi.toNat - i.toNat
decreasing_by all_goals exact passo i hi h

def tarefa {α : Type} (T : Nat) (f : Unit → α) : Task α := if T ≤ 1 then Task.pure (f ()) else Task.spawn f

/-- Junta pedaços num buffer de `bytes`. -/
def cola (ps : List ByteArray) (bytes : Nat) : ByteArray := match ps with
  | [p] => p
  | ps => (ps.foldl (fun (o, k) p => (p.copySlice 0 o k p.size false, k + p.size)) (ByteArray.replicate bytes 0, 0)).1

/-- Número de sequências em `T` tarefas. -/
def numSeq (w : Nat) (a : ByteArray) (n T : Nat) : Nat :=
  if n == 0 then 0 else
  let ts := (List.range T).map fun t => tarefa T fun _ =>
    let lo := cut n T t
    let hi := cut n T (t + 1)
    if lo == 0 then (contaW w a hi.toUSize 1 (le w a 0)).toNat + 1 else (contaW w a hi.toUSize lo.toUSize (le w a (lo - 1).toUSize)).toNat
  ts.foldl (fun s t => s + t.get) 0

def codifica (w : Nat) (a : ByteArray) (n T : Nat) : S :=
  if n == 0 then ⟨0, 0, w, .empty, .empty⟩ else
  let ts := (List.range T).map fun t => tarefa T fun _ =>
    let lo := cut n T t
    let hi := cut n T (t + 1)
    let ant := if lo == 0 then le w a 0 else le w a (lo - 1).toUSize
    let k := (contaW w a hi.toUSize lo.toUSize ant).toNat + (if lo == 0 then 1 else 0)
    escreveGo w a hi.toUSize lo.toUSize ant (zeros32 k) (ByteArray.replicate (k * w) 0) 0
  let ps := ts.map (·.get)
  let kb := ps.foldl (fun s p => s + p.1.size) 0
  let inis := cola (ps.map (·.1)) kb
  let ends := inis.copySlice 4 (ByteArray.replicate kb 0) 0 (kb - 4) false
  ⟨n, kb / 4, w, wr32 ends (kb / 4 - 1).toUSize n.toUInt32, cola (ps.map (·.2)) (kb / 4 * w)⟩

/-- Primeira sequência de `[lo, hi)` que passa da linha `i`. -/
def acha (ends : ByteArray) (i : UInt32) (lo hi : USize) : Nat → USize
  | 0 => lo
  | f + 1 => if lo < hi then
      let m := (lo + hi) >>> 1
      if i < rd32 ends m then acha ends i lo m f else acha ends i (m + 1) hi f
    else lo

def enche (w : Nat) (v : UInt64) (hi i : USize) (o : ByteArray) : ByteArray :=
  if h : i < hi then enche w v hi (i + 1) (esc w o i v) else o
termination_by hi.toNat - i.toNat
decreasing_by exact passo i hi h

/-- As linhas `[base + i, base + m)` escritas em `o`, a partir da sequência `j`. -/
def expandeGo (s : S) (base m j i : USize) (o : ByteArray) : Nat → ByteArray
  | 0 => o
  | f + 1 => if i < m then
      let e := (rd32 s.ends j).toUSize - base
      let e := if e < m then e else m
      expandeGo s base m (j + 1) e (enche s.w (le s.w s.vals j) e i o) f
    else o

def expande (s : S) (T : Nat) : ByteArray :=
  let ts := (List.range T).map fun t => tarefa T fun _ =>
    let lo := cut s.n T t
    let m := cut s.n T (t + 1) - lo
    expandeGo s lo.toUSize m.toUSize (acha s.ends lo.toUInt32 0 s.k.toUSize 64) 0 (ByteArray.replicate (m * s.w) 0) (s.k + 1)
  cola (ts.map (·.get)) (s.n * s.w)

@[inline] def ini (s : S) (j : USize) : USize := if j == 0 then 0 else (rd32 s.ends (j - 1)).toUSize

def somaGo (s : S) (hi j : USize) (ant a : UInt64) : UInt64 :=
  if h : j < hi then let e := (rd32 s.ends j).toUInt64; somaGo s hi (j + 1) e (a + (e - ant) * le s.w s.vals j) else a
termination_by hi.toNat - j.toNat
decreasing_by exact passo j hi h

/-- Soma dos inteiros de 64 bits: comprimento vezes valor. -/
def soma (s : S) (T : Nat) : Int64 :=
  let ts : List (Task UInt64) := (List.range T).map fun t => tarefa T fun _ => let lo := (cut s.k T t).toUSize; somaGo s (cut s.k T (t + 1)).toUSize lo (ini s lo).toUInt64 0
  UInt64.toInt64 (ts.foldl (fun (a : UInt64) (t : Task UInt64) => a + t.get) 0)

def somaTrecho (a : ByteArray) (hi i : USize) (x : UInt64) : UInt64 :=
  if h : i < hi then somaTrecho a hi (i + 1) (x + rd64 a i) else x
termination_by hi.toNat - i.toNat
decreasing_by exact passo i hi h

def parciaisGo (s : S) (a : ByteArray) (hi j b : USize) (o : ByteArray) : ByteArray :=
  if h : j < hi then parciaisGo s a hi (j + 1) b (wr64 o (j - b) (somaTrecho a (rd32 s.ends j).toUSize (ini s j) 0)) else o
termination_by hi.toNat - j.toNat
decreasing_by exact passo j hi h

/-- Soma de outra coluna (64 bits) em cada sequência. -/
def parciais (s : S) (a : ByteArray) (T : Nat) : ByteArray :=
  let ts : List (Task ByteArray) := (List.range T).map fun t => tarefa T fun _ =>
    let lo := cut s.k T t; let hi := cut s.k T (t + 1)
    parciaisGo s a hi.toUSize lo.toUSize lo.toUSize (zeros64 (hi - lo))
  cola (ts.map (·.get)) (s.k * 8)

/-- Linhas por sequência, em 64 bits. -/
def comprimentos (s : S) (j : USize) (o : ByteArray) : Nat → ByteArray
  | 0 => o
  | f + 1 => comprimentos s (j + 1) (wr64 o j ((rd32 s.ends j).toUSize - ini s j).toUInt64) f

/-! ### `take` -/

def pegaGo (s : S) (ix : ByteArray) (o m i : USize) (out : ByteArray) : ByteArray :=
  if h : i < m then
    let r := rd32 ix (o + i)
    pegaGo s ix o m (i + 1) (esc s.w out i (le s.w s.vals (acha s.ends r 0 s.k.toUSize 64)))
  else out
termination_by m.toNat - i.toNat
decreasing_by exact passo i m h

/-- Para cada 256 linhas, a sequência em que elas começam. -/
def atalhoGo (s : S) (q j : USize) (o : ByteArray) : Nat → ByteArray
  | 0 => o
  | f + 1 =>
    if q * 256 < s.n.toUSize then
      if (rd32 s.ends j).toUSize ≤ q * 256 then atalhoGo s q (j + 1) o f else atalhoGo s (q + 1) j (wr32 o q j.toUInt32) f
    else wr32 o q (s.k - 1).toUInt32

def atalho (s : S) : ByteArray := atalhoGo s 0 0 (zeros32 (s.n / 256 + 2)) (s.k + s.n / 256 + 4)

def pegaAtalhoGo (s : S) (tab ix : ByteArray) (o m i : USize) (out : ByteArray) : ByteArray :=
  if h : i < m then
    let r := rd32 ix (o + i)
    let q := (r >>> 8).toUSize
    pegaAtalhoGo s tab ix o m (i + 1) (esc s.w out i (le s.w s.vals (acha s.ends r (rd32 tab q).toUSize (rd32 tab (q + 1)).toUSize 64)))
  else out
termination_by m.toNat - i.toNat
decreasing_by exact passo i m h

/-- As linhas `ix` (`u32`), como coluna simples. -/
def pega (s : S) (tab : Option ByteArray) (ix : ByteArray) (m T : Nat) : ByteArray :=
  let ts := (List.range T).map fun t => tarefa T fun _ =>
    let lo := cut m T t; let l := cut m T (t + 1) - lo
    let o := ByteArray.replicate (l * s.w) 0
    match tab with
    | none => pegaGo s ix lo.toUSize l.toUSize 0 o
    | some tab => pegaAtalhoGo s tab ix lo.toUSize l.toUSize 0 o
  cola (ts.map (·.get)) (m * s.w)

/-! ### Ficar com algumas sequências -/

/-- Linhas das sequências `ids[i..hi)`. -/
def tamGo (s : S) (ids : ByteArray) (hi i a : USize) : USize :=
  if h : i < hi then let j := (rd32 ids i).toUSize; tamGo s ids hi (i + 1) (a + ((rd32 s.ends j).toUSize - ini s j)) else a
termination_by hi.toNat - i.toNat
decreasing_by exact passo i hi h

def copia64 (a : ByteArray) (e i : USize) (o : ByteArray) (p : USize) : ByteArray :=
  if h : i < e then copia64 a e (i + 1) (wr64 o p (rd64 a i)) (p + 1) else o
termination_by e.toNat - i.toNat
decreasing_by exact passo i e h

/-- Fins novos e as linhas de `a` (64 bits) das sequências `ids[i..hi)`. -/
def mantemGo (s : S) (ids a : ByteArray) (hi i b base p : USize) (ends o : ByteArray) : ByteArray × ByteArray :=
  if h : i < hi then
    let j := (rd32 ids i).toUSize
    let st := ini s j
    let e := (rd32 s.ends j).toUSize
    let o := if e - st < 32 then copia64 a e st o p else a.copySlice (st.toNat * 8) o (p.toNat * 8) ((e - st).toNat * 8) false
    let p' := p + (e - st)
    mantemGo s ids a hi (i + 1) b base p' (wr32 ends (i - b) (base + p').toUInt32) o
  else (ends, o)
termination_by hi.toNat - i.toNat
decreasing_by exact passo i hi h

/-- As sequências `ids` (`u32`, `m` delas): fins novos, as linhas da coluna `a` de 64 bits, e quantas são. -/
def mantem (s : S) (ids a : ByteArray) (m T : Nat) : ByteArray × ByteArray × Nat :=
  let tam := (List.range T).map fun t => tarefa T fun _ => (tamGo s ids (cut m T (t + 1)).toUSize (cut m T t).toUSize 0).toNat
  let bases := tam.foldl (fun (l, x) t => (l ++ [(x, t.get)], x + t.get)) (([] : List (Nat × Nat)), 0)
  let ts := bases.1.zipIdx.map fun ((base, r), t) => tarefa T fun _ =>
    let lo := cut m T t; let hi := cut m T (t + 1)
    mantemGo s ids a hi.toUSize lo.toUSize lo.toUSize base.toUSize 0 (zeros32 (hi - lo)) (zeros64 r)
  let ps := ts.map (·.get)
  (cola (ps.map (·.1)) (m * 4), cola (ps.map (·.2)) (bases.2 * 8), bases.2)

/-! ### Filtro por outra coluna: quantas linhas de cada sequência ficam -/

@[inline] def pop (x : UInt64) : UInt64 :=
  let x : UInt64 := x - ((x >>> 1) &&& (0x5555555555555555 : UInt64))
  let x : UInt64 := (x &&& (0x3333333333333333 : UInt64)) + ((x >>> 2) &&& (0x3333333333333333 : UInt64))
  let x : UInt64 := (x + (x >>> 4)) &&& (0x0f0f0f0f0f0f0f0f : UInt64)
  (x * 0x0101010101010101) >>> 56

/-- Uma palavra de 64 bits do bitmap, mesmo que ele acabe antes. -/
@[inline] def palavra (m : ByteArray) (q : USize) : UInt64 :=
  if q < m.usize / 8 then rd64 m q else
    (List.range 8).foldl (fun x b => x ||| ((if h : q.toNat * 8 + b < m.size then m[q.toNat * 8 + b] else 0).toUInt64 <<< (8 * b).toUInt64)) 0

/-- Bits ligados em `[i, e)`. -/
def bitsEm (m : ByteArray) (e i : USize) (a : UInt64) : Nat → UInt64
  | 0 => a
  | f + 1 => if i < e then
      let r := i &&& 63
      let x := palavra m (i >>> 6) >>> r.toUInt64
      let l := if e - i < 64 - r then e - i else 64 - r
      bitsEm m e (i + l) (a + pop (if l == 64 then x else x &&& ((1 <<< l.toUInt64) - 1))) f
    else a

/-- As sequências depois da máscara `m`: quais ficam e os fins novos (contados desde o começo do trecho). -/
def mascaraGo (s : S) (m : ByteArray) (hi j ant : USize) (tot : UInt32) (vals ends : ByteArray) (k : USize) : ByteArray × ByteArray × USize × UInt32 :=
  if h : j < hi then
    let e := (rd32 s.ends j).toUSize
    let c := bitsEm m e ant 0 ((e - ant).toNat / 64 + 2)
    if c == 0 then mascaraGo s m hi (j + 1) e tot vals ends k
    else let t := tot + c.toUInt32; mascaraGo s m hi (j + 1) e t (esc s.w vals k (le s.w s.vals j)) (wr32 ends k t) (k + 1)
  else (vals, ends, k, tot)
termination_by hi.toNat - j.toNat
decreasing_by all_goals exact passo j hi h

def somaA (o : ByteArray) (d : UInt32) (hi i : USize) : ByteArray :=
  if h : i < hi then somaA (wr32 o i (rd32 o i + d)) d hi (i + 1) else o
termination_by hi.toNat - i.toNat
decreasing_by exact passo i hi h

def mascara (s : S) (m : ByteArray) (T : Nat) : S :=
  let ts : List (Task (ByteArray × ByteArray × USize × UInt32)) := (List.range T).map fun t => tarefa T fun _ =>
    let lo := cut s.k T t; let hi := cut s.k T (t + 1)
    mascaraGo s m hi.toUSize lo.toUSize (ini s lo.toUSize) 0 (ByteArray.replicate ((hi - lo) * s.w) 0) (zeros32 (hi - lo)) 0
  let ps := ts.map (·.get)
  let r := ps.foldl (fun (vs, es, k, n) (v, e, kk, tot) =>
    (v.copySlice 0 vs (k * s.w) (kk.toNat * s.w) false, (somaA e n.toUInt32 kk 0).copySlice 0 es (k * 4) (kk.toNat * 4) false, k + kk.toNat, n + tot.toNat))
    (ByteArray.replicate (s.k * s.w) 0, zeros32 s.k, 0, 0)
  ⟨r.2.2.2, r.2.2.1, s.w, r.2.1, r.1⟩

/-! ### Detectar -/

/-- Comprimento médio estimado: `j` janelas de 1024 linhas seguidas. Devolve quantas linhas diferem da anterior, em `j * 1023`. -/
def amostra (w : Nat) (a : ByteArray) (n : Nat) (j : Nat := 16) : Nat :=
  if n < j * 1024 then 0 else
  (List.range j).foldl (fun s q => let lo := q * (n - 1024) / (j - 1); s + (contaW w a (lo + 1024).toUSize (lo + 1).toUSize (le w a lo.toUSize)).toNat) 0

/-- Mudanças de valor num bitmap, 64 linhas por vez. -/
def contaBits (m : ByteArray) (nq q : USize) (ant c : UInt64) : UInt64 :=
  if h : q < nq then let x := rd64 m q; contaBits m nq (q + 1) (x >>> 63) (c + pop (x ^^^ ((x <<< 1) ||| ant))) else c
termination_by nq.toNat - q.toNat
decreasing_by exact passo q nq h

/-- `0, 1, 2, …` em 32 bits. -/
def numera (hi i : USize) (o : ByteArray) : ByteArray := if h : i < hi then numera hi (i + 1) (wr32 o i i.toUInt32) else o
termination_by hi.toNat - i.toNat
decreasing_by exact passo i hi h

/-- Linhas sorteadas de `[0, n)`. -/
def sorteia (n : UInt64) (hi i : USize) (o : ByteArray) : ByteArray :=
  if h : i < hi then
    let x := (i.toUInt64 + 1) * 0x9E3779B97F4A7C15
    let x := (x ^^^ (x >>> 30)) * 0xBF58476D1CE4E5B9
    sorteia n hi (i + 1) (wr32 o i ((x ^^^ (x >>> 31)) % n).toUInt32)
  else o
termination_by hi.toNat - i.toNat
decreasing_by exact passo i hi h

end Seq
end Estudo
