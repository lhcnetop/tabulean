import Tabulean.Api.PartFold
import Tabulean.Compute.Quantile

/-! # `median` e `quantile` por partição

`candBlocos` separa as chaves por partição, um bloco de linhas por tarefa, junta as fatias de cada partição e acha nelas os
valores pedidos com `quickselect`. Com muitas partições, `candidatos` faz o mesmo com cada tarefa lendo todas as linhas. Nada disso é provado. `quantCol` confere cada candidato com uma passada sobre
as linhas (`Quant.of_cntOk`) e só então devolve a coluna, com a prova de que é `Quant.quantL` dos valores
de cada partição. -/

namespace Tabulean
open Raw Quant

/-- Coluna de `float64` a partir de uma função, com até `T` tarefas. O corpo é embutido em quem chama. -/
@[inline] def Column.ofFnF64 (m : Nat) (f : Fin m → Option Float) (h : m * 8 < USize.size) (T : Nat) : Column .float64 m :=
  { data := (Buf.ofFnT m (fun i => ((f i).getD default).toBits) h T : Buf UInt64 m), valid := some (Bitmap.ofFnT m (fun i => (f i).isSome) h T) }

theorem Column.get_ofFnF64 (m : Nat) (f : Fin m → Option Float) (h : m * 8 < USize.size) (T : Nat) (i : Fin m) : (ofFnF64 m f h T).get i = f i := by
  show (if Bitmap.get (Bitmap.ofFnT m (fun i => (f i).isSome) h T) i then
    some (Float.ofBits (Buf.get (Buf.ofFnT m (fun i => ((f i).getD default).toBits) h T) i)) else none) = f i
  rw [Bitmap.get_ofFnT, Buf.get_ofFnT, Float.ofBits_toBits]
  cases f i <;> rfl

namespace Parts
variable {n : Nat}

/-- Os pedaços de cada tarefa num só, para que as tarefas seguintes não disputem o contador de referências de cada um. -/
def flat (rs : Array (ByteArray × ByteArray)) (f : ByteArray × ByteArray → ByteArray) (size : Nat) : ByteArray :=
  rs.foldl (fun b r => b ++ f r) (.emptyWithCapacity size)

/-- Começo da fatia de cada partição da parte `t`: a partição `s` da parte é a `s * P + t`. -/
def startsGo (cnt : ByteArray) (ng P t : USize) (off : ByteArray) (s m : USize) (acc : UInt64) : ByteArray × UInt64 :=
  if h : s < m then
    let g := s * P + t
    let off := wr64 off s acc
    startsGo cnt ng P t off (s + 1) m (if g < ng then acc + rd64 cnt g else acc)
  else (off, acc)
termination_by m.toNat - s.toNat
decreasing_by have := USize.lt_iff_toNat_lt.mp h; rw [usize_toNat_succ s m h]; omega

/-- Escreve a chave de cada linha válida na fatia da sua partição, se ela é da parte `t`. -/
@[specialize] def placeGo (p : Parts n) (d : Buf UInt64 n) (valid : Fin n → Bool) (mask t sh : UInt32) (nU : USize) (hn : nU.toNat = n)
    (i : USize) (off buf : ByteArray) : ByteArray × ByteArray :=
  if h : i < nU then
    have hi : i.toNat < n := hn ▸ USize.lt_iff_toNat_lt.mp h
    let r : Fin n := ⟨i.toNat, hi⟩
    let g := p.gid.get r
    if g &&& mask == t && valid r then
      let q := (g >>> sh).toUSize
      let o := rd64 off q
      placeGo p d valid mask t sh nU hn (i + 1) (wr64 off q (o + 1)) (wr64 buf o.toUSize (keyB (Buf.get d r)))
    else placeGo p d valid mask t sh nU hn (i + 1) off buf
  else (off, buf)
termination_by n - i.toNat
decreasing_by all_goals (rw [usize_toNat_succ i nU h]; omega)

/-- Acha os dois valores de cada partição da parte. Depois de `placeGo`, `off` tem o fim de cada fatia. -/
def selectGo (q : Float) (m : QuantileMethod) (cnt : ByteArray) (ng P t : USize) (off buf : ByteArray) (s ms : USize)
    (a b : ByteArray) : ByteArray × ByteArray :=
  if h : s < ms then
    let g := s * P + t
    let c := if g < ng then rd64 cnt g else 0
    if c == 0 then selectGo q m cnt ng P t off buf (s + 1) ms a b else
      let hi := (rd64 off s).toUSize
      let lo := hi - c.toUSize
      let (i, j) := idx q m c.toNat
      let k := lo + USize.ofNat i
      let buf := selGo buf lo hi k (c.toNat + 1)
      let x := rd64 buf k
      let y := if i == j then x else minGo buf (k + 1) hi 0xFFFFFFFFFFFFFFFF
      selectGo q m cnt ng P t off buf (s + 1) ms (wr64 a s x) (wr64 b s y)
  else (a, b)
termination_by ms.toNat - s.toNat
decreasing_by all_goals (have := USize.lt_iff_toNat_lt.mp h; rw [usize_toNat_succ s ms h]; omega)

/-! ### Por blocos de linhas -/

/-- Soma acumulada das `ng` contagens: o começo da fatia de cada partição. -/
def prefixGo (cnt : ByteArray) (g ng : USize) (acc : UInt64) (off : ByteArray) : ByteArray × UInt64 :=
  if h : g < ng then prefixGo cnt (g + 1) ng (acc + rd64 cnt g) (wr64 off g acc) else (off, acc)
termination_by ng.toNat - g.toNat
decreasing_by have := USize.lt_iff_toNat_lt.mp h; rw [usize_toNat_succ g ng h]; omega

/-- Escreve a chave de cada linha válida de `[i, hi)` na fatia da sua partição. -/
@[specialize] def placeBlock (p : Parts n) (d : Buf UInt64 n) (valid : Fin n → Bool) (hi : USize) (hhi : hi.toNat ≤ n)
    (i : USize) (off buf : ByteArray) : ByteArray × ByteArray :=
  if h : i < hi then
    let r : Fin n := ⟨i.toNat, Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hhi⟩
    if valid r then
      let q := (p.gid.get r).toUSize
      let o := rd64 off q
      placeBlock p d valid hi hhi (i + 1) (wr64 off q (o + 1)) (wr64 buf o.toUSize (keyB (Buf.get d r)))
    else placeBlock p d valid hi hhi (i + 1) off buf
  else (off, buf)
termination_by hi.toNat - i.toNat
decreasing_by all_goals (rw [usize_toNat_succ i hi h]; have := USize.lt_iff_toNat_lt.mp h; omega)

/-- As chaves das linhas do bloco `b` de `T`, separadas por partição, e o fim da fatia de cada uma. -/
def arruma (p : Parts n) (d : Column .float64 n) (h : n * 8 < USize.size) (T : Nat) (b : Fin T) : ByteArray × ByteArray :=
  let lo := cut n T b.val
  let hi := cut n T (b.val + 1)
  have hhi : hi ≤ n := Cells.cut_le _ _ b.isLt
  have hU : (USize.ofNat hi).toNat ≤ n := by rw [toNat_ofNat_lt (by omega)]; exact hhi
  let faz (cnt : Buf UInt64 p.ng) (poe : ByteArray → ByteArray → ByteArray × ByteArray) :=
    let (off, tot) := prefixGo cnt.bytes 0 (USize.ofNat p.ng) 0 (zeros64 p.ng)
    poe off (zeros64 tot.toNat)
  let hc : ∀ i, (p.gid.get i).toUSize.toNat < p.ng := fun i => by rw [UInt32.toNat_toUSize]; exact p.lt i
  match d.valid with
  | none => faz (Cells.block (fun i => (p.gid.get i).toUSize) hc (· + ·) 0 (fun _ => 1) p.small (by omega) lo hi hhi)
      (placeBlock p d.data (fun _ => true) (USize.ofNat hi) hU (USize.ofNat lo))
  | some v => faz (Cells.block (fun i => (p.gid.get i).toUSize) hc (· + ·) 0 (fun i => if v.get i then 1 else 0) p.small (by omega) lo hi hhi)
      (placeBlock p d.data v.get (USize.ofNat hi) hU (USize.ofNat lo))

/-- Junta em `buf` as fatias da partição `g`, uma de cada bloco. -/
def juntaFatias (bs : List (ByteArray × ByteArray)) (g : USize) (buf : ByteArray) : ByteArray :=
  (bs.foldl (fun (a : ByteArray × Nat) b =>
    let lo := if g == 0 then 0 else (rd64 b.1 (g - 1)).toNat
    let c := (rd64 b.1 g).toNat - lo
    (b.2.copySlice (lo * 8) a.1 a.2 (c * 8), a.2 + c * 8)) (buf, 0)).1

/-- Acha os dois valores das partições `t`, `t + P`, … -/
def selectBlocks (q : Float) (m : QuantileMethod) (bs : List (ByteArray × ByteArray)) (cnt : ByteArray) (ng P g : USize) (buf a b : ByteArray) :
    Nat → ByteArray × ByteArray
  | 0 => (a, b)
  | fuel + 1 =>
    if g < ng then
      let c := rd64 cnt g
      if c == 0 then selectBlocks q m bs cnt ng P (g + P) buf a b fuel else
        let buf := if buf.size < c.toNat * 8 then zeros64 (c.toNat + c.toNat / 4) else buf
        let buf := juntaFatias bs g buf
        let hi := c.toUSize
        let (i, j) := idx q m c.toNat
        let k := USize.ofNat i
        let buf := selGo buf 0 hi k (c.toNat + 1)
        let x := rd64 buf k
        let y := if i == j then x else minGo buf (k + 1) hi 0xFFFFFFFFFFFFFFFF
        selectBlocks q m bs cnt ng P (g + P) buf (wr64 a (g / P) x) (wr64 b (g / P) y) fuel
    else (a, b)

/-- `candidatos` em que cada tarefa lê um bloco de linhas, e depois cuida de uma parte das partições. -/
def candBlocos (p : Parts n) (q : Float) (m : QuantileMethod) (d : Column .float64 n) (cnt : Buf UInt64 p.ng)
    (h : n * 8 < USize.size) (T : Nat) : Buf UInt64 p.ng × Buf UInt64 p.ng :=
  let ms := p.ng / T + 1
  let bs := (parCombine T (p.arruma d h T) (fun (a : Array (ByteArray × ByteArray)) r => a.push r) #[] T).toList
  let rs := parCombine T (fun t => selectBlocks q m bs cnt.bytes (USize.ofNat p.ng) (USize.ofNat T) (USize.ofNat t.val) .empty (zeros64 ms) (zeros64 ms) ms)
    (fun (a : Array (ByteArray × ByteArray)) r => a.push r) #[] T
  let get (f : ByteArray × ByteArray → ByteArray) : Buf UInt64 p.ng :=
    let a := flat rs f (T * ms * 8)
    Buf.ofFnT p.ng (fun g => rd64 a (USize.ofNat (g.val % T * ms + g.val / T))) p.small T
  (get (·.1), get (·.2))

/-- Chaves candidatas de cada partição nas duas posições, com `2^b` tarefas que leem todas as linhas. Para muitas partições. -/
def candidatos (p : Parts n) (q : Float) (m : QuantileMethod) (d : Column .float64 n) (cnt : Buf UInt64 p.ng)
    (h : n * 8 < USize.size) (b : Nat) : Buf UInt64 p.ng × Buf UInt64 p.ng :=
  let P := 2 ^ b
  let ms := p.ng / P + 1
  let ts : Array (Task (ByteArray × ByteArray)) := Array.ofFn (n := P) fun t => Task.spawn fun _ =>
    let mask := UInt32.ofNat (P - 1)
    let sh := UInt32.ofNat b
    let tU := USize.ofNat t.val
    let ngU := USize.ofNat p.ng
    let (off, tot) := startsGo cnt.bytes ngU (USize.ofNat P) tU (zeros64 ms) 0 (USize.ofNat ms) 0
    let buf := zeros64 tot.toNat
    let hn : (USize.ofNat n).toNat = n := toNat_ofNat_lt (by omega)
    let (off, buf) := match d.valid with
      | none => placeGo p d.data (fun _ => true) mask (UInt32.ofNat t.val) sh (USize.ofNat n) hn 0 off buf
      | some v => placeGo p d.data v.get mask (UInt32.ofNat t.val) sh (USize.ofNat n) hn 0 off buf
    selectGo q m cnt.bytes ngU (USize.ofNat P) tU off buf 0 (USize.ofNat ms) (zeros64 ms) (zeros64 ms)
  let rs := ts.map (·.get)
  let get (f : ByteArray × ByteArray → ByteArray) : Buf UInt64 p.ng :=
    let a := flat rs f (P * ms * 8)
    Buf.ofFnT p.ng (fun g => rd64 a (USize.ofNat (g.val % P * ms + g.val / P))) p.small P
  (get (·.1), get (·.2))

/-- Conta, por partição, os valores menores que o candidato e os iguais a ele. -/
def contas (p : Parts n) (d : Column .float64 n) (K : Buf UInt64 p.ng) (h : n * 8 < USize.size) (T : Nat) : Buf UInt64 p.ng :=
  p.sumVals d (fun w i => cntVal (K.get ⟨p.g i, p.lt i⟩) (keyB w)) h T

theorem get_contas (p : Parts n) (d : Column .float64 n) (K : Buf UInt64 p.ng) (h : n * 8 < USize.size) (T : Nat) (x : Fin p.ng) :
    (p.contas d K h T).get x = (p.foldVals d (fun a w i => cntStep (K.get ⟨p.g i, p.lt i⟩) a (keyB w)) h T).get x := by
  unfold contas
  rw [p.get_sumVals]
  simp only [add_cntVal]

/-- O candidato `K` é o valor da posição `k`? -/
@[inline] def serve (K a : UInt64) (k : Nat) : Bool := keyB (unflip K) == K && cntOk a k

theorem serve_spec (p : Parts n) (d : Column .float64 n) (K : Buf UInt64 p.ng) (h : n * 8 < USize.size) (T : Nat) (x : Fin p.ng) (k : Nat)
    (hl : ((p.rowsOf x.val).filterMap d.get).length < 2 ^ 31) (hs : serve (K.get x) ((p.contas d K h T).get x) k = true) :
    (sorted ((p.rowsOf x.val).filterMap d.get))[k]? = some (Float.ofBits (unflip (K.get x))) := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hs
  have h1 := beq_iff_eq.mp h1
  rw [keyB_eq] at h1
  apply of_cntOk _ hl
  rw [h1]
  have e := p.foldVals_eq d (fun a w i => cntStep (K.get ⟨p.g i, p.lt i⟩) a (keyB w)) h T (fun a => a)
    (fun a y => cntStep (K.get x) a (key y)) x (fun a w i hi => by
      have ei : (⟨p.g i, p.lt i⟩ : Fin p.ng) = x := Fin.ext hi
      simp only [ei, keyB_eq])
  rw [← e, ← p.get_contas]; exact h2

/-- **Quantil de cada partição**, com até `T` tarefas. `none` se a conferência falhar. -/
def quantCol (p : Parts n) (q : Float) (m : QuantileMethod) (d : Column .float64 n) (h : n * 8 < USize.size) (hn : n < 2 ^ 31) (T : Nat) :
    Option { c : Column .float64 p.ng // ∀ x, c.get x = quantL q m ((p.rowsOf x.val).filterMap d.get) } :=
  -- tarefas além do número de partições não teriam trabalho
  let T := min T p.ng
  let cnt := p.sumVals d (fun _ _ => 1) h T
  let dois := m == .midpoint || m == .linear
  -- juntar as fatias só compensa se elas tiverem várias linhas
  let K := if 16 * T * p.ng ≤ n then p.candBlocos q m d cnt h T else p.candidatos q m d cnt h (foldBits T)
  let K1 := K.1
  let K2 := if dois then K.2 else K1
  let a1 := p.contas d K1 h T
  let a2 := if dois then p.contas d K2 h T else a1
  let vale := 0 ≤ q && q ≤ 1
  let ok : Fin p.ng → Bool := fun g =>
    let c := (cnt.get g).toNat
    c == 0 || !vale || (serve (K1.get g) (a1.get g) (idx q m c).1 && serve (K2.get g) (a2.get g) (idx q m c).2)
  if hok : allRows ok T = true then
    some ⟨Column.ofFnF64 p.ng (fun g =>
        let c := (cnt.get g).toNat
        if c = 0 || !vale then none else some (interp q m c (Float.ofBits (unflip (K1.get g))) (Float.ofBits (unflip (K2.get g))))) p.small T, by
      intro x
      have hx := allRows_spec _ _ hok x
      have hl := p.length_rowsOf_filterMap_lt d hn x.val
      have hc : (cnt.get x).toNat = ((p.rowsOf x.val).filterMap d.get).length := p.get_sumVals_count d h hn T x
      have e2 : a2 = p.contas d K2 h T := by
        simp only [a2, K2]
        split <;> rfl
      rw [Column.get_ofFnF64]
      unfold quantL
      simp only [ok, hc] at hx
      simp only [hc, id]
      split
      · rfl
      · rename_i h0
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h0
        simp only [Bool.or_eq_true, beq_iff_eq, h0.1, false_or] at hx
        rcases hx with hx | hx
        · exact absurd hx h0.2
        · obtain ⟨s1, s2⟩ := Bool.and_eq_true_iff.mp hx
          rw [e2] at s2
          rw [p.serve_spec d K1 h T x _ hl s1, p.serve_spec d K2 h T x _ hl s2]; rfl⟩
  else none

end Parts
end Tabulean
