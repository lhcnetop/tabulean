import Tabulean.Api.PartFold
import Tabulean.Compute.Quantile

/-! # `median` e `quantile` por partição

`candidatos` põe as chaves de cada partição em posições seguidas de um buffer e acha nele os valores
pedidos com `quickselect`. Nada disso é provado. `quantCol` confere cada candidato com uma passada sobre
as linhas (`Quant.of_cntOk`) e só então devolve a coluna, com a prova de que é `Quant.quantL` dos valores
de cada partição. -/

namespace Tabulean
open Raw Quant

namespace Parts
variable {n : Nat}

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

/-- Chaves candidatas de cada partição nas duas posições, com `2^b` tarefas. -/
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
  let get (f : ByteArray × ByteArray → ByteArray) : Buf UInt64 p.ng := Buf.ofFn p.ng (fun g =>
    rd64 (f (rs[g.val % P]?.getD (.empty, .empty))) (USize.ofNat (g.val / P))) p.small
  (get (·.1), get (·.2))

/-- Conta, por partição, os valores menores que o candidato e os iguais a ele. -/
def contas (p : Parts n) (d : Column .float64 n) (K : Buf UInt64 p.ng) (h : n * 8 < USize.size) (T : Nat) : Buf UInt64 p.ng :=
  p.foldVals d (fun a w i => cntStep (K.get ⟨p.g i, p.lt i⟩) a (keyB w)) h T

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
  rw [← e]; exact h2

/-- **Quantil de cada partição**, com até `T` tarefas. `none` se a conferência falhar. -/
def quantCol (p : Parts n) (q : Float) (m : QuantileMethod) (d : Column .float64 n) (h : n * 8 < USize.size) (hn : n < 2 ^ 31) (T : Nat) :
    Option { c : Column .float64 p.ng // ∀ x, c.get x = quantL q m ((p.rowsOf x.val).filterMap d.get) } :=
  -- tarefas além do número de partições não teriam trabalho
  let T := min T p.ng
  let cnt := p.foldVals d (fun a _ _ => a + 1) h T
  let dois := m == .midpoint || m == .linear
  let K := p.candidatos q m d cnt h (foldBits T)
  let K1 := K.1
  let K2 := if dois then K.2 else K1
  let a1 := p.contas d K1 h T
  let a2 := if dois then p.contas d K2 h T else a1
  let vale := 0 ≤ q && q ≤ 1
  let ok : Fin p.ng → Bool := fun g =>
    let c := (cnt.get g).toNat
    c == 0 || !vale || (serve (K1.get g) (a1.get g) (idx q m c).1 && serve (K2.get g) (a2.get g) (idx q m c).2)
  if hok : allRows ok T = true then
    some ⟨Column.ofFn p.ng (fun g =>
        let c := (cnt.get g).toNat
        if c = 0 || !vale then none else some (interp q m c (Float.ofBits (unflip (K1.get g))) (Float.ofBits (unflip (K2.get g))))) p.small, by
      intro x
      have hx := allRows_spec _ _ hok x
      have hl := p.length_rowsOf_filterMap_lt d hn x.val
      have hc : (cnt.get x).toNat = ((p.rowsOf x.val).filterMap d.get).length := p.get_foldVals_count d h hn T x
      have e2 : a2 = p.contas d K2 h T := by
        simp only [a2, K2]
        split <;> rfl
      rw [Column.get_ofFn, show DType.canon .float64 = id from funext (DType.canon_id .float64), Option.map_id]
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
