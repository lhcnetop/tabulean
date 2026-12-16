import Tabulean.Text.LevLoop
import Tabulean.Text.Span

/-! # `lev ≤ k` em textos longos

Em vez da tabela, guarda até onde se chega em cada diagonal com `e` edições (o algoritmo de Ukkonen). Uma posição é um par de restos
dos dois textos. Com uma edição a mais, chega-se à diagonal `c` por troca, a partir dela mesma, ou por remoção ou inserção, a partir
das vizinhas (`reach`); depois se pula o que os dois restos têm em comum. Na mesma diagonal basta a posição mais adiantada, porque
tirar um caractere de cada lado nunca aumenta a distância (`lev_le_cons_cons`). São no máximo `k` rodadas de `2k + 1` diagonais: o custo
depende de `k` e de comparar bytes iguais, 8 por vez, e não do produto dos comprimentos. -/

namespace Tabulean.Text
open Utf8

/-- Duas posições numa palavra; nunca é zero. -/
@[inline] def pack (p q : USize) : UInt64 := (p.toUInt64 + 1) * 4294967296 + q.toUInt64
@[inline] def packP (w : UInt64) : USize := (w / 4294967296 - 1).toUSize
@[inline] def packQ (w : UInt64) : USize := (w % 4294967296).toUSize

/-- O rascunho durante a busca: as palavras de `top` em diante, menos a do resultado, são zero. -/
abbrev Wv (top : Nat) := {t : ByteArray // t.size = 2056 ∧ ∀ c, top ≤ c → c < 256 → W64.read t c = 0}

theorem wvIx {t : ByteArray} (h : t.size = 2056) {c : USize} (hc : c.toNat ≤ 256) : c.toNat * 8 + 8 ≤ t.size ∧ t.size < USize.size := by
  rw [h]; exact ⟨by omega, small _ (by decide)⟩

@[inline] def Wv.get {top : Nat} (t : Wv top) (c : USize) (hc : c.toNat ≤ 256) : UInt64 := W64.uread t.1 c (wvIx t.2.1 hc)

@[inline] def Wv.set {top : Nat} (t : Wv top) (c : USize) (w : UInt64) (hc : c.toNat ≤ 256) (ht : c.toNat < top ∨ c.toNat = 256) : Wv top :=
  ⟨W64.uwrite t.1 c w (wvIx t.2.1 hc), by
    rw [W64.uwrite_eq]
    exact ⟨by rw [W64.size_write]; exact t.2.1, fun d h1 h2 => by rw [W64.read_write_ne _ _ _ _ (by omega)]; exact t.2.2 d h1 h2⟩⟩

theorem toNat_256 : (256 : USize).toNat = 256 := toNat_ofNat_lt (small 256 (by decide))

/-- A resposta, na palavra 256: 1 se a distância cabe no limite. -/
@[inline] def Wv.out {top : Nat} (t : Wv top) : UInt64 := t.get 256 (by rw [toNat_256]; decide)
@[inline] def Wv.found {top : Nat} (t : Wv top) : Wv top := t.set 256 1 (by rw [toNat_256]; decide) (.inr toNat_256)

/-- A posição mais adiantada a que se chega com uma edição a mais: troca, a partir de `o`; remoção, de `l`; inserção, de `r`. -/
@[inline] def reach (a b : ByteArray) (pe qe : USize) (ha : pe.toNat ≤ a.size) (hb : qe.toNat ≤ b.size) (l o r : UInt64) : UInt64 :=
  let x := if o = 0 then 0 else pack (nextU a (packP o) pe ha) (nextU b (packQ o) qe hb)
  let y := if l = 0 then 0 else pack (nextU a (packP l) pe ha) (packQ l)
  let z := if r = 0 then 0 else pack (packP r) (nextU b (packQ r) qe hb)
  let m := if x < y then y else x
  if m < z then z else m

/-- Uma rodada: as diagonais de `c` a `hi`, no próprio lugar; `l` é o que havia na diagonal `c - 1`. -/
def sweepGo (a b : ByteArray) (pe qe : USize) (ha : pe.toNat ≤ a.size) (hb : qe.toNat ≤ b.size) (sa : a.size < USize.size) (sb : b.size < USize.size)
    {top : Nat} (hi : USize) (hh : hi.toNat < top) (h2 : top < 256) (c : USize) (l : UInt64) (t : Wv top) : Wv top :=
  if h : c ≤ hi then
    have hc := USize.le_iff_toNat_le.mp h
    have e1 : (c + 1).toNat = c.toNat + 1 := by
      rw [usize_toNat_add_lt _ _ (by have := small 257 (by decide); have : (1 : USize).toNat = 1 := by simp
                                     omega)]; simp
    let o := t.get c (by omega)
    let r := t.get (c + 1) (by omega)
    let m := reach a b pe qe ha hb l o r
    if m = 0 then sweepGo a b pe qe ha hb sa sb hi hh h2 (c + 1) o (t.set c 0 (by omega) (by omega))
    else
      let p := packP m
      let q := packQ m
      if h : p ≤ pe ∧ q ≤ qe then
        let i := stripU a b p pe q qe (USize.le_iff_toNat_le.mp h.1) (USize.le_iff_toNat_le.mp h.2) ha hb sa sb
        let p := p + i
        let q := q + i
        if p = pe || q = qe then t.found
        else sweepGo a b pe qe ha hb sa sb hi hh h2 (c + 1) o (t.set c (pack p q) (by omega) (by omega))
      else t
  else t
termination_by hi.toNat + 1 - c.toNat
decreasing_by all_goals omega

/-- As rodadas que faltam: `e` edições já feitas, `rem` por fazer. A diagonal `B` é a do começo, e a `G` a do fim. -/
def wavesGo (a b : ByteArray) (pe qe : USize) (ha : pe.toNat ≤ a.size) (hb : qe.toNat ≤ b.size) (sa : a.size < USize.size) (sb : b.size < USize.size)
    {top : Nat} (h2 : top < 256) (B G : Nat) : (rem e : Nat) → Wv top → Wv top
  | 0, _, t => t
  | rem + 1, e, t =>
    let lo := max (B - (e + 1)) (G - rem)
    let hi := min (B + (e + 1)) (G + rem)
    if hh : 0 < lo ∧ lo ≤ hi ∧ hi < top then
      let t := sweepGo a b pe qe ha hb sa sb (USize.ofNat hi) (by rw [toNat_ofNat_lt (small _ (by omega))]; exact hh.2.2) h2 (USize.ofNat lo)
        (t.get (USize.ofNat (lo - 1)) (by rw [toNat_ofNat_lt (small _ (by omega))]; omega)) t
      if t.out = 0 then wavesGo a b pe qe ha hb sa sb h2 B G rem (e + 1) t else t
    else t

/-- Zera as palavras de `c` até antes de `top`. -/
def wipeW (top : USize) (h2 : top.toNat < 256) (c : USize) (t : Wv top.toNat) : Wv top.toNat :=
  if h : c < top then wipeW top h2 (c + 1) (t.set c 0 (by have := USize.lt_iff_toNat_lt.mp h; omega) (.inl (USize.lt_iff_toNat_lt.mp h))) else t
termination_by top.toNat - c.toNat
decreasing_by rw [usize_toNat_succ c top h]; have := USize.lt_iff_toNat_lt.mp h; omega

theorem Wv.read_set {top : Nat} (t : Wv top) (c : USize) (w : UInt64) (hc ht) (d : Nat) :
    W64.read (t.set c w hc ht).1 d = if c.toNat = d then w else W64.read t.1 d := by
  unfold set
  simp only [W64.uwrite_eq]
  split
  · rename_i h; subst h; have := wvIx t.2.1 hc; exact W64.read_write_self _ _ _ (by omega) this.2
  · rename_i h; exact W64.read_write_ne _ _ _ _ h

theorem Wv.get_eq {top : Nat} (t : Wv top) (c : USize) (hc) : t.get c hc = W64.read t.1 c.toNat := W64.uread_eq ..
theorem Wv.out_eq {top : Nat} (t : Wv top) : t.out = W64.read t.1 256 := by unfold out; rw [get_eq, toNat_256]

theorem wipeW_ok (top : USize) (h2 : top.toNat < 256) (c : USize) (t : Wv top.toNat) (h : ∀ d, d < c.toNat → W64.read t.1 d = 0) :
    ∀ d, d < 256 → W64.read (wipeW top h2 c t).1 d = 0 := by
  induction c, t using wipeW.induct (top := top) (h2 := h2) with
  | case1 c t hl ih =>
    unfold wipeW; rw [dite_eq_left hl]
    refine ih fun d hd => ?_
    rw [usize_toNat_succ c top hl] at hd
    rw [Wv.read_set]; split
    · rfl
    · exact h d (by omega)
  | case2 c t hl =>
    unfold wipeW; rw [dite_eq_right hl]
    intro d hd
    have := mt USize.lt_iff_toNat_lt.mpr hl
    by_cases k : d < c.toNat
    · exact h d k
    · exact t.2.2 d (by omega) hd

/-- `lev ≤ k`, com as posições depois do começo em comum, e os comprimentos `m` e `n` dos textos. -/
def waveU (k : Nat) (hk : k ≤ 120) (a b : ByteArray) (p pe q qe : USize) (ha : pe.toNat ≤ a.size) (hb : qe.toNat ≤ b.size) (sa : a.size < USize.size)
    (sb : b.size < USize.size) (m n : Nat) (t : Tab) : Tab :=
  if p = pe || q = qe then t.put 1
  else
    have et : (USize.ofNat (2 * k + 3)).toNat = 2 * k + 3 := toNat_ofNat_lt (small _ (by omega))
    have eb : (USize.ofNat (k + 1)).toNat = k + 1 := toNat_ofNat_lt (small _ (by omega))
    let t0 : Wv (USize.ofNat (2 * k + 3)).toNat := ⟨(t.put 0).1, (t.put 0).2.1, fun c _ h => (t.put 0).2.2 c h⟩
    let t1 := t0.set (USize.ofNat (k + 1)) (pack p q) (by omega) (by omega)
    let t2 := wavesGo a b pe qe ha hb sa sb (by omega) (k + 1) (k + 1 + m - n) k 0 t1
    let d := t2.out
    Tab.put ⟨(wipeW (USize.ofNat (2 * k + 3)) (by omega) 0 t2).1, (wipeW _ _ 0 t2).2.1, wipeW_ok _ _ 0 t2 fun d h => by simp at h⟩ d

/-! ## Duas posições numa palavra -/

theorem toNat_pack {p q : USize} (hp : p.toNat < 2 ^ 30) (hq : q.toNat < 2 ^ 30) : (pack p q).toNat = (p.toNat + 1) * 4294967296 + q.toNat := by
  unfold pack
  rw [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_add, USize.toNat_toUInt64, USize.toNat_toUInt64, show (1 : UInt64).toNat = 1 from rfl,
    show (4294967296 : UInt64).toNat = 4294967296 from rfl]
  omega

theorem pack_ne {p q : USize} (hp : p.toNat < 2 ^ 30) (hq : q.toNat < 2 ^ 30) : pack p q ≠ 0 := by
  intro h
  have := congrArg UInt64.toNat h
  rw [toNat_pack hp hq, show (0 : UInt64).toNat = 0 from rfl] at this; omega

theorem packP_pack {p q : USize} (hp : p.toNat < 2 ^ 30) (hq : q.toNat < 2 ^ 30) : packP (pack p q) = p := by
  have e := toNat_pack hp hq
  have d : (pack p q / 4294967296).toNat = p.toNat + 1 := by
    rw [UInt64.toNat_div, e, show (4294967296 : UInt64).toNat = 4294967296 from rfl]; omega
  apply USize.toNat_inj.mp
  unfold packP
  rw [UInt64.toNat_toUSize, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [d]; show 1 ≤ _; omega)), d, show (1 : UInt64).toNat = 1 from rfl,
    Nat.add_sub_cancel]
  exact Nat.mod_eq_of_lt (small _ (by omega))

theorem packQ_pack {p q : USize} (hp : p.toNat < 2 ^ 30) (hq : q.toNat < 2 ^ 30) : packQ (pack p q) = q := by
  apply USize.toNat_inj.mp
  unfold packQ
  rw [UInt64.toNat_toUSize, UInt64.toNat_mod, toNat_pack hp hq, show (4294967296 : UInt64).toNat = 4294967296 from rfl,
    show ((p.toNat + 1) * 4294967296 + q.toNat) % 4294967296 = q.toNat by omega]
  exact Nat.mod_eq_of_lt (small _ (by omega))

/-! ## Na mesma diagonal, mais adiantado é melhor -/

/-- Tirar um caractere de cada lado não aumenta a distância. -/
theorem lev_le_cons_cons {α : Type} [DecidableEq α] (x y : α) (xs ys : List α) : lev xs ys ≤ lev (x :: xs) (y :: ys) := by
  have h1 := lev_le_cons_left x xs ys
  have h2 := lev_le_cons_right y xs ys
  rw [lev_cons]; split <;> omega

theorem lev_drop_le {α : Type} [DecidableEq α] (t : Nat) : (xs ys : List α) → t ≤ xs.length → t ≤ ys.length → lev (xs.drop t) (ys.drop t) ≤ lev xs ys := by
  induction t with
  | zero => intro xs ys _ _; simp
  | succ t ih =>
    intro xs ys h1 h2
    match xs, ys, h1, h2 with
    | x :: xs, y :: ys, h1, h2 =>
      simp only [List.drop_succ_cons]
      exact Nat.le_trans (ih xs ys (by simpa using h1) (by simpa using h2)) (lev_le_cons_cons ..)

theorem diff_le (l r : List Char) : ((l.length : Int) - r.length).natAbs ≤ lev l r := by
  have h1 := lev_lower l r
  have h2 := lev_lower r l
  rw [lev_comm r l] at h2; omega

theorem length_le_enc (l : List Char) : l.length ≤ (enc l).length := by rw [length_eq]; exact List.countP_le_length

/-- Mais adiante nos bytes é mais adiante nos caracteres. -/
theorem drop_le {d : ByteArray} {p p' e : USize} {l : List Char} {i i' : Nat} (h : Span d p e (l.drop i)) (h' : Span d p' e (l.drop i')) (hi : i ≤ l.length)
    (hp : p.toNat ≤ p'.toNat) : i ≤ i' := by
  refine Classical.byContradiction fun k => ?_
  have e1 := congrArg List.length h.enc
  have e2 := congrArg List.length h'.enc
  rw [length_bs h.size] at e1; rw [length_bs h'.size] at e2
  have := List.take_append_drop (i - i') (l.drop i')
  rw [List.drop_drop, show i' + (i - i') = i by omega] at this
  rw [← this, enc_append, List.length_append] at e2
  have b := length_le_enc ((l.drop i').take (i - i'))
  rw [List.length_take, List.length_drop] at b
  have := h.le; have := h'.le
  omega

section
variable (a b : ByteArray) (pe qe : USize) (l r : List Char) (B : Nat)

/-- `w` guarda a posição em que faltam `l.drop i` e `r.drop j`. -/
def At (w : UInt64) (i j : Nat) : Prop := ∃ p q, w = pack p q ∧ Span a p pe (l.drop i) ∧ Span b q qe (r.drop j) ∧ i ≤ l.length ∧ j ≤ r.length

/-- O que há na diagonal `c`: nada, ou uma posição a que se chega com `e` edições. -/
def Cand (c e : Nat) (w : UInt64) : Prop := w = 0 ∨ ∃ i j, i + B = j + c ∧ c ≤ B + e ∧ B ≤ c + e ∧ At a b pe qe l r w i j ∧
  lev l r ≤ e + lev (l.drop i) (r.drop j)

/-- O mesmo, numa posição em que os próximos caracteres são diferentes. -/
def Live (c e : Nat) (w : UInt64) : Prop := w = 0 ∨ ∃ i j, i + B = j + c ∧ c ≤ B + e ∧ B ≤ c + e ∧ At a b pe qe l r w i j ∧
  lev l r ≤ e + lev (l.drop i) (r.drop j) ∧ ∃ x s y t, l.drop i = x :: s ∧ r.drop j = y :: t ∧ x ≠ y

/-- De `w` se chega ao fim com `v` edições. -/
def Has (c v : Nat) (w : UInt64) : Prop := ∃ i j, i + B = j + c ∧ At a b pe qe l r w i j ∧ lev (l.drop i) (r.drop j) ≤ v

variable {a b pe qe l r B}

theorem Live.mono {c e : Nat} {w : UInt64} (h : Live a b pe qe l r B c e w) : Live a b pe qe l r B c (e + 1) w := by
  rcases h with h | ⟨i, j, h1, h2, h3, h4, h5, h6⟩
  · exact .inl h
  · exact .inr ⟨i, j, h1, by omega, by omega, h4, by omega, h6⟩

variable (sa : a.size < 2 ^ 30) (sb : b.size < 2 ^ 30)
include sa sb

theorem At.ne {w : UInt64} {i j : Nat} (h : At a b pe qe l r w i j) : w ≠ 0 := by
  obtain ⟨p, q, rfl, h1, h2, _⟩ := h
  have := h1.le; have := h1.size; have := h2.le; have := h2.size
  exact pack_ne (by omega) (by omega)

theorem further {w w' : UInt64} {c i j i' j' : Nat} (h : At a b pe qe l r w i j) (h' : At a b pe qe l r w' i' j') (hd : i + B = j + c) (hd' : i' + B = j' + c)
    (hw : w.toNat ≤ w'.toNat) : lev (l.drop i') (r.drop j') ≤ lev (l.drop i) (r.drop j) := by
  obtain ⟨p, q, rfl, h1, h2, h3, h4⟩ := h
  obtain ⟨p', q', rfl, h1', h2', h3', h4'⟩ := h'
  have := h1.le; have := h1.size; have := h2.le; have := h2.size
  have := h1'.le; have := h1'.size; have := h2'.le; have := h2'.size
  rw [toNat_pack (by omega) (by omega), toNat_pack (by omega) (by omega)] at hw
  have hi := drop_le h1 h1' h3 (by omega)
  have := lev_drop_le (i' - i) (l.drop i) (r.drop j) (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
  rwa [List.drop_drop, List.drop_drop, show i + (i' - i) = i' by omega, show j + (i' - i) = j' by omega] at this

/-- O maior de dois é o mais adiantado. -/
theorem max_ok {c e : Nat} {x y : UInt64} (hx : Cand a b pe qe l r B c e x) (hy : Cand a b pe qe l r B c e y) :
    Cand a b pe qe l r B c e (if x < y then y else x) ∧
      ∀ v, Has a b pe qe l r B c v x ∨ Has a b pe qe l r B c v y → Has a b pe qe l r B c v (if x < y then y else x) := by
  have up : ∀ {x y : UInt64} {v : Nat}, x.toNat ≤ y.toNat → Cand a b pe qe l r B c e y → Has a b pe qe l r B c v x → Has a b pe qe l r B c v y := by
    rintro x y v hxy hy ⟨i, j, h1, h2, h3⟩
    rcases hy with rfl | ⟨i', j', g1, _, _, g2, _⟩
    · exact absurd (UInt64.toNat_inj.mp (Nat.le_zero.mp hxy)) (h2.ne sa sb)
    · exact ⟨i', j', g1, g2, Nat.le_trans (further sa sb h2 g2 h1 g1 hxy) h3⟩
  split
  · rename_i h
    have h := UInt64.lt_iff_toNat_lt.mp h
    exact ⟨hy, fun v k => k.elim (up (by omega) hy) id⟩
  · rename_i h
    have h := mt UInt64.lt_iff_toNat_lt.mpr h
    exact ⟨hx, fun v k => k.elim id (up (by omega) hx)⟩

/-- **`reach` acha a melhor posição da diagonal `c` com uma edição a mais.** `L`, `o` e `R` são o que havia em `c - 1`, `c` e `c + 1`. -/
theorem reach_ok {ha hb} {c e : Nat} {L o R : UInt64} (hL : Live a b pe qe l r B c e L) (ho : Live a b pe qe l r B (c + 1) e o) (hR : Live a b pe qe l r B (c + 2) e R) :
    Cand a b pe qe l r B (c + 1) (e + 1) (reach a b pe qe ha hb L o R) ∧
    ∀ v, (∃ i j, i + B = j + (c + 1) ∧ At a b pe qe l r o i j ∧ lev (l.drop (i + 1)) (r.drop (j + 1)) ≤ v) ∨
        (∃ i j, i + B = j + c ∧ At a b pe qe l r L i j ∧ lev (l.drop (i + 1)) (r.drop j) ≤ v) ∨
        (∃ i j, i + B = j + (c + 2) ∧ At a b pe qe l r R i j ∧ lev (l.drop i) (r.drop (j + 1)) ≤ v) →
      Has a b pe qe l r B (c + 1) v (reach a b pe qe ha hb L o R) := by
  -- o que há numa diagonal, com as posições seguintes dos dois lados
  have key : ∀ {c : Nat} {w : UInt64}, Live a b pe qe l r B c e w → w ≠ 0 → ∃ i j, i + B = j + c ∧ c ≤ B + e ∧ B ≤ c + e ∧
      i + 1 ≤ l.length ∧ j + 1 ≤ r.length ∧ lev l r ≤ e + lev (l.drop i) (r.drop j) ∧
      Span a (packP w) pe (l.drop i) ∧ Span b (packQ w) qe (r.drop j) ∧ Span a (nextU a (packP w) pe ha) pe (l.drop (i + 1)) ∧
      Span b (nextU b (packQ w) qe hb) qe (r.drop (j + 1)) ∧ lev (l.drop i) (r.drop j) ≤ lev (l.drop (i + 1)) (r.drop (j + 1)) + 1 ∧
      lev (l.drop i) (r.drop j) ≤ lev (l.drop (i + 1)) (r.drop j) + 1 ∧ lev (l.drop i) (r.drop j) ≤ lev (l.drop i) (r.drop (j + 1)) + 1 := by
    intro c w h h0
    rcases h with h | ⟨i, j, h1, h2, h3, ⟨p, q, rfl, s1, s2, _⟩, h5, x, s, y, t, ex, ey, _⟩
    · exact absurd h h0
    · have z1 := s1.le; have z2 := s1.size; have z3 := s2.le; have z4 := s2.size
      have e1 : l.drop (i + 1) = s := by rw [← List.drop_drop, ex]; rfl
      have e2 : r.drop (j + 1) = t := by rw [← List.drop_drop, ey]; rfl
      have n1 := congrArg List.length ex
      have n2 := congrArg List.length ey
      simp only [List.length_drop, List.length_cons] at n1 n2
      rw [packP_pack (by omega) (by omega), packQ_pack (by omega) (by omega)]
      refine ⟨i, j, h1, h2, h3, by omega, by omega, h5, s1, s2, ?_⟩
      rw [e1, e2]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [ex] at s1; exact s1.next
      · rw [ey] at s2; exact s2.next
      · rw [ex, ey]; exact lev_cons_cons_le ..
      · rw [ex]; exact lev_cons_left_le ..
      · rw [ey]; exact lev_cons_right_le ..
  -- cada tentativa
  have one : ∀ {c c' : Nat} {w n : UInt64} {di dj : Nat}, Live a b pe qe l r B c e w → (di = 1 ∧ dj = 1 ∧ n = pack (nextU a (packP w) pe ha) (nextU b (packQ w) qe hb) ∨
        di = 1 ∧ dj = 0 ∧ n = pack (nextU a (packP w) pe ha) (packQ w) ∨ di = 0 ∧ dj = 1 ∧ n = pack (packP w) (nextU b (packQ w) qe hb)) → c + di = c' + dj →
      Cand a b pe qe l r B c' (e + 1) (if w = 0 then 0 else n) ∧
      ∀ v, (∃ i j, i + B = j + c ∧ At a b pe qe l r w i j ∧ lev (l.drop (i + di)) (r.drop (j + dj)) ≤ v) → Has a b pe qe l r B c' v (if w = 0 then 0 else n) := by
    intro c c' w n di dj hw hn hc
    by_cases h0 : w = 0
    · rw [ite_eq_left h0]
      exact ⟨.inl rfl, fun v ⟨i, j, _, h, _⟩ => absurd h0 (h.ne sa sb)⟩
    · rw [ite_eq_right h0]
      obtain ⟨i, j, h1, h2, h3, h4, h5, h6, s1, s2, s3, s4, t1, t2, t3⟩ := key hw h0
      have hat : At a b pe qe l r n (i + di) (j + dj) ∧ lev (l.drop i) (r.drop j) ≤ lev (l.drop (i + di)) (r.drop (j + dj)) + 1 := by
        rcases hn with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact ⟨⟨_, _, rfl, s3, s4, h4, h5⟩, t1⟩
        · exact ⟨⟨_, _, rfl, s3, s2, h4, by omega⟩, t2⟩
        · exact ⟨⟨_, _, rfl, s1, s4, by omega, h5⟩, t3⟩
      refine ⟨.inr ⟨i + di, j + dj, by omega, by omega, by omega, hat.1, by omega⟩, ?_⟩
      rintro v ⟨i', j', g1, ⟨p', q', rfl, u1, u2, u3, u4⟩, g3⟩
      have z1 := u1.le; have z2 := u1.size; have z3 := u2.le; have z4 := u2.size
      rw [packP_pack (by omega) (by omega)] at s1
      have a1 := drop_le s1 u1 (by omega) (Nat.le_refl _)
      have a2 := drop_le u1 s1 u3 (Nat.le_refl _)
      obtain rfl : i' = i := by omega
      obtain rfl : j' = j := by omega
      exact ⟨_, _, by omega, hat.1, g3⟩
  obtain ⟨x1, x2⟩ := one (c' := c + 1) ho (.inl ⟨rfl, rfl, rfl⟩) rfl
  obtain ⟨y1, y2⟩ := one (c' := c + 1) hL (.inr (.inl ⟨rfl, rfl, rfl⟩)) rfl
  obtain ⟨z1, z2⟩ := one (c' := c + 1) hR (.inr (.inr ⟨rfl, rfl, rfl⟩)) rfl
  obtain ⟨m1, m2⟩ := max_ok sa sb x1 y1
  obtain ⟨n1, n2⟩ := max_ok sa sb m1 z1
  refine ⟨n1, fun v h => n2 v ?_⟩
  rcases h with h | h | h
  · exact .inl (m2 v (.inl (x2 v h)))
  · exact .inl (m2 v (.inr (y2 v h)))
  · exact .inr (z2 v h)

/-- **Uma rodada.** Com as posições de `e` edições no rascunho, saem as de `e + 1`; ou a resposta é 1, e a distância cabe no limite
`e + 1 + rem`. Se alguma tentativa que falta fazer chega ao fim com `rem` edições, uma das posições que saem também chega. -/
theorem sweepGo_ok {ha hb sa' sb'} {top : Nat} (hi : USize) (hh : hi.toNat < top) (h2 : top < 256) (e rem G : Nat) (hG : G + r.length = B + l.length)
    (h1 : hi.toNat ≤ G + rem) (ea : edge a pe.toNat = true) (eb : edge b qe.toNat = true)
    (c : USize) (L : UInt64) (t : Wv top) (hc : G ≤ c.toNat + rem) (h0 : 0 < c.toNat) (hz : W64.read t.1 256 = 0)
    (hL : Live a b pe qe l r B (c.toNat - 1) e L) (new : ∀ d, d < c.toNat → Live a b pe qe l r B d (e + 1) (W64.read t.1 d))
    (old : ∀ d, c.toNat ≤ d → d < 256 → Live a b pe qe l r B d e (W64.read t.1 d)) :
    let t' := sweepGo a b pe qe ha hb sa' sb' hi hh h2 c L t
    (W64.read t'.1 256 = 1 ∧ lev l r ≤ e + 1 + rem) ∨
    (W64.read t'.1 256 = 0 ∧ (∀ d, d < 256 → Live a b pe qe l r B d (e + 1) (W64.read t'.1 d)) ∧
      ((∃ d, d < c.toNat ∧ d < 256 ∧ Has a b pe qe l r B d rem (W64.read t.1 d)) ∨
        (∃ d, c.toNat ≤ d ∧ d ≤ hi.toNat ∧ Has a b pe qe l r B d rem
          (reach a b pe qe ha hb (if d = c.toNat then L else W64.read t.1 (d - 1)) (W64.read t.1 d) (W64.read t.1 (d + 1)))) →
        ∃ d, d < 256 ∧ Has a b pe qe l r B d rem (W64.read t'.1 d))) := by
  intro t'
  -- grava `w` na diagonal `c` e segue
  have go : ∀ (c : USize) (L : UInt64) (t : Wv top) (w : UInt64) (hc1 hc2), c.toNat ≤ hi.toNat → (c + 1).toNat = c.toNat + 1 →
      G ≤ c.toNat + rem → 0 < c.toNat → W64.read t.1 256 = 0 → 
      (∀ d, d < c.toNat → Live a b pe qe l r B d (e + 1) (W64.read t.1 d)) → (∀ d, c.toNat ≤ d → d < 256 → Live a b pe qe l r B d e (W64.read t.1 d)) →
      Live a b pe qe l r B c.toNat (e + 1) w →
      (Has a b pe qe l r B c.toNat rem (reach a b pe qe ha hb L (W64.read t.1 c.toNat) (W64.read t.1 (c.toNat + 1))) → Has a b pe qe l r B c.toNat rem w) →
      (∀ t' : Wv top, (G ≤ (c + 1).toNat + rem → 0 < (c + 1).toNat → W64.read (t.set c w hc1 hc2).1 256 = 0 →
          Live a b pe qe l r B ((c + 1).toNat - 1) e (W64.read t.1 c.toNat) →
          (∀ d, d < (c + 1).toNat → Live a b pe qe l r B d (e + 1) (W64.read (t.set c w hc1 hc2).1 d)) →
          (∀ d, (c + 1).toNat ≤ d → d < 256 → Live a b pe qe l r B d e (W64.read (t.set c w hc1 hc2).1 d)) →
          (W64.read t'.1 256 = 1 ∧ lev l r ≤ e + 1 + rem) ∨
          (W64.read t'.1 256 = 0 ∧ (∀ d, d < 256 → Live a b pe qe l r B d (e + 1) (W64.read t'.1 d)) ∧
            ((∃ d, d < (c + 1).toNat ∧ d < 256 ∧ Has a b pe qe l r B d rem (W64.read (t.set c w hc1 hc2).1 d)) ∨
              (∃ d, (c + 1).toNat ≤ d ∧ d ≤ hi.toNat ∧ Has a b pe qe l r B d rem
                (reach a b pe qe ha hb (if d = (c + 1).toNat then W64.read t.1 c.toNat else W64.read (t.set c w hc1 hc2).1 (d - 1))
                  (W64.read (t.set c w hc1 hc2).1 d) (W64.read (t.set c w hc1 hc2).1 (d + 1)))) →
              ∃ d, d < 256 ∧ Has a b pe qe l r B d rem (W64.read t'.1 d)))) →
        (W64.read t'.1 256 = 1 ∧ lev l r ≤ e + 1 + rem) ∨
        (W64.read t'.1 256 = 0 ∧ (∀ d, d < 256 → Live a b pe qe l r B d (e + 1) (W64.read t'.1 d)) ∧
          ((∃ d, d < c.toNat ∧ d < 256 ∧ Has a b pe qe l r B d rem (W64.read t.1 d)) ∨
            (∃ d, c.toNat ≤ d ∧ d ≤ hi.toNat ∧ Has a b pe qe l r B d rem
              (reach a b pe qe ha hb (if d = c.toNat then L else W64.read t.1 (d - 1)) (W64.read t.1 d) (W64.read t.1 (d + 1)))) →
            ∃ d, d < 256 ∧ Has a b pe qe l r B d rem (W64.read t'.1 d)))) := by
    intro c L t w hc1 hc2 hle hs hc h0 hz new old hw best t' ih
    have rs := t.read_set c w hc1 hc2
    have ne : ∀ d, c.toNat ≠ d → W64.read (t.set c w hc1 hc2).1 d = W64.read t.1 d := fun d h => by rw [rs, ite_eq_right h]
    have se : W64.read (t.set c w hc1 hc2).1 c.toNat = w := by rw [rs, ite_eq_left rfl]
    rcases ih (by omega) (by omega) (by rw [ne _ (by omega)]; exact hz) (by rw [hs, Nat.add_sub_cancel]; exact old _ (Nat.le_refl _) (by omega))
      (fun d hd => by
        by_cases k : c.toNat = d
        · subst k; rw [se]; exact hw
        · rw [ne _ k]; exact new d (by omega))
      (fun d h1 h2 => by rw [ne _ (by omega)]; exact old d (by omega) h2) with h | ⟨h1, h2, h3⟩
    · exact .inl h
    · refine .inr ⟨h1, h2, fun h => h3 ?_⟩
      rcases h with ⟨d, g1, g2, g3⟩ | ⟨d, g1, g2, g3⟩
      · exact .inl ⟨d, by omega, g2, by rw [ne _ (by omega)]; exact g3⟩
      · by_cases k : d = c.toNat
        · subst k
          rw [ite_eq_left rfl] at g3
          exact .inl ⟨c.toNat, by omega, by omega, by rw [se]; exact best g3⟩
        · refine .inr ⟨d, by omega, g2, ?_⟩
          rw [ite_eq_right k] at g3
          rw [ne d (by omega), ne (d + 1) (by omega)]
          by_cases k' : d = (c + 1).toNat
          · rw [ite_eq_left k']
            rwa [show d - 1 = c.toNat by omega] at g3
          · rw [ite_eq_right k', ne (d - 1) (by omega)]; exact g3
  -- a melhor posição da diagonal `c`
  have best : ∀ (c : USize) (L : UInt64) (t : Wv top), c.toNat ≤ hi.toNat → 0 < c.toNat → Live a b pe qe l r B (c.toNat - 1) e L →
      (∀ d, c.toNat ≤ d → d < 256 → Live a b pe qe l r B d e (W64.read t.1 d)) →
      Cand a b pe qe l r B c.toNat (e + 1) (reach a b pe qe ha hb L (W64.read t.1 c.toNat) (W64.read t.1 (c.toNat + 1))) := by
    intro c L t h1 h0 hL old
    have o1 := old c.toNat (Nat.le_refl _) (by omega)
    have o2 := old (c.toNat + 1) (by omega) (by omega)
    obtain ⟨c', hc'⟩ : ∃ c', c.toNat = c' + 1 := ⟨c.toNat - 1, by omega⟩
    rw [hc'] at o1 o2 hL ⊢
    exact (reach_ok sa sb hL o1 o2).1
  show (W64.read t'.1 256 = 1 ∧ _) ∨ _
  simp only [t']
  clear t'
  induction c, L, t using sweepGo.induct (a := a) (b := b) (pe := pe) (qe := qe) (ha := ha) (hb := hb) (sa := sa') (sb := sb') (hi := hi) (hh := hh) (h2 := h2) with
  | case1 c L t h hle hs o R m hm ih =>
    have eo : o = W64.read t.1 c.toNat := t.get_eq ..
    have eR : R = W64.read t.1 (c.toNat + 1) := by rw [← hs]; exact t.get_eq ..
    unfold sweepGo
    rw [dite_eq_left h]
    simp only
    rw [ite_eq_left hm]
    simp only [m, eo, eR] at hm
    refine go c L t 0 (by omega) (by omega) hle hs hc h0 hz new old (.inl rfl) (fun h => ?_) _ fun a1 a2 a3 a4 a5 a6 => ?_
    · rw [hm] at h; obtain ⟨_, _, _, h, _⟩ := h; exact absurd rfl (h.ne sa sb)
    · rw [← eo] at a4 ⊢; exact ih a1 a2 a3 a4 a5 a6
  | case2 c L t h hle hs o R m hm p q hpq i p' q' hend =>
    have eo : o = W64.read t.1 c.toNat := t.get_eq ..
    have eR : R = W64.read t.1 (c.toNat + 1) := by rw [← hs]; exact t.get_eq ..
    unfold sweepGo
    rw [dite_eq_left h]
    simp only
    rw [ite_eq_right hm, dite_eq_left hpq, ite_eq_left hend]
    have cand := best c L t hle h0 hL old
    rw [← eo, ← eR] at cand
    rcases cand with cand | ⟨i0, j0, g1, g2, g3, ⟨x, y, g4, s1, s2, g5, g6⟩, g7⟩
    · exact absurd cand hm
    · have z1 := s1.le; have z2 := s1.size; have z3 := s2.le; have z4 := s2.size
      have e1 : p = x := by simp only [p, m, g4]; exact packP_pack (by omega) (by omega)
      have e2 : q = y := by simp only [q, m, g4]; exact packQ_pack (by omega) (by omega)
      rw [← e1] at s1; rw [← e2] at s2
      obtain ⟨u, l', r', f1, f2, f3, f4, _⟩ := strip_span s1 s2 ea eb sa' sb'
      refine .inl ⟨?_, ?_⟩
      · unfold Wv.found; rw [Wv.read_set, ite_eq_left toNat_256]
      · rw [f1, f2, lev_append_left] at g7
        have n1 := congrArg List.length f1
        have n2 := congrArg List.length f2
        rw [List.length_drop, List.length_append] at n1 n2
        have up := lev_upper l' r'
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hend
        rcases hend with k | k
        · have := f3.nil_iff.mp k
          subst this
          simp only [List.length_nil] at n1 up
          omega
        · have := f4.nil_iff.mp k
          subst this
          simp only [List.length_nil] at n2 up
          omega
  | case3 c L t h hle hs o R m hm p q hpq i p' q' hend ih =>
    have eo : o = W64.read t.1 c.toNat := t.get_eq ..
    have eR : R = W64.read t.1 (c.toNat + 1) := by rw [← hs]; exact t.get_eq ..
    unfold sweepGo
    rw [dite_eq_left h]
    simp only
    rw [ite_eq_right hm, dite_eq_left hpq, ite_eq_right hend]
    have cand := best c L t hle h0 hL old
    have em : m = reach a b pe qe ha hb L (W64.read t.1 c.toNat) (W64.read t.1 (c.toNat + 1)) := by rw [← eo, ← eR]
    rw [← em] at cand
    rcases cand with cand | ⟨i0, j0, g1, g2, g3, g4, g7⟩
    · exact absurd cand hm
    · obtain ⟨x, y, g4', s1, s2, g5, g6⟩ := id g4
      have z1 := s1.le; have z2 := s1.size; have z3 := s2.le; have z4 := s2.size
      have e1 : p = x := by simp only [p, g4']; exact packP_pack (by omega) (by omega)
      have e2 : q = y := by simp only [q, g4']; exact packQ_pack (by omega) (by omega)
      rw [← e1] at s1; rw [← e2] at s2
      obtain ⟨u, l', r', f1, f2, f3, f4, f5⟩ := strip_span s1 s2 ea eb sa' sb'
      have n1 := congrArg List.length f1
      have n2 := congrArg List.length f2
      rw [List.length_drop, List.length_append] at n1 n2
      have d1 : l.drop (i0 + u.length) = l' := by rw [← List.drop_drop, f1]; simp
      have d2 : r.drop (j0 + u.length) = r' := by rw [← List.drop_drop, f2]; simp
      have hat : At a b pe qe l r (pack p' q') (i0 + u.length) (j0 + u.length) :=
        ⟨p', q', rfl, by rw [d1]; exact f3, by rw [d2]; exact f4, by omega, by omega⟩
      have hlev : lev (l.drop i0) (r.drop j0) = lev l' r' := by rw [f1, f2, lev_append_left]
      refine go c L t (pack p' q') (by omega) (by omega) hle hs hc h0 hz new old ?_ (fun h => ?_) _ fun a1 a2 a3 a4 a5 a6 => ?_
      · refine .inr ⟨_, _, by omega, g2, g3, hat, by rw [d1, d2, ← hlev]; exact g7, ?_⟩
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hend
        rw [d1, d2]
        have k1 := mt f3.nil_iff.mpr hend.1
        have k2 := mt f4.nil_iff.mpr hend.2
        cases l' with
        | nil => exact absurd rfl k1
        | cons x s => cases r' with
          | nil => exact absurd rfl k2
          | cons y t => exact ⟨x, s, y, t, rfl, rfl, f5 x y s t rfl rfl⟩
      · rw [← em] at h
        obtain ⟨i1, j1, w1, w2, w3⟩ := h
        refine ⟨_, _, by omega, hat, ?_⟩
        rw [d1, d2, ← hlev]
        exact Nat.le_trans (further sa sb w2 g4 w1 g1 (Nat.le_refl _)) w3
      · rw [← eo] at a4 ⊢; exact ih a1 a2 a3 a4 a5 a6
  | case4 c L t h hle hs o R m hm p q hpq =>
    exfalso
    have eo : o = W64.read t.1 c.toNat := t.get_eq ..
    have eR : R = W64.read t.1 (c.toNat + 1) := by rw [← hs]; exact t.get_eq ..
    have cand := best c L t hle h0 hL old
    rw [← eo, ← eR] at cand
    rcases cand with cand | ⟨i0, j0, g1, g2, g3, ⟨x, y, g4, s1, s2, g5, g6⟩, g7⟩
    · exact absurd cand hm
    · have z1 := s1.le; have z2 := s1.size; have z3 := s2.le; have z4 := s2.size
      have e1 : p = x := by simp only [p, m, g4]; exact packP_pack (by omega) (by omega)
      have e2 : q = y := by simp only [q, m, g4]; exact packQ_pack (by omega) (by omega)
      rw [e1, e2] at hpq
      exact hpq ⟨USize.le_iff_toNat_le.mpr z1, USize.le_iff_toNat_le.mpr z3⟩
  | case5 c L t h =>
    have h := mt USize.le_iff_toNat_le.mpr h
    unfold sweepGo
    rw [dite_eq_right (mt USize.le_iff_toNat_le.mp h)]
    refine .inr ⟨hz, fun d hd => ?_, ?_⟩
    · by_cases k : d < c.toNat
      · exact new d k
      · exact (old d (by omega) hd).mono
    · rintro (⟨d, _, g2, g3⟩ | ⟨d, g1, g2, _⟩)
      · exact ⟨d, g2, g3⟩
      · omega

/-- **As rodadas decidem se a distância cabe no limite.** -/
theorem wavesGo_ok {ha hb sa' sb'} {top : Nat} (h2 : top < 256) (G k : Nat) (hG : G + r.length = B + l.length) (ea : edge a pe.toNat = true)
    (eb : edge b qe.toNat = true) (hB : B = k + 1) (ht : top = 2 * k + 3) (rem e : Nat) (t : Wv top) (hk : e + rem = k) (hz : W64.read t.1 256 = 0)
    (live : ∀ d, d < 256 → Live a b pe qe l r B d e (W64.read t.1 d))
    (has : lev l r ≤ k → ∃ d, d < 256 ∧ Has a b pe qe l r B d rem (W64.read t.1 d)) :
    W64.read (wavesGo a b pe qe ha hb sa' sb' h2 B G rem e t).1 256 = if lev l r ≤ k then 1 else 0 := by
  -- uma posição guardada, com a distância que falta
  have pos : ∀ {d e v : Nat} {w : UInt64}, Live a b pe qe l r B d e w → Has a b pe qe l r B d v w → ∃ i j, i + B = j + d ∧ d ≤ B + e ∧ B ≤ d + e ∧
      At a b pe qe l r w i j ∧ lev (l.drop i) (r.drop j) ≤ v ∧ ∃ x s y t, l.drop i = x :: s ∧ r.drop j = y :: t ∧ x ≠ y := by
    rintro d e v w hl ⟨i, j, h1, h2, h3⟩
    rcases hl with rfl | ⟨i', j', g1, g2, g3, g4, _, g6⟩
    · exact absurd rfl (h2.ne sa sb)
    · exact ⟨i', j', g1, g2, g3, g4, Nat.le_trans (further sa sb h2 g4 h1 g1 (Nat.le_refl _)) h3, g6⟩
  induction rem generalizing e t with
  | zero =>
    unfold wavesGo
    rw [hz, ite_eq_right]
    intro h
    obtain ⟨d, h1, h2⟩ := has h
    obtain ⟨i, j, _, _, _, _, h3, x, s, y, u, ex, ey, hne⟩ := pos (live d h1) h2
    have := lev_eq_zero.mp (Nat.le_zero.mp h3)
    rw [ex, ey] at this
    exact hne (List.cons.inj this).1
  | succ rem ih =>
    -- a tentativa que dá certo, e a diagonal em que ela cai
    have next : lev l r ≤ k → ∃ c, B ≤ c + (e + 1) ∧ c ≤ B + (e + 1) ∧ G ≤ c + rem ∧ c ≤ G + rem ∧ Has a b pe qe l r B c rem
        (reach a b pe qe ha hb (W64.read t.1 (c - 1)) (W64.read t.1 c) (W64.read t.1 (c + 1))) := by
      intro h
      obtain ⟨d, h1, h2⟩ := has h
      obtain ⟨i, j, g1, g2, g3, g4, g5, x, s, y, u, ex, ey, hne⟩ := pos (live d h1) h2
      have n1 := congrArg List.length ex
      have n2 := congrArg List.length ey
      simp only [List.length_drop, List.length_cons] at n1 n2
      have e1 : l.drop (i + 1) = s := by rw [← List.drop_drop, ex]; rfl
      have e2 : r.drop (j + 1) = u := by rw [← List.drop_drop, ey]; rfl
      rw [ex, ey, lev_cons, ite_eq_right hne, ← ex, ← ey, ← e1, ← e2] at g5
      have pick : ∀ c, 0 < c → c < 255 → (∃ i j, i + B = j + c ∧ At a b pe qe l r (W64.read t.1 c) i j ∧ lev (l.drop (i + 1)) (r.drop (j + 1)) ≤ rem) ∨
          (∃ i j, i + B = j + (c - 1) ∧ At a b pe qe l r (W64.read t.1 (c - 1)) i j ∧ lev (l.drop (i + 1)) (r.drop j) ≤ rem) ∨
          (∃ i j, i + B = j + (c + 1) ∧ At a b pe qe l r (W64.read t.1 (c + 1)) i j ∧ lev (l.drop i) (r.drop (j + 1)) ≤ rem) →
          Has a b pe qe l r B c rem (reach a b pe qe ha hb (W64.read t.1 (c - 1)) (W64.read t.1 c) (W64.read t.1 (c + 1))) := by
        intro c h0 hc h
        obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
        exact (reach_ok sa sb (live c' (by omega)) (live (c' + 1) (by omega)) (live (c' + 2) (by omega))).2 rem h
      by_cases q1 : lev (l.drop (i + 1)) (r.drop (j + 1)) ≤ rem
      · have := diff_le (l.drop (i + 1)) (r.drop (j + 1))
        rw [List.length_drop, List.length_drop] at this
        exact ⟨d, by omega, by omega, by omega, by omega, pick d (by omega) (by omega) (.inl ⟨i, j, g1, g4, q1⟩)⟩
      · by_cases q2 : lev (l.drop (i + 1)) (r.drop j) ≤ rem
        · have := diff_le (l.drop (i + 1)) (r.drop j)
          rw [List.length_drop, List.length_drop] at this
          exact ⟨d + 1, by omega, by omega, by omega, by omega, pick (d + 1) (by omega) (by omega) (.inr (.inl ⟨i, j, g1, g4, q2⟩))⟩
        · have q3 : lev (l.drop i) (r.drop (j + 1)) ≤ rem := by omega
          have := diff_le (l.drop i) (r.drop (j + 1))
          rw [List.length_drop, List.length_drop] at this
          refine ⟨d - 1, by omega, by omega, by omega, by omega, pick (d - 1) (by omega) (by omega) (.inr (.inr ⟨i, j, by omega, ?_, q3⟩))⟩
          rw [show d - 1 + 1 = d by omega]; exact g4
    unfold wavesGo
    simp only
    split
    · rename_i hh
      have el : (USize.ofNat (max (B - (e + 1)) (G - rem))).toNat = max (B - (e + 1)) (G - rem) := toNat_ofNat_lt (small _ (by omega))
      have eh : (USize.ofNat (min (B + (e + 1)) (G + rem))).toNat = min (B + (e + 1)) (G + rem) := toNat_ofNat_lt (small _ (by omega))
      have ep : (USize.ofNat (max (B - (e + 1)) (G - rem) - 1)).toNat = max (B - (e + 1)) (G - rem) - 1 := toNat_ofNat_lt (small _ (by omega))
      have sw := sweepGo_ok sa sb (ha := ha) (hb := hb) (sa' := sa') (sb' := sb') (USize.ofNat (min (B + (e + 1)) (G + rem))) (by rw [eh]; exact hh.2.2) h2
        e rem G hG (by rw [eh]; omega) ea eb (USize.ofNat (max (B - (e + 1)) (G - rem)))
        (t.get (USize.ofNat (max (B - (e + 1)) (G - rem) - 1)) (by omega)) t (by omega) (by omega) hz
        (by rw [Wv.get_eq, ep, el]; exact live _ (by omega)) (fun d hd => (live d (by omega)).mono) (fun d _ hd => live d hd)
      simp only [Wv.out_eq]
      rcases sw with ⟨s1, s2⟩ | ⟨s1, s2, s3⟩
      · rw [ite_eq_right (by rw [s1]; decide), s1, ite_eq_left (by omega)]
      · rw [ite_eq_left s1]
        refine ih (e + 1) _ (by omega) s1 s2 fun h => s3 (.inr ?_)
        obtain ⟨c, c1, c2, c3, c4, c5⟩ := next h
        refine ⟨c, by omega, by omega, ?_⟩
        rw [Wv.get_eq, ep, el]
        split
        · rename_i q; rw [← q]; exact c5
        · exact c5
    · rename_i hh
      rw [hz, ite_eq_right]
      intro h
      obtain ⟨c, c1, c2, c3, c4, _⟩ := next h
      omega

end

theorem waveU_ok {k : Nat} {hk : k ≤ 120} {a b : ByteArray} {p pe q qe : USize} {l r : List Char} (hl : Span a p pe l) (hr : Span b q qe r)
    (sa : a.size < 2 ^ 30) (sb : b.size < 2 ^ 30) {sa' sb'} (ea : edge a pe.toNat = true) (eb : edge b qe.toNat = true)
    (hne : ∀ x y s t, l = x :: s → r = y :: t → x ≠ y) {m n : Nat} (hd : m + r.length = n + l.length) (hdk : ((l.length : Int) - r.length).natAbs ≤ k) (t : Tab) :
    (waveU k hk a b p pe q qe hl.size hr.size sa' sb' m n t).res = if lev l r ≤ k then 1 else 0 := by
  have z1 := hl.le; have z2 := hl.size; have z3 := hr.le; have z4 := hr.size
  unfold waveU
  split
  · rename_i h
    rw [Tab.res_put, ite_eq_left]
    have up := lev_upper l r
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · have := hl.nil_iff.mp h; subst this; simp only [List.length_nil] at up hdk; omega
    · have := hr.nil_iff.mp h; subst this; simp only [List.length_nil] at up hdk; omega
  · rename_i h
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h
    have eb' : (USize.ofNat (k + 1)).toNat = k + 1 := toNat_ofNat_lt (small _ (by omega))
    have et : (USize.ofNat (2 * k + 3)).toNat = 2 * k + 3 := toNat_ofNat_lt (small _ (by omega))
    simp only [Tab.res_put, Wv.out_eq]
    have hat : At a b pe qe l r (pack p q) 0 0 := ⟨p, q, rfl, by simpa using hl, by simpa using hr, by omega, by omega⟩
    have z0 : ∀ d, d < 256 → W64.read (t.put 0).1 d = 0 := (t.put 0).2.2
    have zr : W64.read (t.put 0).1 256 = 0 := by
      have := t.res_put 0
      unfold Tab.res at this
      rwa [W64.uread_eq, toNat_256] at this
    refine wavesGo_ok sa sb (B := k + 1) _ (k + 1 + m - n) k (by omega) ea eb rfl et k 0 _ (by omega) ?_ (fun d hd => ?_) fun h => ⟨k + 1, by omega, ?_⟩
    · rw [Wv.read_set, ite_eq_right (by omega)]; exact zr
    · rw [Wv.read_set]
      split
      · rename_i e
        refine .inr ⟨0, 0, by omega, by omega, by omega, hat, by simp, ?_⟩
        simp only [List.drop_zero]
        cases l with
        | nil => exact absurd (hl.nil_iff.mpr rfl) h.1
        | cons x s => cases r with
          | nil => exact absurd (hr.nil_iff.mpr rfl) h.2
          | cons y t => exact ⟨x, s, y, t, rfl, rfl, hne x y s t rfl rfl⟩
      · exact .inl (z0 d hd)
    · rw [Wv.read_set, ite_eq_left eb']
      exact ⟨0, 0, by omega, hat, by simpa using h⟩

end Tabulean.Text
