import Tabulean.Text.Myers
import Tabulean.Buf

/-! # Os laços da distância de Levenshtein

Os textos entram por funções: `x i` é o caractere `i` do texto menor e `y j` o `j` do maior, os dois contados do fim (`levGrid`).
`peqGo` monta a tabela de 256 palavras que diz em que linhas está cada caractere; os de código 256 ou mais são procurados na hora
(`scanGo`). `oneGo` calcula a distância com uma palavra por coluna, para um texto de até 64 caracteres, e para assim que ela passa
do limite. `stripGo` calcula um bloco de 64 linhas e guarda, para o bloco de baixo, se a distância sobe ou desce em cada coluna. -/

namespace Tabulean.Text

/-- Os pares iguais, para `m` linhas. -/
def pairs (m : Nat) (x y : Nat → UInt32) (i j : Nat) : Bool := decide (i < m) && x i == y j

theorem bit_ext {a b : UInt64} (h : ∀ i, i < 64 → bit a i = bit b i) : a = b :=
  UInt64.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq h)

/-- O bit `s` como número. -/
theorem shr_and_one (w s : UInt64) (hs : s.toNat < 64) : (w >>> s) &&& 1 = if bit w s.toNat then 1 else 0 := by
  apply bit_ext
  intro i hi
  rw [bit_and, bit_one]
  have : bit (w >>> s) i = bit w (s.toNat + i) := by
    simp only [bit, UInt64.toBitVec_shiftRight, BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight]
    congr 2
    rw [BitVec.toNat_umod]
    exact Nat.mod_eq_of_lt hs
  rw [this]
  by_cases h : i = 0
  · subst h; cases bit w s.toNat <;> simp [bit_one, bit_zero]
  · cases bit w s.toNat <;> simp [h, bit_one, bit_zero]

/-! ## Onde está cada caractere -/

/-- `tab` tem as posições dos caracteres `x 0 … x (i - 1)`. -/
def TabOk (x : Nat → UInt32) (i : Nat) (tab : ByteArray) : Prop :=
  ∀ c, c < 256 → ∀ k, k < 64 → bit (W64.read tab c) k = (decide (k < i) && x k == UInt32.ofNat c)

/-- A tabela vazia. É uma constante: quem escreve nela escreve numa cópia. -/
def tab0 : ByteArray := ByteArray.replicate 2056 0

theorem size_tab0 : tab0.size = 2056 := Buf.size_replicate _ _

/-- O rascunho: a tabela, zerada, e uma palavra a mais, a 256, para o resultado. -/
def Clean (t : ByteArray) : Prop := t.size = 2056 ∧ ∀ c, c < 256 → W64.read t c = 0

theorem tab0_clean : Clean tab0 := by
  refine ⟨size_tab0, fun c hc => ?_⟩
  have : W64.read tab0 c = 0 := by
    unfold W64.read
    split
    · rename_i h
      have z : ∀ (i : Nat) (hi : i < tab0.size), tab0[i] = 0 := by
        intro i hi
        show (ByteArray.replicate 2056 0).data[i] = 0
        simp [ByteArray.replicate]
      simp only [ByteArray.ugetUInt64LE, z]
      rfl
    · rfl
  exact this

theorem Clean.tabOk {t : ByteArray} (h : Clean t) (x : Nat → UInt32) : TabOk x 0 t := by
  intro c hc k hk
  rw [h.2 c hc, bit_zero]; simp

theorem tab0_ok (x : Nat → UInt32) : TabOk x 0 tab0 := tab0_clean.tabOk x

theorem small (n : Nat) (h : n < 2 ^ 32) : n < USize.size := Nat.lt_of_lt_of_le h USize.le_size

theorem tabIx {tab : ByteArray} (ht : tab.size = 2056) {c : UInt32} (hc : c < 256) :
    c.toUSize.toNat * 8 + 8 ≤ tab.size ∧ tab.size < USize.size := by
  have := UInt32.lt_iff_toNat_lt.mp hc
  have : c.toNat < 256 := this
  rw [UInt32.toNat_toUSize, ht]
  exact ⟨by omega, small _ (by decide)⟩

/-- Acrescenta à tabela os caracteres a partir de `i`; `b` tem só o bit `i`. -/
@[specialize] def peqGo (cU : USize) (x : (i : USize) → i < cU → UInt32) (i : USize) (b : UInt64) (tab : ByteArray) (ht : tab.size = 2056) :
    {t : ByteArray // t.size = 2056} :=
  if h : i < cU then
    let c := x i h
    if hc : c < 256 then
      have hx := tabIx ht hc
      peqGo cU x (i + 1) (b <<< 1) (W64.uwrite tab c.toUSize (W64.uread tab c.toUSize hx ||| b) hx) (by rw [W64.uwrite_eq, W64.size_write]; exact ht)
    else peqGo cU x (i + 1) (b <<< 1) tab ht
  else ⟨tab, ht⟩
termination_by cU.toNat - i.toNat
decreasing_by all_goals (rw [usize_toNat_succ i cU h]; have := USize.lt_iff_toNat_lt.mp h; omega)

/-- `b` tem só o bit `i`. -/
def OneBit (b : UInt64) (i : Nat) : Prop := ∀ k, k < 64 → bit b k = decide (k = i)

theorem oneBit_zero : OneBit 1 0 := fun k _ => bit_one k
theorem OneBit.shl {b : UInt64} {i : Nat} (h : OneBit b i) : OneBit (b <<< 1) (i + 1) := by
  intro k hk
  rw [bit_shl1 _ _ hk, h _ (by omega)]
  cases k <;> simp

theorem peqGo_ok (cU : USize) (x : (i : USize) → i < cU → UInt32) (x' : Nat → UInt32) (hx : ∀ i h, x i h = x' i.toNat)
    (i : USize) (b : UInt64) (tab : ByteArray) (ht : tab.size = 2056) (hi : i.toNat ≤ cU.toNat) (hb : OneBit b i.toNat) (h : TabOk x' i.toNat tab) :
    TabOk x' cU.toNat (peqGo cU x i b tab ht).1 := by
  induction i, b, tab, ht using peqGo.induct (x := x) with
  | case1 i b tab ht hl c hc hx' ih =>
    have hs := usize_toNat_succ i cU hl
    have hi' := USize.lt_iff_toNat_lt.mp hl
    rw [peqGo, dite_eq_left hl]
    simp only
    rw [dite_eq_left hc]
    refine ih (by omega) (hs ▸ hb.shl) ?_
    rw [hs, W64.uwrite_eq, W64.uread_eq]
    intro c' hc' k hk
    have ec : x' i.toNat = c := (hx i hl).symm
    have hcn : c.toUSize.toNat = c.toNat := UInt32.toNat_toUSize _
    by_cases e : c.toUSize.toNat = c'
    · subst e
      rw [W64.read_write_self _ _ _ (by rw [Nat.succ_mul]; exact hx'.1) hx'.2, bit_or, h _ hc' k hk, hb k hk]
      have e2 : UInt32.ofNat c.toUSize.toNat = c := by rw [hcn]; exact UInt32.ofNat_toNat
      rw [e2]
      by_cases h1 : k = i.toNat
      · subst h1; simp [ec]
      · have : (decide (k < i.toNat + 1)) = decide (k < i.toNat) := by rw [decide_eq_decide]; omega
        simp [h1, this]
    · rw [W64.read_write_ne _ _ _ _ e, h _ hc' k hk]
      by_cases h1 : k = i.toNat
      · subst h1
        have : ¬ c = UInt32.ofNat c' := fun q => e (by rw [hcn, q, UInt32.toNat_ofNat_of_lt' (by show _ < 2 ^ 32; omega)])
        simp [ec, this]
      · have : (decide (k < i.toNat + 1)) = decide (k < i.toNat) := by rw [decide_eq_decide]; omega
        rw [this]
  | case2 i b tab ht hl c hc ih =>
    have hs := usize_toNat_succ i cU hl
    have hi' := USize.lt_iff_toNat_lt.mp hl
    rw [peqGo, dite_eq_left hl]
    simp only
    rw [dite_eq_right hc]
    refine ih (by omega) (hs ▸ hb.shl) ?_
    rw [hs]
    intro c' hc' k hk
    rw [h _ hc' k hk]
    by_cases h1 : k = i.toNat
    · subst h1
      have : ¬ x' i.toNat = UInt32.ofNat c' := fun q => hc (by
        rw [show c = UInt32.ofNat c' from (hx i hl).trans q, UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by show _ < 2 ^ 32; omega)]; exact hc')
      simp [this]
    · have : (decide (k < i.toNat + 1)) = decide (k < i.toNat) := by rw [decide_eq_decide]; omega
      rw [this]
  | case3 i b tab ht hl =>
    have : ¬ i.toNat < cU.toNat := fun q => hl (USize.lt_iff_toNat_lt.mpr q)
    rw [peqGo, dite_eq_right hl]
    rw [show cU.toNat = i.toNat by omega]; exact h

/-- Zera as entradas dos caracteres a partir de `i`. -/
@[specialize] def clearGo (cU : USize) (x : (i : USize) → i < cU → UInt32) (i : USize) (tab : ByteArray) (ht : tab.size = 2056) :
    {t : ByteArray // t.size = 2056} :=
  if h : i < cU then
    let c := x i h
    if hc : c < 256 then
      have hx := tabIx ht hc
      clearGo cU x (i + 1) (W64.uwrite tab c.toUSize 0 hx) (by rw [W64.uwrite_eq, W64.size_write]; exact ht)
    else clearGo cU x (i + 1) tab ht
  else ⟨tab, ht⟩
termination_by cU.toNat - i.toNat
decreasing_by all_goals (rw [usize_toNat_succ i cU h]; have := USize.lt_iff_toNat_lt.mp h; omega)

theorem clearGo_ok (cU : USize) (x : (i : USize) → i < cU → UInt32) (x' : Nat → UInt32) (hx : ∀ i h, x i h = x' i.toNat)
    (i : USize) (tab : ByteArray) (ht : tab.size = 2056)
    (h : ∀ c, c < 256 → W64.read tab c = 0 ∨ ∃ k, i.toNat ≤ k ∧ k < cU.toNat ∧ x' k = UInt32.ofNat c) :
    Clean (clearGo cU x i tab ht).1 := by
  induction i, tab, ht using clearGo.induct (x := x) with
  | case1 i tab ht hl c hc hx' ih =>
    have hs := usize_toNat_succ i cU hl
    rw [clearGo, dite_eq_left hl]
    simp only
    rw [dite_eq_left hc]
    refine ih fun c' hc' => ?_
    rw [hs, W64.uwrite_eq]
    by_cases e : c.toUSize.toNat = c'
    · subst e
      exact .inl (W64.read_write_self _ _ _ (by rw [Nat.succ_mul]; exact hx'.1) hx'.2)
    · rw [W64.read_write_ne _ _ _ _ e]
      rcases h c' hc' with h | ⟨k, h1, h2, h3⟩
      · exact .inl h
      · refine .inr ⟨k, ?_, h2, h3⟩
        by_cases q : k = i.toNat
        · subst q
          exact absurd (by rw [show c = UInt32.ofNat c' from (hx i hl).trans h3, UInt32.toNat_toUSize, UInt32.toNat_ofNat_of_lt' (by show _ < 2 ^ 32; omega)]) e
        · omega
  | case2 i tab ht hl c hc ih =>
    have hs := usize_toNat_succ i cU hl
    rw [clearGo, dite_eq_left hl]
    simp only
    rw [dite_eq_right hc]
    refine ih fun c' hc' => ?_
    rcases h c' hc' with h | ⟨k, h1, h2, h3⟩
    · exact .inl h
    · refine .inr ⟨k, ?_, h2, h3⟩
      by_cases q : k = i.toNat
      · subst q
        exact absurd (by rw [show c = UInt32.ofNat c' from (hx i hl).trans h3, UInt32.lt_iff_toNat_lt, UInt32.toNat_ofNat_of_lt' (by show _ < 2 ^ 32; omega)]; exact hc') hc
      · omega
  | case3 i tab ht hl =>
    rw [clearGo, dite_eq_right hl]
    refine ⟨ht, fun c hc => ?_⟩
    rcases h c hc with h | ⟨k, h1, h2, _⟩
    · exact h
    · exact absurd (USize.lt_iff_toNat_lt.mpr (Nat.lt_of_le_of_lt h1 h2)) hl

/-- Depois de usada com os caracteres `x`, a tabela volta a ser um rascunho limpo. -/
theorem TabOk.clear {cU : USize} {x : (i : USize) → i < cU → UInt32} {x' : Nat → UInt32} (hx : ∀ i h, x i h = x' i.toNat) {tab : ByteArray}
    {ht : tab.size = 2056} (h : TabOk x' cU.toNat tab) : Clean (clearGo cU x 0 tab ht).1 := by
  refine clearGo_ok cU x x' hx 0 tab ht fun c hc => ?_
  by_cases q : ∃ k, k < cU.toNat ∧ x' k = UInt32.ofNat c
  · obtain ⟨k, h1, h2⟩ := q
    exact .inr ⟨k, by simp, h1, h2⟩
  · refine .inl (bit_ext fun k hk => ?_)
    rw [h c hc k hk, bit_zero]
    by_cases h1 : k < cU.toNat
    · have : ¬ x' k = UInt32.ofNat c := fun e => q ⟨k, h1, e⟩
      simp [this]
    · simp [h1]

/-- Um rascunho limpo. -/
abbrev Tab := {t : ByteArray // Clean t}

theorem Clean.ix {t : ByteArray} (h : Clean t) : (256 : USize).toNat * 8 + 8 ≤ t.size ∧ t.size < USize.size := by
  rw [h.1, show (256 : USize).toNat = 256 from toNat_ofNat_lt (small _ (by decide))]
  exact ⟨by decide, small _ (by decide)⟩

/-- Guarda o resultado. -/
@[inline] def Tab.put (t : Tab) (d : UInt64) : Tab :=
  ⟨W64.uwrite t.1 256 d t.2.ix, by
    rw [W64.uwrite_eq, show (256 : USize).toNat = 256 from toNat_ofNat_lt (small _ (by decide))]
    exact ⟨by rw [W64.size_write]; exact t.2.1, fun c hc => by rw [W64.read_write_ne _ _ _ _ (by omega)]; exact t.2.2 c hc⟩⟩

/-- O resultado guardado. -/
@[inline] def Tab.res (t : Tab) : UInt64 := W64.uread t.1 256 t.2.ix

@[simp] theorem Tab.res_put (t : Tab) (d : UInt64) : (t.put d).res = d := by
  unfold res put
  simp only [W64.uread_eq, W64.uwrite_eq]
  exact W64.read_write_self _ _ _ (by have := t.2.ix; omega) t.2.ix.2

/-- As posições do caractere `c`, uma a uma. -/
@[specialize] def scanGo (cU : USize) (x : (i : USize) → i < cU → UInt32) (c : UInt32) (i : USize) (b acc : UInt64) : UInt64 :=
  if h : i < cU then scanGo cU x c (i + 1) (b <<< 1) (if x i h == c then acc ||| b else acc) else acc
termination_by cU.toNat - i.toNat
decreasing_by rw [usize_toNat_succ i cU h]; have := USize.lt_iff_toNat_lt.mp h; omega

theorem scanGo_ok (cU : USize) (x : (i : USize) → i < cU → UInt32) (x' : Nat → UInt32) (hx : ∀ i h, x i h = x' i.toNat) (c : UInt32)
    (i : USize) (b acc : UInt64) (hi : i.toNat ≤ cU.toNat) (hb : OneBit b i.toNat) (h : ∀ k, k < 64 → bit acc k = (decide (k < i.toNat) && x' k == c)) :
    ∀ k, k < 64 → bit (scanGo cU x c i b acc) k = (decide (k < cU.toNat) && x' k == c) := by
  induction i, b, acc using scanGo.induct (x := x) (c := c) with
  | case1 i b acc hl ih =>
    have hs := usize_toNat_succ i cU hl
    have hi' := USize.lt_iff_toNat_lt.mp hl
    rw [scanGo, dite_eq_left hl]
    simp only [dite_eq_ite] at ih
    refine ih (by omega) (hs ▸ hb.shl) fun k hk => ?_
    rw [hs, hx]
    have e : bit (if (x' i.toNat == c) = true then acc ||| b else acc) k = (bit acc k || (x' i.toNat == c && bit b k)) := by
      split <;> rename_i q <;> simp [bit_or, q]
    rw [e, h k hk, hb k hk]
    by_cases h1 : k = i.toNat
    · subst h1; simp
    · have : (decide (k < i.toNat + 1)) = decide (k < i.toNat) := by rw [decide_eq_decide]; omega
      simp [h1, this]
  | case2 i b acc hl =>
    have : ¬ i.toNat < cU.toNat := fun q => hl (USize.lt_iff_toNat_lt.mpr q)
    rw [scanGo, dite_eq_right hl]
    rw [show cU.toNat = i.toNat by omega]; exact h

/-- As posições do caractere `c`: na tabela, ou uma a uma. -/
@[inline] def eqOf (cU : USize) (x : (i : USize) → i < cU → UInt32) (tab : ByteArray) (ht : tab.size = 2056) (c : UInt32) : UInt64 :=
  if h : c < 256 then W64.uread tab c.toUSize (tabIx ht h) else scanGo cU x c 0 1 0

theorem eqOf_ok {cU : USize} {x : (i : USize) → i < cU → UInt32} {x' : Nat → UInt32} (hx : ∀ i h, x i h = x' i.toNat) {tab : ByteArray}
    {ht : tab.size = 2056} (h : TabOk x' cU.toNat tab) (c : UInt32) (k : Nat) (hk : k < 64) :
    bit (eqOf cU x tab ht c) k = (decide (k < cU.toNat) && x' k == c) := by
  unfold eqOf
  split
  · rename_i hc
    have := UInt32.lt_iff_toNat_lt.mp hc
    rw [W64.uread_eq, UInt32.toNat_toUSize, h _ this k hk, UInt32.ofNat_toNat]
  · exact scanGo_ok cU x x' hx c 0 1 0 (by simp) (by simpa using oneBit_zero) (fun k _ => by rw [bit_zero]; simp) k hk

/-! ## Uma palavra por coluna -/

/-- O que `oneGo` e `stripGo` somam à distância da última linha. -/
theorem score_ok {M : Nat → Nat → Bool} {i j : Nat} {ph mh s sc : UInt64} (hs : s.toNat < 64) (h : Hor M i j (bit ph s.toNat) (bit mh s.toNat))
    (hc : sc = UInt64.ofNat (levGrid M i j)) : sc + ((ph >>> s) &&& 1) - ((mh >>> s) &&& 1) = UInt64.ofNat (levGrid M i (j + 1)) := by
  rw [shr_and_one _ _ hs, shr_and_one _ _ hs, h.1, h.2, hc]
  have b := (levGrid_bounds M i j).2
  by_cases h1 : levGrid M i (j + 1) = levGrid M i j + 1
  · simp only [h1, decide_true, ite_true]
    rw [ite_eq_right (by simp; omega), UInt64.ofNat_add]; simp
  · by_cases h2 : levGrid M i (j + 1) + 1 = levGrid M i j
    · rw [← h2]
      simp only [decide_true, ite_true]
      rw [ite_eq_right (by simp; omega), UInt64.ofNat_add]; simp
    · simp only [h1, h2, decide_false]
      rw [show levGrid M i (j + 1) = levGrid M i j by omega]; simp

/-- As colunas a partir de `j`. `sc` é a distância da última linha, a `s`, e `lim` o limite mais as colunas que faltam: se `sc` passa
disso, a distância final passa do limite. -/
@[specialize] def oneGo (nU : USize) (y : (j : USize) → j < nU → UInt32) (eq : UInt32 → UInt64) (s : UInt64) (j : USize)
    (pv mv sc lim : UInt64) : UInt64 :=
  if lim < sc then sc
  else if h : j < nU then
    let e := eq (y j h)
    let x := stepX e pv
    let ph := stepPh pv mv x
    let mh := stepMh pv x
    let xv := e ||| mv
    let ph1 := ph <<< 1 ||| 1
    oneGo nU y eq s (j + 1) (stepPv xv ph1 (mh <<< 1)) (stepMv xv ph1) (sc + ((ph >>> s) &&& 1) - ((mh >>> s) &&& 1)) (lim - 1)
  else sc
termination_by nU.toNat - j.toNat
decreasing_by rw [usize_toNat_succ j nU h]; have := USize.lt_iff_toNat_lt.mp h; omega

theorem oneGo_ok (nU : USize) (y : (j : USize) → j < nU → UInt32) (eq : UInt32 → UInt64) (s : UInt64) (x' y' : Nat → UInt32) (k : Nat)
    (hy : ∀ j h, y j h = y' j.toNat) (hs : s.toNat < 64) (he : ∀ c k, k < 64 → bit (eq c) k = (decide (k < s.toNat + 1) && x' k == c))
    (hk : k + nU.toNat < 2 ^ 63) (hn : nU.toNat < 2 ^ 62)
    (j : USize) (pv mv sc lim : UInt64) (hj : j.toNat ≤ nU.toNat) (hc : Col (pairs (s.toNat + 1) x' y') 0 j.toNat pv mv)
    (hsc : sc = UInt64.ofNat (levGrid (pairs (s.toNat + 1) x' y') (s.toNat + 1) j.toNat)) (hl : lim.toNat = k + (nU.toNat - j.toNat)) :
    (levGrid (pairs (s.toNat + 1) x' y') (s.toNat + 1) nU.toNat ≤ k →
      (oneGo nU y eq s j pv mv sc lim).toNat = levGrid (pairs (s.toNat + 1) x' y') (s.toNat + 1) nU.toNat) ∧
    (k < levGrid (pairs (s.toNat + 1) x' y') (s.toNat + 1) nU.toNat → k < (oneGo nU y eq s j pv mv sc lim).toNat) := by
  generalize hM : pairs (s.toNat + 1) x' y' = M at *
  have hsn : ∀ {sc : UInt64} {j : Nat}, j ≤ nU.toNat → sc = UInt64.ofNat (levGrid M (s.toNat + 1) j) → sc.toNat = levGrid M (s.toNat + 1) j := by
    intro sc j hj e
    have := levGrid_le M (s.toNat + 1) j
    rw [e, UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega)]
  induction j, pv, mv, sc, lim using oneGo.induct (y := y) (eq := eq) (s := s) with
  | case1 j pv mv sc lim h =>
    have h := UInt64.lt_iff_toNat_lt.mp h
    have e := hsn hj hsc
    have b := levGrid_le_add M (s.toNat + 1) j.toNat (nU.toNat - j.toNat)
    rw [show j.toNat + (nU.toNat - j.toNat) = nU.toNat by omega] at b
    rw [oneGo, ite_eq_left (UInt64.lt_iff_toNat_lt.mpr h)]
    exact ⟨fun _ => by omega, fun _ => by omega⟩
  | case2 j pv mv sc lim h hlt e x ph mh xv ph1 ih =>
    have hj' := USize.lt_iff_toNat_lt.mp hlt
    have hs' := usize_toNat_succ j nU hlt
    rw [oneGo, ite_eq_right h, dite_eq_left hlt]
    have heq : EqAt M 0 j.toNat e := by
      intro i hi
      rw [← hM]
      simp only [e, he _ _ hi, hy, pairs, Nat.zero_add]
    obtain ⟨o1, o2⟩ := step_ok (hp := 1) (hm := 0) hc heq (by rw [bit_one, bit_zero]; exact hor_zero M _)
      (fun i hi => by rw [bit_one]; simp; omega) (fun i _ => bit_zero i)
    simp only [UInt64.or_zero] at o1 o2
    have o1 := o1 s.toNat hs
    rw [Nat.zero_add] at o1
    refine ih (by omega) ?_ (hs' ▸ o2) (hs' ▸ score_ok hs o1 hsc)
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [hl]; show 1 ≤ k + (nU.toNat - j.toNat); omega)), hl, hs']
    show _ - 1 = _; omega
  | case3 j pv mv sc lim h hlt =>
    have : ¬ j.toNat < nU.toNat := fun q => hlt (USize.lt_iff_toNat_lt.mpr q)
    have e : j.toNat = nU.toNat := by omega
    rw [oneGo, ite_eq_right h, dite_eq_right hlt]
    have := hsn hj hsc
    rw [e] at this
    exact ⟨fun _ => this, fun q => by omega⟩

/-! ## Blocos de 64 linhas -/

/-- Como a linha `i` muda ao passar da coluna `j` para a seguinte: 1 se a distância sobe, 2 se desce, 0 se fica. -/
def horB (M : Nat → Nat → Bool) (i j : Nat) : UInt8 :=
  if levGrid M i (j + 1) = levGrid M i j + 1 then 1 else if levGrid M i (j + 1) + 1 = levGrid M i j then 2 else 0

theorem hor_of_horB (M : Nat → Nat → Bool) (i j : Nat) : Hor M i j (bit (horB M i j &&& 1).toUInt64 0) (bit (horB M i j >>> 1).toUInt64 0) := by
  unfold Hor horB
  by_cases h1 : levGrid M i (j + 1) = levGrid M i j + 1
  · have h2 : ¬ levGrid M i (j + 1) + 1 = levGrid M i j := by omega
    simp only [h1, ite_true, decide_true]
    exact ⟨by decide, by rw [decide_eq_false (by omega)]; decide⟩
  · by_cases h2 : levGrid M i (j + 1) + 1 = levGrid M i j
    · simp only [h1, h2, ite_true, ite_false, decide_true, decide_false]; decide
    · simp only [h1, h2, ite_false, decide_false]; decide

theorem horB_high (M : Nat → Nat → Bool) (i j k : Nat) (hk : 0 < k) :
    bit (horB M i j &&& 1).toUInt64 k = false ∧ bit (horB M i j >>> 1).toUInt64 k = false := by
  have e : ∀ h : UInt8, h = 0 ∨ h = 1 ∨ h = 2 → bit (h &&& 1).toUInt64 k = false ∧ bit (h >>> 1).toUInt64 k = false := by
    have o : bit 1 k = false := by rw [bit_one]; simp; omega
    rintro h (rfl | rfl | rfl)
    · exact ⟨bit_zero k, bit_zero k⟩
    · exact ⟨o, bit_zero k⟩
    · exact ⟨bit_zero k, o⟩
  refine e _ ?_
  unfold horB; split <;> (try split) <;> simp

theorem horB_of_hor {M : Nat → Nat → Bool} {i j : Nat} {ph mh s : UInt64} (hs : s.toNat < 64) (h : Hor M i j (bit ph s.toNat) (bit mh s.toNat)) :
    (((ph >>> s) &&& (1 : UInt64)) ||| (((mh >>> s) &&& (1 : UInt64)) <<< (1 : UInt64))).toUInt8 = horB M i j := by
  rw [shr_and_one _ _ hs, shr_and_one _ _ hs, h.1, h.2]
  unfold horB
  by_cases h1 : levGrid M i (j + 1) = levGrid M i j + 1
  · have h2 : ¬ levGrid M i (j + 1) + 1 = levGrid M i j := by omega
    simp only [h1, decide_true, ite_true]
    rw [decide_eq_false (by omega)]; rfl
  · by_cases h2 : levGrid M i (j + 1) + 1 = levGrid M i j
    · simp only [h1, h2, decide_true, decide_false, ite_true, ite_false]; rfl
    · simp only [h1, h2, decide_false, ite_false]; rfl

theorem size_uset8 (a : ByteArray) (i : USize) (v : UInt8) (h : i.toNat < a.size) : (a.uset i v h).size = a.size := by
  obtain ⟨a⟩ := a
  exact Array.size_uset ..

theorem getElem_uset8 (a : ByteArray) (i : USize) (v : UInt8) (h : i.toNat < a.size) (t : Nat) (ht : t < (a.uset i v h).size) :
    (a.uset i v h)[t] = if i.toNat = t then v else a[t]'(by rw [size_uset8] at ht; exact ht) := by
  obtain ⟨a⟩ := a
  exact Array.getElem_set ..

/-- O bloco cuja última linha é a `s`, da coluna `j` em diante. `H` entra com as mudanças da linha de cima e sai com as da última. -/
@[specialize] def stripGo (nU : USize) (y : (j : USize) → j < nU → UInt32) (eq : UInt32 → UInt64) (s : UInt64) (j : USize)
    (pv mv sc : UInt64) (H : ByteArray) (hH : H.size = nU.toNat) : {r : ByteArray × UInt64 // r.1.size = nU.toNat} :=
  if h : j < nU then
    have hj : j.toNat < H.size := hH ▸ USize.lt_iff_toNat_lt.mp h
    let b := H.uget j hj
    let hp := (b &&& 1).toUInt64
    let hm := (b >>> 1).toUInt64
    let e := eq (y j h)
    let x := stepX (e ||| hm) pv
    let ph := stepPh pv mv x
    let mh := stepMh pv x
    let xv := e ||| mv
    let ph1 := ph <<< 1 ||| hp
    let op := (ph >>> s) &&& 1
    let om := (mh >>> s) &&& 1
    stripGo nU y eq s (j + 1) (stepPv xv ph1 (mh <<< 1 ||| hm)) (stepMv xv ph1) (sc + op - om) (H.uset j (op ||| (om <<< 1)).toUInt8 hj)
      ((size_uset8 ..).trans hH)
  else ⟨(H, sc), hH⟩
termination_by nU.toNat - j.toNat
decreasing_by rw [usize_toNat_succ j nU h]; have := USize.lt_iff_toNat_lt.mp h; omega

/-- O que `stripGo` entrega: a distância e as mudanças da linha `i`, nas `n` colunas. -/
def StripOk (M : Nat → Nat → Bool) (i n : Nat) (o : {r : ByteArray × UInt64 // r.1.size = n}) : Prop :=
  o.1.2 = UInt64.ofNat (levGrid M i n) ∧ ∀ t (ht : t < o.1.1.size), o.1.1[t] = horB M i t

theorem stripGo_ok (nU : USize) (y : (j : USize) → j < nU → UInt32) (eq : UInt32 → UInt64) (s : UInt64) (M : Nat → Nat → Bool) (r : Nat)
    (hs : s.toNat < 64) (he : ∀ j h, EqAt M r j.toNat (eq (y j h)))
    (j : USize) (pv mv sc : UInt64) (H : ByteArray) (hH : H.size = nU.toNat) (hj : j.toNat ≤ nU.toNat) (hc : Col M r j.toNat pv mv)
    (hsc : sc = UInt64.ofNat (levGrid M (r + s.toNat + 1) j.toNat))
    (hb : ∀ t (ht : t < H.size), H[t] = if t < j.toNat then horB M (r + s.toNat + 1) t else horB M r t) :
    StripOk M (r + s.toNat + 1) nU.toNat (stripGo nU y eq s j pv mv sc H hH) := by
  induction j, pv, mv, sc, H, hH using stripGo.induct (y := y) (eq := eq) (s := s) with
  | case1 j pv mv sc H hH hlt hj' b hp hm e x ph mh xv ph1 op om ih =>
    have hjn := USize.lt_iff_toNat_lt.mp hlt
    have hs' := usize_toNat_succ j nU hlt
    have eb : b = horB M r j.toNat := by
      have := hb j.toNat hj'
      rw [ite_eq_right (Nat.lt_irrefl _)] at this; exact this
    have hi := fun i hi => horB_high M r j.toNat i hi
    obtain ⟨o1, o2⟩ := step_ok (hp := hp) (hm := hm) hc (he j hlt) (by simp only [hp, hm, eb]; exact hor_of_horB M r j.toNat)
      (fun i h => by simp only [hp, eb]; exact (hi i h).1) (fun i h => by simp only [hm, eb]; exact (hi i h).2)
    have o1 := o1 s.toNat hs
    unfold stripGo
    rw [dite_eq_left hlt]
    refine ih (by omega) (hs' ▸ o2) (hs' ▸ score_ok hs o1 hsc) fun t ht => ?_
    have ht' : t < H.size := by rw [size_uset8] at ht; exact ht
    rw [hs', getElem_uset8]
    split
    · rename_i q; subst q
      rw [ite_eq_left (Nat.lt_succ_self _)]
      exact horB_of_hor hs o1
    · rename_i q
      rw [hb t ht']
      by_cases h1 : t < j.toNat
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
      · rw [ite_eq_right h1, ite_eq_right (by omega)]
  | case2 j pv mv sc H hH hlt =>
    have hn : ¬ j.toNat < nU.toNat := fun q => hlt (USize.lt_iff_toNat_lt.mpr q)
    have e : j.toNat = nU.toNat := by omega
    unfold stripGo
    rw [dite_eq_right hlt]
    refine ⟨by rw [e] at hsc; exact hsc, fun t ht => ?_⟩
    have ht' : t < H.size := ht
    show H[t] = _
    rw [hb t ht', ite_eq_left (by omega)]

/-- Os blocos a partir da linha `r`. -/
@[specialize] def stripsGo (mU nU : USize) (x : (i : USize) → i < mU → UInt32) (y : (j : USize) → j < nU → UInt32) (r : USize) (sc : UInt64)
    (H : ByteArray) (hH : H.size = nU.toNat) : UInt64 :=
  if h : r < mU then
    let c : USize := if mU - r < 64 then mU - r else 64
    have hr := USize.lt_iff_toNat_lt.mp h
    have hc : 0 < c.toNat ∧ r.toNat + c.toNat ≤ mU.toNat := by
      have e := USize.toNat_sub_of_le mU r (USize.le_iff_toNat_le.mpr (by omega))
      have e64 : (64 : USize).toNat = 64 := toNat_ofNat_lt (small 64 (by decide))
      simp only [c]
      split
      · rw [e]; omega
      · rename_i q
        have q := mt USize.lt_iff_toNat_lt.mpr q
        rw [e, e64] at q; rw [e64]; omega
    have hm := mU.toNat_lt_size
    have hd : mU.toNat - (r + c).toNat < mU.toNat - r.toNat := by rw [usize_toNat_add_lt _ _ (by omega)]; omega
    let xs := fun (i : USize) (hi : i < c) => x (r + i) (USize.lt_iff_toNat_lt.mpr (by
      have := USize.lt_iff_toNat_lt.mp hi; rw [usize_toNat_add_lt _ _ (by omega)]; omega))
    let tab := peqGo c xs 0 1 tab0 size_tab0
    let o := stripGo nU y (eqOf c xs tab.1 tab.2) (c - 1).toUInt64 0 0xFFFFFFFFFFFFFFFF 0 (r + c).toUInt64 H hH
    stripsGo mU nU x y (r + c) o.1.2 o.1.1 o.2
  else sc
termination_by mU.toNat - r.toNat
decreasing_by exact hd

theorem stripsGo_ok (mU nU : USize) (x : (i : USize) → i < mU → UInt32) (y : (j : USize) → j < nU → UInt32) (x' y' : Nat → UInt32)
    (hx : ∀ i h, x i h = x' i.toNat) (hy : ∀ j h, y j h = y' j.toNat) (r : USize) (sc : UInt64) (H : ByteArray) (hH : H.size = nU.toNat)
    (hr : r.toNat ≤ mU.toNat) (hsc : sc = UInt64.ofNat (levGrid (pairs mU.toNat x' y') r.toNat nU.toNat))
    (hb : ∀ t (ht : t < H.size), H[t] = horB (pairs mU.toNat x' y') r.toNat t) :
    stripsGo mU nU x y r sc H hH = UInt64.ofNat (levGrid (pairs mU.toNat x' y') mU.toNat nU.toNat) := by
  induction r, sc, H, hH using stripsGo.induct (x := x) (y := y) with
  | case1 r sc H hH h c hr' hc hm hd xs tab o ih =>
    unfold stripsGo
    rw [dite_eq_left h]
    have e1 : (1 : USize).toNat = 1 := by simp
    have e0 : (0 : USize).toNat = 0 := by simp
    have e64 : (64 : USize).toNat = 64 := toNat_ofNat_lt (small 64 (by decide))
    have es := USize.toNat_sub_of_le mU r (USize.le_iff_toNat_le.mpr (by omega))
    have hc64 : c.toNat ≤ 64 ∧ (c.toNat = 64 ∨ r.toNat + c.toNat = mU.toNat) := by
      simp only [c]
      split
      · rename_i q; have q := USize.lt_iff_toNat_lt.mp q; rw [es, e64] at q; rw [es]; omega
      · rw [e64]; omega
    have ec : (c - 1).toUInt64.toNat = c.toNat - 1 := by
      rw [USize.toNat_toUInt64, USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega)), e1]
    have er : (r + c).toNat = r.toNat + c.toNat := usize_toNat_add_lt _ _ (by omega)
    have hxs : ∀ i hi, xs i hi = x' (r.toNat + i.toNat) := by
      intro i hi
      have := USize.lt_iff_toNat_lt.mp hi
      simp only [xs]; rw [hx, usize_toNat_add_lt _ _ (by omega)]
    have ht := peqGo_ok c xs (fun i => x' (r.toNat + i)) hxs 0 1 tab0 size_tab0 (by omega) (by rw [e0]; exact oneBit_zero) (by rw [e0]; exact tab0_ok _)
    have hl : r.toNat + (c - 1).toUInt64.toNat + 1 = r.toNat + c.toNat := by omega
    have key := stripGo_ok nU y (eqOf c xs tab.1 tab.2) (c - 1).toUInt64 (pairs mU.toNat x' y') r.toNat (by omega)
      (fun j hj i hi => by
        rw [eqOf_ok hxs ht _ _ hi, hy]
        unfold pairs
        congr 1
        rw [decide_eq_decide]; omega)
      0 0xFFFFFFFFFFFFFFFF 0 (r + c).toUInt64 H hH (by omega) (by rw [e0]; exact col_zero _ _)
      (by
        rw [e0, levGrid_col0, hl, ← er]
        apply UInt64.toNat_inj.mp
        have := (r + c).toNat_lt_size
        have : USize.size ≤ 2 ^ 64 := USize.size_le
        rw [USize.toNat_toUInt64, UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega)])
      (fun t ht => by rw [e0, ite_eq_right (by omega)]; exact hb t ht)
    rw [hl, ← er] at key
    exact ih (by omega) key.1 key.2
  | case2 r sc H hH h =>
    have : ¬ r.toNat < mU.toNat := fun q => h (USize.lt_iff_toNat_lt.mpr q)
    unfold stripsGo
    rw [dite_eq_right h, hsc, show r.toNat = mU.toNat by omega]

/-! ## A distância de dois textos -/

/-- `r` é a distância `d`, ou só diz que ela passa de `k`. -/
def UpTo (k d r : Nat) : Prop := (d ≤ k → r = d) ∧ (k < d → k < r)

/-- Uma função das posições em `USize` é uma função das posições em `Nat`. -/
theorem natFun {cU : USize} (x : (i : USize) → i < cU → UInt32) : ∃ x' : Nat → UInt32, ∀ i h, x i h = x' i.toNat :=
  ⟨fun k => if h : USize.ofNat k < cU then x (USize.ofNat k) h else 0, fun i h => by simp [h]⟩

/-- A distância entre `x 0 … x (mU - 1)` e `y 0 … y (nU - 1)`, com `0 < mU`, até o limite `k`. Fica guardada no rascunho. -/
@[specialize] def gridU (mU nU : USize) (x : (i : USize) → i < mU → UInt32) (y : (j : USize) → j < nU → UInt32) (k : UInt64) (t : Tab) : Tab :=
  if mU ≤ 64 then
    let tab := peqGo mU x 0 1 t.1 t.2.1
    let d := oneGo nU y (eqOf mU x tab.1 tab.2) (mU - 1).toUInt64 0 0xFFFFFFFFFFFFFFFF 0 mU.toUInt64 (k + nU.toUInt64)
    have hc : Clean (clearGo mU x 0 tab.1 tab.2).1 := by
      obtain ⟨x', hx⟩ := natFun x
      exact TabOk.clear hx (peqGo_ok mU x x' hx 0 1 t.1 t.2.1 (by simp) (by simpa using oneBit_zero) (by simpa using t.2.tabOk x'))
    Tab.put ⟨(clearGo mU x 0 tab.1 tab.2).1, hc⟩ d
  else t.put (stripsGo mU nU x y 0 nU.toUInt64 (ByteArray.replicate nU.toNat 1) (Buf.size_replicate _ _))

theorem gridU_ok (mU nU : USize) (x : (i : USize) → i < mU → UInt32) (y : (j : USize) → j < nU → UInt32) (k : UInt64) (x' y' : Nat → UInt32)
    (hx : ∀ i h, x i h = x' i.toNat) (hy : ∀ j h, y j h = y' j.toNat) (h0 : 0 < mU.toNat) (hm : mU.toNat < 2 ^ 62) (hn : nU.toNat < 2 ^ 62)
    (hk : k.toNat < 2 ^ 62) (t : Tab) : UpTo k.toNat (levGrid (pairs mU.toNat x' y') mU.toNat nU.toNat) (gridU mU nU x y k t).res.toNat := by
  have e1 : (1 : USize).toNat = 1 := by simp
  have e0 : (0 : USize).toNat = 0 := by simp
  have e64 : (64 : USize).toNat = 64 := toNat_ofNat_lt (small 64 (by decide))
  have u : ∀ z : USize, z.toUInt64 = UInt64.ofNat z.toNat := fun z => by
    apply UInt64.toNat_inj.mp
    have := z.toNat_lt_size
    have : USize.size ≤ 2 ^ 64 := USize.size_le
    rw [USize.toNat_toUInt64, UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega)]
  unfold gridU
  split
  · rename_i h
    have h := USize.le_iff_toNat_le.mp h
    rw [e64] at h
    have ec : (mU - 1).toUInt64.toNat = mU.toNat - 1 := by
      rw [USize.toNat_toUInt64, USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega)), e1]
    have ec1 : (mU - 1).toUInt64.toNat + 1 = mU.toNat := by omega
    have ht := peqGo_ok mU x x' hx 0 1 t.1 t.2.1 (by omega) (by rw [e0]; exact oneBit_zero) (by rw [e0]; exact t.2.tabOk _)
    have key := oneGo_ok nU y (eqOf mU x (peqGo mU x 0 1 t.1 t.2.1).1 (peqGo mU x 0 1 t.1 t.2.1).2) (mU - 1).toUInt64 x' y' k.toNat hy
      (by omega) (fun c i hi => by rw [ec1]; exact eqOf_ok hx ht c i hi) (by omega) hn 0 0xFFFFFFFFFFFFFFFF 0 mU.toUInt64 (k + nU.toUInt64)
      (by omega) (by rw [e0]; exact col_zero _ _) (by rw [e0, levGrid_col0, ec1]; exact u mU)
      (by rw [UInt64.toNat_add, USize.toNat_toUInt64, e0, Nat.mod_eq_of_lt (by omega)]; rfl)
    rw [ec1] at key
    simp only [Tab.res_put]
    exact key
  · have key := stripsGo_ok mU nU x y x' y' hx hy 0 nU.toUInt64 (ByteArray.replicate nU.toNat 1) (Buf.size_replicate _ _) (by omega)
      (by rw [e0, levGrid_zero]; exact u nU)
      (fun t ht => by
        rw [e0]
        have : horB (pairs mU.toNat x' y') 0 t = 1 := by unfold horB; simp only [levGrid_zero, ite_true]
        rw [this]
        show (ByteArray.replicate nU.toNat 1).data[t] = 1
        simp [ByteArray.replicate])
    have b := levGrid_le (pairs mU.toNat x' y') mU.toNat nU.toNat
    rw [Tab.res_put, key, UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; omega)]
    exact ⟨fun _ => rfl, id⟩

end Tabulean.Text
