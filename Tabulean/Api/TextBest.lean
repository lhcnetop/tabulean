import Tabulean.Api.GroupBest

/-! # `min` e `max` de texto na coluna toda

Os 8 primeiros bytes de um texto, lidos como um número, já dizem quase sempre qual de dois textos vem antes. O laço guarda
esse número para a melhor linha até agora e só volta a ela em caso de empate. Ele cobre linhas cujos 8 bytes cabem no buffer e
que começam e terminam entre caracteres; se achar outra, desiste do bloco, e o laço de `Api/GroupBest.lean` o refaz.

**Prova:** `Column.bestRowT_eq`, sem hipóteses sobre os dados. -/

namespace Tabulean
namespace TextBest

/-- Os 8 bytes ao contrário: o primeiro vira o mais alto. -/
@[inline] def be8 (w : UInt64) : UInt64 :=
  (w >>> 56).toUInt8.toUInt64 ||| (w >>> 48).toUInt8.toUInt64 <<< 8 ||| (w >>> 40).toUInt8.toUInt64 <<< 16 ||| (w >>> 32).toUInt8.toUInt64 <<< 24 |||
    (w >>> 24).toUInt8.toUInt64 <<< 32 ||| (w >>> 16).toUInt8.toUInt64 <<< 40 ||| (w >>> 8).toUInt8.toUInt64 <<< 48 ||| (w >>> 0).toUInt8.toUInt64 <<< 56

/-- Dígito `j` na base 256, a partir do mais alto. -/
def dig (u : UInt64) (j : Nat) : Nat := u.toNat / 2 ^ (8 * (7 - j)) % 256

theorem byte_nat (u : UInt64) (k : Nat) (hk : k < 8) : ((u >>> (8 * UInt64.ofNat k)).toUInt8).toNat = u.toNat / 2 ^ (8 * k) % 256 := by
  have hs : (8 * UInt64.ofNat k).toNat % 64 = 8 * k := by
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, hs, Nat.shiftRight_eq_div_pow]

theorem dig_be8 (w : UInt64) (j : Nat) (hj : j < 8) : dig (be8 w) j = ((w >>> (8 * UInt64.ofNat j)).toUInt8).toNat := by
  have h := Utf8.byte_of_join (fun k => (w >>> (8 * UInt64.ofNat (7 - k.val))).toUInt8) ⟨7 - j, by omega⟩
  unfold dig
  rw [← byte_nat _ _ (by omega)]
  have e : 7 - (7 - j) = j := by omega
  simp only [e] at h
  rw [← h]
  rfl

theorem dig_lt {u v : UInt64} (h : u < v) : ∃ j, j < 8 ∧ (∀ i, i < j → dig u i = dig v i) ∧ dig u j < dig v j := by
  have h := UInt64.lt_iff_toNat_lt.mp h
  have hu := u.toNat_lt
  have hv := v.toNat_lt
  have step : ∀ j, j ≤ 8 → (∃ i, i < j ∧ (∀ k, k < i → dig u k = dig v k) ∧ dig u i ≠ dig v i) ∨ (∀ k, k < j → dig u k = dig v k) := by
    intro j
    induction j with
    | zero => intro _; exact .inr fun k hk => by omega
    | succ j ih =>
      intro hj
      rcases ih (by omega) with ⟨i, h1, h2, h3⟩ | h1
      · exact .inl ⟨i, by omega, h2, h3⟩
      · by_cases e : dig u j = dig v j
        · exact .inr fun k hk => by rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl; exact h1 k h; exact e
        · exact .inl ⟨j, by omega, h1, e⟩
  have top : ∀ j, j ≤ 8 → (∀ k, k < j → dig u k = dig v k) → u.toNat / 2 ^ (8 * (8 - j)) = v.toNat / 2 ^ (8 * (8 - j)) := by
    intro j
    induction j with
    | zero => intro _ _; rw [Nat.div_eq_of_lt (by simpa using hu), Nat.div_eq_of_lt (by simpa using hv)]
    | succ j ih =>
      intro hj hk
      have i1 := ih (by omega) fun k h => hk k (by omega)
      have i2 := hk j (by omega)
      unfold dig at i2
      have e1 : 8 * (8 - j) = 8 * (7 - j) + 8 := by omega
      have e2 : 8 - (j + 1) = 7 - j := by omega
      rw [e1, Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at i1
      rw [e2]
      generalize u.toNat / 2 ^ (8 * (7 - j)) = x at *
      generalize v.toNat / 2 ^ (8 * (7 - j)) = y at *
      have : (2 : Nat) ^ 8 = 256 := rfl
      omega
  rcases step 8 (Nat.le_refl _) with ⟨j, h1, h2, h3⟩ | h1
  · refine ⟨j, h1, h2, ?_⟩
    have i1 := top j (by omega) h2
    have le : u.toNat / 2 ^ (8 * (7 - j)) ≤ v.toNat / 2 ^ (8 * (7 - j)) := Nat.div_le_div_right (Nat.le_of_lt h)
    have e1 : 8 * (8 - j) = 8 * (7 - j) + 8 := by omega
    rw [e1, Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at i1
    unfold dig at h3 ⊢
    generalize u.toNat / 2 ^ (8 * (7 - j)) = x at *
    generalize v.toNat / 2 ^ (8 * (7 - j)) = y at *
    have : (2 : Nat) ^ 8 = 256 := rfl
    omega
  · have := top 8 (Nat.le_refl _) h1
    simp at this; omega

/-- Os 8 primeiros bytes do texto `[p, p + len)` como número, com zeros depois do fim. -/
@[inline] def key (d : ByteArray) (p len : USize) (h : p.toNat + 8 ≤ d.size) : UInt64 :=
  let w := be8 (d.ugetUInt64LE p h)
  if 8 ≤ len then w else if len = 0 then 0 else
    let sh := 8 * (8 - len.toUInt64)
    w >>> sh <<< sh

theorem dig_key (d : ByteArray) (p len : USize) (h) (j : Nat) (hj : j < 8) :
    dig (key d p len h) j = if j < len.toNat then (d[p.toNat + j]'(by omega)).toNat else 0 := by
  have e8 : (8 : USize).toNat = 8 := USize.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (by decide) USize.le_size)
  have hw : dig (be8 (d.ugetUInt64LE p h)) j = (d[p.toNat + j]'(by omega)).toNat := by
    rw [dig_be8 _ _ hj]
    exact congrArg UInt8.toNat (Utf8.byte_of_join (fun k => d[p.toNat + k.val]'(by omega)) ⟨j, hj⟩)
  unfold key
  simp only
  split
  · rename_i hl
    have := USize.le_iff_toNat_le.mp hl
    rw [e8] at this
    rw [hw, ite_eq_left (show j < len.toNat by omega)]
  · rename_i hl
    have hl : len.toNat < 8 := Nat.lt_of_not_le fun h => hl (USize.le_iff_toNat_le.mpr (by rw [e8]; exact h))
    split
    · rename_i h0; subst h0; simp [dig]
    · rename_i h0
      have h0 : len.toNat ≠ 0 := fun h => h0 (USize.toNat_inj.mp (by simpa using h))
      generalize be8 (d.ugetUInt64LE p h) = w at hw
      rw [← hw]
      have es : (8 * (8 - len.toUInt64)).toNat % 64 = 8 * (8 - len.toNat) := by
        have : len.toUInt64 = UInt64.ofNat len.toNat := by simp
        rw [this]
        generalize len.toNat = l at hl h0
        match l, hl, h0 with
        | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _ => rfl
      have hwl := w.toNat_lt
      unfold dig
      rw [UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, es, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
      generalize len.toNat = l at hl h0
      generalize w.toNat = x at hwl
      match l, hl, h0 with
      | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _ =>
        match j, hj with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp; try omega

/-- Um trecho com chave menor vem antes. -/
theorem cmp_of_key_lt (d : ByteArray) (p pe q qe : Nat) (hp : pe ≤ d.size) (hq : qe ≤ d.size) (x y : UInt64) (h1 : p ≤ pe) (h2 : q ≤ qe)
    (hx : ∀ j (_ : j < 8), dig x j = if h : j < pe - p then (d[p + j]'(by omega)).toNat else 0)
    (hy : ∀ j (_ : j < 8), dig y j = if h : j < qe - q then (d[q + j]'(by omega)).toNat else 0) (h : x < y) :
    Utf8.cmpGo d d p pe q qe hp hq = .lt := by
  obtain ⟨j, hj, he, hl⟩ := dig_lt h
  rw [hx j hj, hy j hj] at hl
  have hjq : j < qe - q := by
    by_cases h : j < qe - q
    · exact h
    · rw [dite_eq_right h] at hl; omega
  rw [dite_eq_left hjq] at hl
  by_cases hjp : j < pe - p
  · rw [dite_eq_left hjp] at hl
    rw [Utf8.cmpGo_skip d d p pe q qe hp hq j (by omega) (by omega) (fun i hi => by
      have := he i hi
      rw [hx i (by omega), hy i (by omega), dite_eq_left (by omega), dite_eq_left (by omega)] at this
      exact UInt8.toNat_inj.mp this)]
    rw [Utf8.cmpGo, dite_eq_left (by omega), dite_eq_left (by omega), ite_eq_left (UInt8.lt_iff_toNat_lt.mpr hl)]
  · rw [Utf8.cmpGo_skip d d p pe q qe hp hq (pe - p) (by omega) (by omega) (fun i hi => by
      have := he i (by omega)
      rw [hx i (by omega), hy i (by omega), dite_eq_left (by omega), dite_eq_left (by omega)] at this
      exact UInt8.toNat_inj.mp this)]
    rw [Utf8.cmpGo, dite_eq_right (by omega), ite_eq_left (by omega)]

/-- Trechos de até 8 bytes, com a mesma chave e o mesmo tamanho, são iguais. -/
theorem cmp_of_key_eq (d : ByteArray) (p pe q qe : Nat) (hp : pe ≤ d.size) (hq : qe ≤ d.size) (x : UInt64) (h1 : p ≤ pe) (h2 : q ≤ qe)
    (hx : ∀ j (_ : j < 8), dig x j = if h : j < pe - p then (d[p + j]'(by omega)).toNat else 0)
    (hy : ∀ j (_ : j < 8), dig x j = if h : j < qe - q then (d[q + j]'(by omega)).toNat else 0) (hl : pe - p = qe - q) (h8 : pe - p ≤ 8) :
    Utf8.cmpGo d d p pe q qe hp hq = .eq := by
  rw [Utf8.cmpGo_skip d d p pe q qe hp hq (pe - p) (by omega) (by omega) (fun i hi => by
    have := hx i (by omega)
    rw [hy i (by omega), dite_eq_left (by omega), dite_eq_left (by omega)] at this
    exact (UInt8.toNat_inj.mp this).symm)]
  rw [Utf8.cmpGo, dite_eq_right (by omega), ite_eq_right (by omega)]

variable {n : Nat}

theorem cmpRow_go {s : StrBuf n} {i j : Fin n} (hi : s.rowOk i = true) (hj : s.rowOk j = true) :
    s.cmpRow s i j = Utf8.cmpGo s.data s.data (s.start i) (s.stop i) (s.start j) (s.stop j) (StrBuf.rowOk_iff hi).2.1 (StrBuf.rowOk_iff hj).2.1 := by
  unfold StrBuf.cmpRow
  rw [dite_eq_left ⟨hi, hj⟩, Utf8.cmpFast_eq, Utf8.cmpGo_eq]

theorem cmpRow_swap {s : StrBuf n} {i j : Fin n} (hi : s.rowOk i = true) (hj : s.rowOk j = true) : s.cmpRow s i j = (s.cmpRow s j i).swap := by
  rw [cmpRow_go hi hj, cmpRow_go hj hi, Utf8.cmpGo_eq, Utf8.cmpGo_eq]
  exact Std.OrientedOrd.eq_swap

/-- O resultado de um bloco que o laço rápido não sabe tratar. -/
@[inline] def desiste : UInt32 := 0xFFFFFFFF

/-- O byte em `p` começa um caractere, ou `p` é o fim. -/
@[inline] def edgeU (d : ByteArray) (dU : USize) (hd : dU.toNat = d.size) (p : USize) : Bool :=
  if h : p < dU then decide ((d.uget p (by have := USize.lt_iff_toNat_lt.mp h; omega)).IsUTF8FirstByte) else true

theorem edgeU_eq (d : ByteArray) (dU : USize) (hd : dU.toNat = d.size) (p : USize) : edgeU d dU hd p = Utf8.edge d p.toNat := by
  unfold edgeU Utf8.edge
  by_cases h : p < dU
  · have h' := USize.lt_iff_toNat_lt.mp h
    rw [dite_eq_left h, dite_eq_left (show p.toNat < d.size by omega)]; rfl
  · have h' : ¬ p.toNat < dU.toNat := fun x => h (USize.lt_iff_toNat_lt.mpr x)
    rw [dite_eq_right h, dite_eq_right (show ¬ p.toNat < d.size by omega)]

/-- Começo da linha `k` (o fim da linha `k - 1`). -/
@[inline] def offU (s : StrBuf n) (k : USize) (h : k.toNat < n + 1) : USize := (s.offsets.getOff 0 (USize.ofNat 0) rfl k (by omega)).toUSize

theorem offU_eq (s : StrBuf n) (k : USize) (h : k.toNat < n + 1) : (offU s k h).toNat = (s.offsets.get ⟨k.toNat, h⟩).toNat := by
  unfold offU
  rw [Buf.getOff_eq]
  simp [Nat.zero_add]

/-- O que o laço sabe da melhor linha até agora: a chave e o tamanho dela. -/
def Sabe (s : StrBuf n) (valid : Fin n → Bool) (a : UInt32) (ka : UInt64) (la : USize) : Prop :=
  a = 0 ∨ ∃ r : Fin n, a = r.val.toUInt32 + 1 ∧ valid r = true ∧ s.rowOk r = true ∧ la.toNat = s.stop r - s.start r ∧
    ∀ j (_ : j < 8), dig ka j = if h : j < s.stop r - s.start r ∧ s.stop r ≤ s.data.size then (s.data[s.start r + j]'(by omega)).toNat else 0

/-- A chave `x` é pior que `y`? -/
@[inline] def piorDe (mx : Bool) (x y : UInt64) : Bool := if mx then x < y else y < x

/-- No empate das chaves: o trecho `[p, q)` é melhor que `[pr, qr)`? -/
@[inline] def empate (d : ByteArray) (mx : Bool) (pr qr p q : USize) (h1 : qr.toNat ≤ d.size) (h2 : q.toNat ≤ d.size) : Bool :=
  if mx then Utf8.cmpW d d pr qr p q h1 h2 (qr - pr).toNat == .lt else Utf8.cmpW d d p q pr qr h2 h1 (q - p).toNat == .lt

theorem empate_eq {s : StrBuf n} {mx : Bool} {r i : Fin n} (hr : s.rowOk r = true) (hi : s.rowOk i = true) {pr qr p q : USize}
    (e1 : pr.toNat = s.start r) (e2 : qr.toNat = s.stop r) (e3 : p.toNat = s.start i) (e4 : q.toNat = s.stop i) (h1 h2) :
    empate s.data mx pr qr p q h1 h2 = betText s mx r i := by
  unfold empate betText
  rw [Utf8.cmpW_eq, Utf8.cmpW_eq, cmpRow_go hr hi, cmpRow_go hi hr]
  simp only [e1, e2, e3, e4]

/-- A melhor linha de `[k, hi)`, a partir de `a`, cuja chave é `ka` e o tamanho `la`. Só empates precisam olhar a melhor linha. -/
@[specialize] def go (s : StrBuf n) (valid : (k : USize) → k.toNat < n → Bool) (mx : Bool) (pior : UInt64 → UInt64 → Bool) (dU : USize)
    (hd : dU.toNat = s.data.size) (h8 : 8 ≤ dU.toNat) (hi : USize) (hh : hi.toNat ≤ n) (k : USize) (a : UInt32) (ka : UInt64) (la : USize) : UInt32 :=
  if h : k < hi then
    have h' := USize.lt_iff_toNat_lt.mp h
    have e := usize_toNat_succ k hi h
    if valid k (by omega) then
      let p := offU s k (by omega)
      let q := offU s (k + 1) (by omega)
      if hp : p ≤ q ∧ q ≤ dU ∧ p ≤ dU - 8 then
        if edgeU s.data dU hd p && edgeU s.data dU hd q then
          let l := q - p
          let x := key s.data p l (by
            have e8 : (8 : USize).toNat = 8 := USize.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (by decide) USize.le_size)
            have := USize.le_iff_toNat_le.mp hp.2.2
            rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by omega)), e8] at this
            omega)
          if a = 0 then go s valid mx pior dU hd h8 hi hh (k + 1) (k.toUInt32 + 1) x l
          else if pior x ka then go s valid mx pior dU hd h8 hi hh (k + 1) a ka la
          else if pior ka x then go s valid mx pior dU hd h8 hi hh (k + 1) (k.toUInt32 + 1) x l
          else if l = la ∧ l ≤ 8 then go s valid mx pior dU hd h8 hi hh (k + 1) a ka la
          else if hr : (a - 1).toUSize.toNat < n then
            let pr := offU s (a - 1).toUSize (by omega)
            let qr := offU s ((a - 1).toUSize + 1) (by
              have := hi.toNat_lt_size
              rw [USize.toNat_add, show (1 : USize).toNat = 1 by simp]
              exact Nat.lt_of_le_of_lt (Nat.mod_le ..) (by omega))
            if hq : qr ≤ dU then
              if empate s.data mx pr qr p q (hd ▸ USize.le_iff_toNat_le.mp hq) (hd ▸ USize.le_iff_toNat_le.mp hp.2.1) then go s valid mx pior dU hd h8 hi hh (k + 1) (k.toUInt32 + 1) x l
              else go s valid mx pior dU hd h8 hi hh (k + 1) a ka la
            else desiste
          else desiste
        else desiste
      else desiste
    else go s valid mx pior dU hd h8 hi hh (k + 1) a ka la
  else a
termination_by hi.toNat - k.toNat
decreasing_by all_goals omega

theorem bet_key {s : StrBuf n} {mx : Bool} {r i : Fin n} (hr : s.rowOk r = true) (hi : s.rowOk i = true) {kr ki : UInt64}
    (h1 : ∀ j (_ : j < 8), dig kr j = if h : j < s.stop r - s.start r ∧ s.stop r ≤ s.data.size then (s.data[s.start r + j]'(by omega)).toNat else 0)
    (h2 : ∀ j (_ : j < 8), dig ki j = if h : j < s.stop i - s.start i ∧ s.stop i ≤ s.data.size then (s.data[s.start i + j]'(by omega)).toNat else 0) :
    (piorDe mx ki kr = true → betText s mx r i = false) ∧ (piorDe mx kr ki = true → betText s mx r i = true) ∧
      (kr = ki → s.stop i - s.start i = s.stop r - s.start r → s.stop i - s.start i ≤ 8 → betText s mx r i = false) := by
  obtain ⟨r1, r2, _, _⟩ := StrBuf.rowOk_iff hr
  obtain ⟨i1, i2, _, _⟩ := StrBuf.rowOk_iff hi
  have cut : ∀ (v : Fin n) (hv : s.stop v ≤ s.data.size) (u : UInt64),
      (∀ j (_ : j < 8), dig u j = if h : j < s.stop v - s.start v ∧ s.stop v ≤ s.data.size then (s.data[s.start v + j]'(by omega)).toNat else 0) →
      ∀ j (_ : j < 8), dig u j = if h : j < s.stop v - s.start v then (s.data[s.start v + j]'(Nat.lt_of_lt_of_le (Nat.add_lt_of_lt_sub' h) hv)).toNat else 0 := by
    intro v hv u hu j hj
    rw [hu j hj]
    by_cases h : j < s.stop v - s.start v
    · rw [dite_eq_left ⟨h, hv⟩, dite_eq_left h]
    · rw [dite_eq_right fun x => h x.1, dite_eq_right h]
  have h1 := cut r r2 kr h1
  have h2 := cut i i2 ki h2
  have lt1 : kr < ki → s.cmpRow s r i = .lt := fun h => by rw [cmpRow_go hr hi]; exact cmp_of_key_lt _ _ _ _ _ r2 i2 _ _ r1 i1 h1 h2 h
  have lt2 : ki < kr → s.cmpRow s i r = .lt := fun h => by rw [cmpRow_go hi hr]; exact cmp_of_key_lt _ _ _ _ _ i2 r2 _ _ i1 r1 h2 h1 h
  have sw := cmpRow_swap hr hi
  have sw' := cmpRow_swap hi hr
  refine ⟨fun h => ?_, fun h => ?_, fun h hl h8 => ?_⟩
  · cases mx
    · simp only [piorDe, Bool.false_eq_true, ite_false, decide_eq_true_eq] at h
      rw [lt1 h] at sw'; simp [betText, sw']
    · simp only [piorDe, ite_true, decide_eq_true_eq] at h
      rw [lt2 h] at sw; simp [betText, sw]
  · cases mx
    · simp only [piorDe, Bool.false_eq_true, ite_false, decide_eq_true_eq] at h
      simp [betText, lt2 h]
    · simp only [piorDe, ite_true, decide_eq_true_eq] at h
      simp [betText, lt1 h]
  · subst h
    have : s.cmpRow s r i = .eq := by rw [cmpRow_go hr hi]; exact cmp_of_key_eq _ _ _ _ _ r2 i2 _ r1 i1 h1 h2 hl.symm (by omega)
    rw [this] at sw'
    cases mx <;> simp [betText, this, sw']

theorem go_eq (s : StrBuf n) (hn : n < 2 ^ 31) (valid : (k : USize) → k.toNat < n → Bool) (vv : Fin n → Bool) (hv : ∀ k h, valid k h = vv ⟨k.toNat, h⟩)
    (mx : Bool) (dU : USize) (hd) (h8) (hi : USize) (hh) (k : USize) (a : UInt32) (ka : UInt64) (la : USize) (hs : Sabe s vv a ka la) :
    go s valid mx (fun x y => piorDe mx x y) dU hd h8 hi hh k a ka la = desiste ∨
      go s valid mx (fun x y => piorDe mx x y) dU hd h8 hi hh k a ka la = foldR (bestStep vv (betText s mx)) k.toNat hi.toNat a := by
  induction hm : hi.toNat - k.toNat generalizing k a ka la with
  | zero =>
    have : ¬ k < hi := fun h => by have := USize.lt_iff_toNat_lt.mp h; omega
    right
    unfold go; rw [dite_eq_right this, foldR_stop _ _ _ _ (by omega)]
  | succ m ih =>
    have h : k < hi := by rw [USize.lt_iff_toNat_lt]; omega
    have e := usize_toNat_succ k hi h
    have hk : k.toNat < n := by omega
    have e8 : (8 : USize).toNat = 8 := USize.toNat_ofNat_of_lt' (Nat.lt_of_lt_of_le (by decide) USize.le_size)
    have ek : k.toUInt32 + 1 = (⟨k.toNat, hk⟩ : Fin n).val.toUInt32 + 1 := by
      congr 1
    rw [foldR_step _ _ _ _ (by omega) hk, ← e]
    -- os passos possíveis
    have pass : ∀ a' ka' la', bestStep vv (betText s mx) a ⟨k.toNat, hk⟩ = a' → Sabe s vv a' ka' la' →
        go s valid mx (fun x y => piorDe mx x y) dU hd h8 hi hh (k + 1) a' ka' la' = desiste ∨
        go s valid mx (fun x y => piorDe mx x y) dU hd h8 hi hh (k + 1) a' ka' la' =
          foldR (bestStep vv (betText s mx)) (k + 1).toNat hi.toNat (bestStep vv (betText s mx) a ⟨k.toNat, hk⟩) := by
      intro a' ka' la' h1 h2; rw [h1]; exact ih (k + 1) a' ka' la' h2 (by omega)
    unfold go; rw [dite_eq_left h]
    simp only [hv]
    cases hvk : vv ⟨k.toNat, hk⟩ with
    | false => exact pass _ _ _ (by simp [bestStep, hvk]) hs
    | true =>
      simp only [ite_true]
      split
      · rename_i hp
        split
        · rename_i hed
          have hp1 := USize.le_iff_toNat_le.mp hp.1
          have hp2 := USize.le_iff_toNat_le.mp hp.2.1
          have es : (offU s k (by omega)).toNat = s.start ⟨k.toNat, hk⟩ := offU_eq ..
          have et : (offU s (k + 1) (by omega)).toNat = s.stop ⟨k.toNat, hk⟩ := by
            rw [offU_eq]; unfold StrBuf.stop; simp only [e]
          have hok : s.rowOk ⟨k.toNat, hk⟩ = true := by
            rw [edgeU_eq, edgeU_eq, es, et, Bool.and_eq_true] at hed
            simp only [StrBuf.rowOk, hed.1, hed.2, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
            omega
          have el : (offU s (k + 1) (by omega) - offU s k (by omega)).toNat = s.stop ⟨k.toNat, hk⟩ - s.start ⟨k.toNat, hk⟩ := by
            rw [USize.toNat_sub_of_le _ _ hp.1, es, et]
          have hx : ∀ (hb : (offU s k (by omega)).toNat + 8 ≤ s.data.size) j (_ : j < 8), dig (key s.data (offU s k (by omega)) (offU s (k + 1) (by omega) - offU s k (by omega)) hb) j =
              if h : j < s.stop ⟨k.toNat, hk⟩ - s.start ⟨k.toNat, hk⟩ ∧ s.stop ⟨k.toNat, hk⟩ ≤ s.data.size then
                (s.data[s.start ⟨k.toNat, hk⟩ + j]'(by omega)).toNat else 0 := by
            intro hb j hj
            rw [dig_key _ _ _ _ _ hj, el]
            by_cases hc : j < s.stop ⟨k.toNat, hk⟩ - s.start ⟨k.toNat, hk⟩
            · rw [ite_eq_left hc, dite_eq_left ⟨hc, by omega⟩]; simp only [es]
            · rw [ite_eq_right hc, dite_eq_right fun x => hc x.1]
          generalize hxx : key s.data (offU s k (by omega)) (offU s (k + 1) (by omega) - offU s k (by omega)) _ = x
          have hx := fun j hj => (congrArg (fun u => dig u j) hxx).symm.trans (hx _ j hj)
          generalize hll : offU s (k + 1) (by omega) - offU s k (by omega) = l at el
          have novo : Sabe s vv (k.toUInt32 + 1) x l := .inr ⟨⟨k.toNat, hk⟩, ek, hvk, hok, el, hx⟩
          rcases hs with rfl | ⟨r, rfl, hr1, hr2, hr3, hr4⟩
          · rw [ite_eq_left rfl]
            exact pass _ _ _ (by rw [ek]; simp [bestStep, hvk]) novo
          · obtain ⟨c0, c1⟩ := code_row hn r
            obtain ⟨b1, b2, b3⟩ := bet_key (mx := mx) hr2 hok hr4 hx
            have velho : Sabe s vv (r.val.toUInt32 + 1) ka la := .inr ⟨r, rfl, hr1, hr2, hr3, hr4⟩
            have st := bestStep_row hn vv (betText s mx) r ⟨k.toNat, hk⟩ hvk
            rw [ite_eq_right c0]
            split
            · rename_i hc; exact pass _ _ _ (by rw [st, b1 hc]; rfl) velho
            · rename_i hc1
              split
              · rename_i hc; exact pass _ _ _ (by rw [st, b2 hc, ek]; rfl) novo
              · rename_i hc2
                split
                · rename_i hc
                  have l8 := USize.le_iff_toNat_le.mp hc.2
                  rw [e8] at l8
                  have hkk : ka = x := by
                    cases mx
                    · simp only [piorDe, Bool.false_eq_true, ite_false, decide_eq_true_eq] at hc1 hc2
                      exact UInt64.le_antisymm (UInt64.not_lt.mp hc2) (UInt64.not_lt.mp hc1)
                    · simp only [piorDe, ite_true, decide_eq_true_eq] at hc1 hc2
                      exact UInt64.le_antisymm (UInt64.not_lt.mp hc1) (UInt64.not_lt.mp hc2)
                  exact pass _ _ _ (by rw [st, b3 hkk (by rw [← el, ← hr3, hc.1]) (by omega)]; rfl) velho
                · split
                  · rename_i hrn
                    have er : (r.val.toUInt32 + 1 - 1).toUSize.toNat = r.val := by rw [UInt32.toNat_toUSize, c1]
                    have er1 : ((r.val.toUInt32 + 1 - 1).toUSize + 1).toNat = r.val + 1 := by
                      have big := USize.le_size
                      have := r.isLt
                      rw [usize_toNat_add_lt _ _ (by rw [er]; simp; omega), er]; simp
                    split
                    · rename_i hq
                      rw [empate_eq (r := r) (i := ⟨k.toNat, hk⟩) hr2 hok (by rw [offU_eq]; unfold StrBuf.start; simp only [er])
                        (by rw [offU_eq]; unfold StrBuf.stop; simp only [er1]) es et]
                      split
                      · rename_i hb; exact pass _ _ _ (by rw [st, hb, ek]; rfl) novo
                      · rename_i hb; exact pass _ _ _ (by rw [st, Bool.eq_false_iff.mpr hb]; rfl) velho
                    · exact .inl rfl
                  · exact .inl rfl
        · exact .inl rfl
      · exact .inl rfl

/-! ## Validação do texto em paralelo -/

/-- Bytes por bloco da validação. -/
def bloco : Nat := 262144

/-- Todo byte é ASCII? Em blocos, com até `T` tarefas. -/
def asciiT (d : ByteArray) (h : d.size < 2 ^ 32) (T : Nat) : Bool :=
  parCombine ((d.size + bloco - 1) / bloco) (fun b =>
    Utf8.asciiGo d (USize.ofNat (b.val * bloco)) (USize.ofNat (min ((b.val + 1) * bloco) d.size))
      (by have := USize.le_size; rw [toNat_ofNat_lt (by omega)]; omega) (bloco / 8 + 9)) (fun a b => a && b) true T

theorem asciiT_spec {d : ByteArray} {h : d.size < 2 ^ 32} {T : Nat} (ha : asciiT d h T = true) (j : Nat) (hj : j < d.size) : d[j] < 0x80 := by
  have big := USize.le_size
  unfold asciiT at ha
  rw [parCombine_eq, foldR_full] at ha
  have all : ∀ (l : List (Fin ((d.size + bloco - 1) / bloco))) (f : Fin ((d.size + bloco - 1) / bloco) → Bool) (a : Bool),
      l.foldl (fun a b => a && f b) a = true → a = true ∧ ∀ b ∈ l, f b = true := by
    intro l f
    induction l with
    | nil => intro a h; exact ⟨h, fun _ h => by cases h⟩
    | cons x l ih =>
      intro a h
      obtain ⟨h1, h2⟩ := ih _ h
      rw [Bool.and_eq_true] at h1
      exact ⟨h1.1, fun b hb => by rcases List.mem_cons.1 hb with rfl | hb; exact h1.2; exact h2 b hb⟩
  have hb : j / bloco < (d.size + bloco - 1) / bloco := by unfold bloco; omega
  have k := (all _ _ _ ha).2 ⟨j / bloco, hb⟩ (List.mem_finRange _)
  refine Utf8.asciiGo_spec d _ _ _ _ k j ?_ ?_
  · rw [toNat_ofNat_lt (by unfold bloco; show j / 262144 * 262144 < _; omega)]
    unfold bloco; show j / 262144 * 262144 ≤ j; omega
  · rw [toNat_ofNat_lt (by omega)]
    unfold bloco; show j < min ((j / 262144 + 1) * 262144) d.size; omega

/-- `StrBuf.clean`, com o teste de ASCII em paralelo. -/
def cleanT (s : StrBuf n) (T : Nat) : Bool :=
  s.boxed.isNone && ((if h : s.data.size < 2 ^ 32 then asciiT s.data h T else false) || s.data.validateUTF8)

theorem clean_of_cleanT {s : StrBuf n} {T : Nat} (h : cleanT s T = true) : s.clean = true := by
  unfold cleanT at h
  rw [Bool.and_eq_true, Bool.or_eq_true] at h
  have v : s.data.validateUTF8 = true := by
    rcases h.2 with h | h
    · split at h
      · have hl := Utf8.ascii_valid s.data.data.toList (fun x hx => by
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
          exact asciiT_spec h j (by simpa using hj))
        have e2 : s.data.data.toList.toByteArray = s.data := by apply ByteArray.ext; simp
        rw [e2] at hl
        exact ByteArray.validateUTF8_eq_true_iff.mpr hl
      · cases h
    · exact h
  unfold StrBuf.clean Utf8.valid
  rw [h.1, v]
  split <;> simp

/-! ## A coluna toda -/

theorem foldR_min {β : Type} (f : β → Fin n → β) (lo hi : Nat) (a : β) : foldR f lo (min hi n) a = foldR f lo hi a := by
  by_cases h : hi ≤ n
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (by omega)]
    by_cases hl : lo ≤ n
    · rw [foldR_split f lo n hi a hl (by omega), foldR_stop f n hi _ (by omega)]
    · rw [foldR_stop f lo n a (by omega), foldR_stop f lo hi a (by omega)]

/-- Um bloco: o laço das chaves e, se ele desistir, o que compara os textos. -/
@[inline] def faixa (s : StrBuf n) (hn : n < 2 ^ 31) (valid : (k : USize) → k.toNat < n → Bool) (vv : Fin n → Bool) (mx : Bool)
    (pior : UInt64 → UInt64 → Bool) (h : 8 ≤ s.data.size ∧ s.data.size < 2 ^ 32) (b : Nat) : UInt32 :=
  have big := USize.le_size
  let a := go s valid mx pior (USize.ofNat s.data.size) (toNat_ofNat_lt (by omega)) (by rw [toNat_ofNat_lt (by omega)]; exact h.1)
    (KeyMax.fim n b) (by rw [KeyMax.fim_toNat hn]; omega) (USize.ofNat (b * blockSize)) 0 0 0
  if a = desiste then bestRange vv (fun i j => betText s mx i j) (b * blockSize) ((b + 1) * blockSize) else a

theorem faixa_eq (s : StrBuf n) (hn) (valid : (k : USize) → k.toNat < n → Bool) (vv : Fin n → Bool) (hv : ∀ k h, valid k h = vv ⟨k.toNat, h⟩)
    (mx : Bool) (h) (b : Fin (nBlocks n)) : faixa s hn valid vv mx (fun x y => piorDe mx x y) h b.val =
      bestRange vv (betText s mx) (b.val * blockSize) ((b.val + 1) * blockSize) := by
  unfold faixa
  simp only
  split
  · rfl
  · rename_i hd
    rcases go_eq s hn valid vv hv mx _ _ _ (KeyMax.fim n b.val) _ (USize.ofNat (b.val * blockSize)) 0 0 0 (.inl rfl) with e | e
    · exact absurd e hd
    · rw [e, KeyMax.ini_toNat hn, KeyMax.fim_toNat hn, foldR_min]; rfl

end TextBest

/-- `Column.bestRow`; no texto, quase toda linha é decidida pelos 8 primeiros bytes. Um laço para cada caso. -/
def Column.bestRowT {t : DType} {n : Nat} (v : Column t n) (mx : Bool) (T : Nat) : UInt32 :=
  match t, v with
  | .utf8, ⟨s, b⟩ =>
    if h : n < 2 ^ 31 ∧ 8 ≤ s.data.size ∧ s.data.size < 2 ^ 32 then
      if TextBest.cleanT s T then
        let junta := fun (f : Nat → UInt32) => parCombine (nBlocks n) (fun b => f b.val) (fun a b' => Column.mergeBest (t := .utf8) ⟨s, b⟩ mx a b') 0 T
        match b, mx with
        | none, true => junta fun k => TextBest.faixa s h.1 (fun _ _ => true) (fun _ => true) true (fun x y => TextBest.piorDe true x y) h.2 k
        | none, false => junta fun k => TextBest.faixa s h.1 (fun _ _ => true) (fun _ => true) false (fun x y => TextBest.piorDe false x y) h.2 k
        | some m, true => junta fun k => TextBest.faixa s h.1 (fun k hk => m.get ⟨k.toNat, hk⟩) (fun i => m.get i) true (fun x y => TextBest.piorDe true x y) h.2 k
        | some m, false => junta fun k => TextBest.faixa s h.1 (fun k hk => m.get ⟨k.toNat, hk⟩) (fun i => m.get i) false (fun x y => TextBest.piorDe false x y) h.2 k
      else Column.bestRow (t := .utf8) ⟨s, b⟩ mx T
    else Column.bestRow (t := .utf8) ⟨s, b⟩ mx T
  | _, v => v.bestRow mx T

theorem Column.bestRowT_eq {t : DType} {n : Nat} (v : Column t n) (hn : n < 2 ^ 31) (mx : Bool) (T : Nat) :
    bestVal v (v.bestRowT mx T) = GAgg.best (betterOf t mx) none ((List.finRange n).filterMap v.get) := by
  have velho := v.bestRow_eq hn mx T
  cases t with
  | utf8 =>
    obtain ⟨s, b⟩ := v
    have key : ∀ (h : 8 ≤ s.data.size ∧ s.data.size < 2 ^ 32) (valid : (k : USize) → k.toNat < n → Bool), s.clean = true →
        (∀ k h, valid k h = vget b ⟨k.toNat, h⟩) →
        bestVal (t := .utf8) ⟨s, b⟩ (parCombine (nBlocks n) (fun k => TextBest.faixa s hn valid (vget b) mx (fun x y => TextBest.piorDe mx x y) h k.val)
          (fun a b' => Column.mergeBest (t := .utf8) ⟨s, b⟩ mx a b') 0 T) =
        GAgg.best (betterOf .utf8 mx) none ((List.finRange n).filterMap (Column.get (t := .utf8) ⟨s, b⟩)) := by
      intro h valid hc hv
      have e : (fun k : Fin (nBlocks n) => TextBest.faixa s hn valid (vget b) mx (fun x y => TextBest.piorDe mx x y) h k.val) =
          fun k => bestRange (Column.validAt (t := .utf8) ⟨s, b⟩) (betAt .utf8 s mx) (k.val * blockSize) ((k.val + 1) * blockSize) := by
        funext k
        rw [TextBest.faixa_eq s hn valid _ hv, betText_eq hc]; rfl
      rw [e, parCombine_eq]
      simp only [bestRange, Column.mergeBest]
      rw [foldR_blocks _ 0 blockSize (nBlocks n) (nBlocks_cover n) _ (fun acc lo hi => by
          rw [foldR_seg, foldR_seg]
          exact bestMerge_foldl hn _ (betAt .utf8 s mx) (fun _ _ => betterOf_asymm .utf8 mx) (fun _ _ _ => betterOf_trans_false .utf8 mx) acc _),
        foldR_full]
      exact bestVal_foldl (t := .utf8) ⟨s, b⟩ hn mx _
    simp only [Column.bestRowT]
    split
    · rename_i h
      split
      · rename_i hc
        have hc := TextBest.clean_of_cleanT hc
        cases b <;> cases mx <;> exact key h.2 _ hc fun _ _ => rfl
      · exact velho
    · exact velho
  | _ => exact velho

end Tabulean
