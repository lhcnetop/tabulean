import Tabulean.Compute.RollBest
import Tabulean.Compute.BufIx
import Tabulean.Proof.FloatOrder

/-! # Somas rolantes em `Float`

Somar o valor que entra e subtrair o que sai mudaria o arredondamento: o resultado é a soma dos valores da janela, do mais novo para o
mais velho, a partir de `0`. O custo continua proporcional à janela, mas oito janelas vizinhas são somadas ao mesmo tempo (`win8`), cada
uma na sua ordem. Nulos e linhas que não existem entram como `-0.0`, que não muda soma nenhuma (`float_add_negZero`). -/

namespace Tabulean

section
open Float.Model Float.Model.UnpackedFloat FloatKey FloatBits

theorem add_negZero_unp (spec : Format) (x : UnpackedFloat) : UnpackedFloat.add spec x (.zero .negative) = x := by
  cases x with
  | zero s => cases s <;> rfl
  | _ => rfl

/-- `-0.0` é neutro da soma: nem `0.0`, nem `-0.0`, nem `NaN` mudam. -/
theorem float_add_negZero (x : Float) : x + Float.ofBits 0x8000000000000000 = x := by
  have e : (Float.ofBits 0x8000000000000000).toModel.unpack = .zero .negative := rfl
  have h : (x + Float.ofBits 0x8000000000000000).toBits = x.toBits := by
    show UInt64.ofBitVec (UnpackedFloat.pack Format.binary64 (UnpackedFloat.add Format.binary64 x.toModel.unpack (Float.ofBits 0x8000000000000000).toModel.unpack)) = _
    rw [e, add_negZero_unp]
    exact UInt64.toBitVec_inj.mp (pack_unpack (spec := Format.binary64) x.toBits.toBitVec x.toModel.valid)
  rw [← Float.ofBits_toBits (x + _), h, Float.ofBits_toBits]
end

namespace Roll

theorem foldl_getD_negZero (l : List (Option Float)) (s : Float) :
    (l.map (·.getD (Float.ofBits 0x8000000000000000))).foldl (· + ·) s = (l.filterMap id).foldl (· + ·) s := by
  induction l generalizing s with
  | nil => rfl
  | cons o l ih =>
    cases o with
    | none => rw [List.map_cons, List.foldl_cons, Option.getD_none, float_add_negZero, ih]; rfl
    | some x => rw [List.map_cons, List.foldl_cons, Option.getD_some, ih]; rfl

/-- A soma das posições `k + 1 … k + t`, da última para a primeira, a partir de `s`. -/
def back (Y : Nat → Float) (k t : Nat) (s : Float) : Float := ((List.range' (k + 1) t).reverse.map Y).foldl (· + ·) s

theorem back_succ (Y : Nat → Float) (k t : Nat) (s : Float) : back Y k (t + 1) s = back Y k t (s + Y (k + t + 1)) := by
  unfold back
  rw [List.range'_1_concat, List.reverse_append, List.map_append, List.foldl_append, show k + 1 + t = k + t + 1 by omega]; rfl

/-- Um vetor de `S` bytes. -/
abbrev Bytes (S : Nat) := {a : ByteArray // a.size = S}

@[inline] def put {S : Nat} (hS : S < USize.size) (a : Bytes S) (i : USize) (v : UInt64) (h : i.toNat * 8 + 8 ≤ S) : Bytes S :=
  ⟨Word.uwrite a.1 i v ⟨by rw [a.2]; exact h, by rw [a.2]; exact hS⟩, by rw [Word.uwrite_eq, Word.size_write]; exact a.2⟩

theorem read_put {S : Nat} (hS : S < USize.size) (a : Bytes S) (i : USize) (v : UInt64) (h) (j : Nat) :
    (Word.read (put hS a i v h).1 j : UInt64) = if i.toNat = j then v else Word.read a.1 j := by
  unfold put
  simp only [Word.uwrite_eq]
  by_cases e : i.toNat = j
  · subst e
    rw [ite_eq_left rfl, Word.read_write_self _ _ _ (by rw [a.2]; show (i.toNat + 1) * 8 ≤ S; omega) (by rw [a.2]; exact hS)]
  · rw [ite_eq_right e, Word.read_write_ne _ _ _ _ e]

theorem off_toNat (p : USize) (c : Nat) (h : p.toNat + c < USize.size) : (p + USize.ofNat c).toNat = p.toNat + c := by
  have : (USize.ofNat c).toNat = c := toNat_ofNat_lt (by omega)
  rw [usize_toNat_add_lt _ _ (by omega), this]

section
variable {N S : Nat}

/-- O valor na posição `p` (a `p + 1` da sequência). -/
@[inline] def at' (y : FloatArray) (hy : y.size = N ∧ N < USize.size) (p : USize) (h : p.toNat < N) : Float :=
  y.uget p (by rw [hy.1]; exact h)

/-- Grava os resultados das linhas `k … k + 7`. -/
@[inline] def put8 (hS : S < USize.size) (k : USize) (s0 s1 s2 s3 s4 s5 s6 s7 : Float) (a : Bytes S)
    (ha : (k.toNat + 8) * 8 ≤ S) : Bytes S :=
  have o (c : Nat) (hc : c < 8) : (k + USize.ofNat c).toNat * 8 + 8 ≤ S := by rw [off_toNat k c (by omega)]; omega
  let a := put hS a (k + USize.ofNat 0) s0.toBits (o 0 (by decide))
  let a := put hS a (k + USize.ofNat 1) s1.toBits (o 1 (by decide))
  let a := put hS a (k + USize.ofNat 2) s2.toBits (o 2 (by decide))
  let a := put hS a (k + USize.ofNat 3) s3.toBits (o 3 (by decide))
  let a := put hS a (k + USize.ofNat 4) s4.toBits (o 4 (by decide))
  let a := put hS a (k + USize.ofNat 5) s5.toBits (o 5 (by decide))
  let a := put hS a (k + USize.ofNat 6) s6.toBits (o 6 (by decide))
  put hS a (k + USize.ofNat 7) s7.toBits (o 7 (by decide))

theorem read_put8 (hS : S < USize.size) (k : USize) (G : Nat → Float) (a : Bytes S) (ha) (i : Nat) :
    (Word.read (put8 hS k (G k.toNat) (G (k.toNat + 1)) (G (k.toNat + 2)) (G (k.toNat + 3)) (G (k.toNat + 4)) (G (k.toNat + 5)) (G (k.toNat + 6)) (G (k.toNat + 7)) a ha).1 i : UInt64) =
      if k.toNat ≤ i ∧ i < k.toNat + 8 then (G i).toBits else Word.read a.1 i := by
  have o (c : Nat) (hc : c < 8) : (k + USize.ofNat c).toNat = k.toNat + c := off_toNat k c (by omega)
  unfold put8
  simp only [read_put, o 0 (by decide), o 1 (by decide), o 2 (by decide), o 3 (by decide), o 4 (by decide), o 5 (by decide), o 6 (by decide), o 7 (by decide), Nat.add_zero]
  by_cases h : k.toNat ≤ i ∧ i < k.toNat + 8
  · rw [ite_eq_left h]
    obtain ⟨c, rfl⟩ : ∃ c, i = k.toNat + c := ⟨i - k.toNat, by omega⟩
    have hc : c < 8 := by omega
    match c, hc with
    | 0, _ => simp
    | 1, _ => simp
    | 2, _ => simp
    | 3, _ => simp
    | 4, _ => simp
    | 5, _ => simp
    | 6, _ => simp
    | 7, _ => simp
  · rw [ite_eq_right h]
    repeat rw [ite_eq_right (by omega)]

/-- As janelas das linhas `k … k + 7`, somadas juntas: `p` desce do fim da primeira até `k`. -/
def win8 (hS : S < USize.size) (y : FloatArray) (hy : y.size = N ∧ N < USize.size) (k p : USize)
    (s0 s1 s2 s3 s4 s5 s6 s7 : Float) (a : Bytes S) (ha : (k.toNat + 8) * 8 ≤ S) (hp : p.toNat + 7 ≤ N) : Bytes S :=
  if h : k < p then
    have h' := USize.lt_iff_toNat_lt.mp h
    have e : (p - 1).toNat = p.toNat - 1 := pred_toNat (k := p) (by omega)
    have o (c : Nat) (hc : c < 8) : (p - 1 + USize.ofNat c).toNat < N := by rw [off_toNat _ c (by omega)]; omega
    win8 hS y hy k (p - 1) (s0 + at' y hy (p - 1) (by omega)) (s1 + at' y hy (p - 1 + USize.ofNat 1) (o 1 (by decide)))
      (s2 + at' y hy (p - 1 + USize.ofNat 2) (o 2 (by decide))) (s3 + at' y hy (p - 1 + USize.ofNat 3) (o 3 (by decide)))
      (s4 + at' y hy (p - 1 + USize.ofNat 4) (o 4 (by decide))) (s5 + at' y hy (p - 1 + USize.ofNat 5) (o 5 (by decide)))
      (s6 + at' y hy (p - 1 + USize.ofNat 6) (o 6 (by decide))) (s7 + at' y hy (p - 1 + USize.ofNat 7) (o 7 (by decide))) a ha (by omega)
  else put8 hS k s0 s1 s2 s3 s4 s5 s6 s7 a ha
termination_by p.toNat
decreasing_by omega

theorem at'_eq (y : FloatArray) (hy : y.size = N ∧ N < USize.size) (Y : Nat → Float)
    (hY : ∀ q, q < N → y.data[q]? = some (Y (q + 1))) (p : USize) (h : p.toNat < N) : at' y hy p h = Y (p.toNat + 1) := by
  have e := hY _ h
  obtain ⟨ds⟩ := y
  rw [Array.getElem?_eq_getElem (show p.toNat < ds.size from Nat.lt_of_lt_of_eq h hy.1.symm)] at e
  exact Option.some.inj e

theorem win8_eq (hS : S < USize.size) (y : FloatArray) (hy : y.size = N ∧ N < USize.size) (Y : Nat → Float)
    (hY : ∀ q, q < N → y.data[q]? = some (Y (q + 1))) (k p : USize) (s0 s1 s2 s3 s4 s5 s6 s7 : Float) (a : Bytes S) (ha) (hp)
    (t : Nat) (ht : p.toNat = k.toNat + t) :
    win8 hS y hy k p s0 s1 s2 s3 s4 s5 s6 s7 a ha hp =
      put8 hS k (back Y k.toNat t s0) (back Y (k.toNat + 1) t s1) (back Y (k.toNat + 2) t s2) (back Y (k.toNat + 3) t s3)
        (back Y (k.toNat + 4) t s4) (back Y (k.toNat + 5) t s5) (back Y (k.toNat + 6) t s6) (back Y (k.toNat + 7) t s7) a ha := by
  induction t generalizing p s0 s1 s2 s3 s4 s5 s6 s7 with
  | zero =>
    have : ¬ k < p := fun h => by have := USize.lt_iff_toNat_lt.mp h; omega
    unfold win8; rw [dite_eq_right this]; rfl
  | succ t ih =>
    have h : k < p := by rw [USize.lt_iff_toNat_lt]; omega
    have e : (p - 1).toNat = k.toNat + t := by rw [pred_toNat (k := p) (by omega)]; omega
    have o (c : Nat) (hc : c < 8) : (p - 1 + USize.ofNat c).toNat = k.toNat + c + t := by rw [off_toNat _ c (by omega), e]; omega
    unfold win8; rw [dite_eq_left h]
    simp only [at'_eq y hy Y hY]
    rw [ih (p - 1) _ _ _ _ _ _ _ _ _ e]
    simp only [back_succ, e, o 1 (by decide), o 2 (by decide), o 3 (by decide), o 4 (by decide), o 5 (by decide), o 6 (by decide), o 7 (by decide)]

/-- A janela de uma linha só. -/
def win1 (y : FloatArray) (hy : y.size = N ∧ N < USize.size) (k p : USize) (s : Float) (hp : p.toNat ≤ N) : Float :=
  if h : k < p then
    have h' := USize.lt_iff_toNat_lt.mp h
    have e : (p - 1).toNat = p.toNat - 1 := pred_toNat (k := p) (by omega)
    win1 y hy k (p - 1) (s + at' y hy (p - 1) (by omega)) (by omega)
  else s
termination_by p.toNat
decreasing_by omega

theorem win1_eq (y : FloatArray) (hy : y.size = N ∧ N < USize.size) (Y : Nat → Float)
    (hY : ∀ q, q < N → y.data[q]? = some (Y (q + 1))) (k p : USize) (s : Float) (hp) (t : Nat) (ht : p.toNat = k.toNat + t) :
    win1 y hy k p s hp = back Y k.toNat t s := by
  induction t generalizing p s with
  | zero =>
    have : ¬ k < p := fun h => by have := USize.lt_iff_toNat_lt.mp h; omega
    unfold win1; rw [dite_eq_right this]; rfl
  | succ t ih =>
    have h : k < p := by rw [USize.lt_iff_toNat_lt]; omega
    have e : (p - 1).toNat = k.toNat + t := by rw [pred_toNat (k := p) (by omega)]; omega
    unfold win1; rw [dite_eq_left h]; simp only [at'_eq y hy Y hY]
    rw [ih (p - 1) _ _ e, back_succ, e]

/-- Todas as linhas, de oito em oito, e o resto uma a uma. -/
def winGo {len w : Nat} (hS : len * 8 < USize.size) (y : FloatArray)
    (hy : y.size = len + w ∧ len + w < USize.size) (lenU wU : USize) (hn : lenU.toNat = len) (hw : wU.toNat = w) (k : USize) (hk : k.toNat ≤ len)
    (a : Bytes (len * 8)) : Bytes (len * 8) :=
  have hs : (lenU - k).toNat = len - k.toNat := by rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le]; omega), hn]
  if h : USize.ofNat 8 ≤ lenU - k then
    have h' : 8 ≤ len - k.toNat := by
      have := USize.le_iff_toNat_le.mp h; rw [hs, toNat_ofNat_lt (by have := USize.le_size; omega)] at this; exact this
    have hp : (k + wU).toNat = k.toNat + w := by rw [usize_toNat_add_lt _ _ (by omega), hw]
    have hk' : (k + USize.ofNat 8).toNat = k.toNat + 8 := off_toNat k 8 (by omega)
    winGo hS y hy lenU wU hn hw (k + USize.ofNat 8) (by omega) (win8 hS y hy k (k + wU) 0 0 0 0 0 0 0 0 a (by omega) (by omega))
  else if h1 : k < lenU then
    have h1' := USize.lt_iff_toNat_lt.mp h1
    have hp : (k + wU).toNat = k.toNat + w := by rw [usize_toNat_add_lt _ _ (by omega), hw]
    have hk' := usize_toNat_succ k lenU h1
    winGo hS y hy lenU wU hn hw (k + 1) (by omega) (put hS a k (win1 y hy k (k + wU) 0 (by omega)).toBits (by omega))
  else a
termination_by len - k.toNat
decreasing_by all_goals omega

theorem winGo_spec {len w : Nat} (hS : len * 8 < USize.size) (y : FloatArray)
    (hy : y.size = len + w ∧ len + w < USize.size) (Y : Nat → Float) (hY : ∀ q, q < len + w → y.data[q]? = some (Y (q + 1)))
    (lenU wU : USize) (hn hw)
    (k : USize) (hk : k.toNat ≤ len) (a : Bytes (len * 8)) (i : Nat) (hi : i < len) :
    (Word.read (winGo hS y hy lenU wU hn hw k hk a).1 i : UInt64) = if k.toNat ≤ i then (back Y i w 0).toBits else Word.read a.1 i := by
  induction hq : len - k.toNat using Nat.strongRecOn generalizing k a with
  | ind q ih =>
    have hs : (lenU - k).toNat = len - k.toNat := by rw [USize.toNat_sub_of_le _ _ (by rw [USize.le_iff_toNat_le]; omega), hn]
    have h8 : (USize.ofNat 8).toNat = 8 := toNat_ofNat_lt (by have := USize.le_size; omega)
    unfold winGo
    by_cases h : USize.ofNat 8 ≤ lenU - k
    · have h' : 8 ≤ len - k.toNat := by have := USize.le_iff_toNat_le.mp h; rw [hs, h8] at this; exact this
      have hp : (k + wU).toNat = k.toNat + w := by rw [usize_toNat_add_lt _ _ (by omega), hw]
      have hk' : (k + USize.ofNat 8).toNat = k.toNat + 8 := off_toNat k 8 (by omega)
      rw [dite_eq_left h, ih (len - (k.toNat + 8)) (by omega) _ _ _ (by rw [hk']), hk', win8_eq hS y hy Y hY _ _ _ _ _ _ _ _ _ _ _ _ _ w hp,
        read_put8 hS k (fun j => back Y j w 0) a _]
      by_cases h1 : k.toNat + 8 ≤ i
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
      · rw [ite_eq_right h1]
        by_cases h2 : k.toNat ≤ i
        · rw [ite_eq_left ⟨h2, by omega⟩, ite_eq_left h2]
        · rw [ite_eq_right (fun x => h2 x.1), ite_eq_right h2]
    · rw [dite_eq_right h]
      by_cases h1 : k < lenU
      · have h1' := USize.lt_iff_toNat_lt.mp h1
        have hp : (k + wU).toNat = k.toNat + w := by rw [usize_toNat_add_lt _ _ (by omega), hw]
        have hk' := usize_toNat_succ k lenU h1
        rw [dite_eq_left h1, ih (len - (k.toNat + 1)) (by omega) _ _ _ (by rw [hk']), hk', read_put, win1_eq y hy Y hY _ _ _ _ w hp]
        by_cases h2 : k.toNat = i
        · subst h2; simp
        · rw [ite_eq_right h2]
          by_cases h3 : k.toNat + 1 ≤ i
          · rw [ite_eq_left h3, ite_eq_left (by omega)]
          · rw [ite_eq_right h3, ite_eq_right (by omega)]
      · have : ¬ k.toNat < lenU.toNat := fun x => h1 (USize.lt_iff_toNat_lt.mpr x)
        rw [dite_eq_right h1, ite_eq_right (by omega)]

/-- As posições `0 … NU - 1` em um `FloatArray`, que se lê sem chamar a conversão dos bits a cada vez. -/
@[specialize] def padGo (f : USize → Float) (NU k : USize) (y : FloatArray) (hy : y.size = k.toNat) (hk : k.toNat ≤ NU.toNat) : {y : FloatArray // y.size = NU.toNat} :=
  if h : k < NU then
    have h' := USize.lt_iff_toNat_lt.mp h
    have e := usize_toNat_succ k NU h
    padGo f NU (k + 1) (y.push (f k)) (by rw [e, ← hy]; exact Array.size_push _) (by omega)
  else ⟨y, by have : ¬ k.toNat < NU.toNat := fun x => h (USize.lt_iff_toNat_lt.mpr x); omega⟩
termination_by NU.toNat - k.toNat
decreasing_by omega

theorem padGo_spec (f : USize → Float) (NU k : USize) (y : FloatArray) (hy hk) (Y : Nat → Float) (hf : ∀ j : USize, j.toNat < NU.toNat → f j = Y (j.toNat + 1))
    (h0 : ∀ q, q < k.toNat → y.data[q]? = some (Y (q + 1))) (q : Nat) (hq : q < NU.toNat) : (padGo f NU k y hy hk).1.data[q]? = some (Y (q + 1)) := by
  induction hm : NU.toNat - k.toNat generalizing k y with
  | zero =>
    have : ¬ k < NU := fun h => by have := USize.lt_iff_toNat_lt.mp h; omega
    unfold padGo; rw [dite_eq_right this]; exact h0 q (by omega)
  | succ m ih =>
    have h : k < NU := by rw [USize.lt_iff_toNat_lt]; omega
    have e := usize_toNat_succ k NU h
    unfold padGo; rw [dite_eq_left h]
    refine ih _ _ _ _ (fun p hp => ?_) (by omega)
    show (y.data.push (f k))[p]? = _
    have hy' : y.data.size = k.toNat := hy
    rw [Array.getElem?_push]
    split
    · rename_i h1; rw [hf k (by omega), h1, hy']
    · exact h0 p (by omega)

/-- As somas das janelas de `w` posições: a da linha `k` vai da posição `k + w` à `k + 1`; `f k` é a posição `k + 1`. -/
@[inline] def winSums (len w : Nat) (f : USize → Float) (wU : USize) (hw : wU.toNat = w) (hN : (len + w) * 8 < USize.size) : Buf UInt64 len :=
  have hS : len * 8 < USize.size := by omega
  have hNU : (USize.ofNat (len + w)).toNat = len + w := toNat_ofNat_lt (by omega)
  let y := padGo f (USize.ofNat (len + w)) 0 (FloatArray.emptyWithCapacity (len + w)) rfl (Nat.zero_le _)
  let r := winGo hS y.1 ⟨y.2.trans hNU, by omega⟩ (USize.ofNat len) wU (toNat_ofNat_lt (by omega)) hw 0 (Nat.zero_le _)
    ⟨ByteArray.replicate (len * 8) 0, Buf.size_replicate _ _⟩
  ⟨r.1, r.2, by rw [r.2]; exact hS⟩

theorem get_winSums {len w : Nat} (f : USize → Float) (wU : USize) (hw) (hN) (Y : Nat → Float)
    (hf : ∀ k : USize, k.toNat < len + w → f k = Y (k.toNat + 1)) (i : Fin len) :
    (winSums len w f wU hw hN).get i = (back Y i.val w 0).toBits := by
  have hNU : (USize.ofNat (len + w)).toNat = len + w := toNat_ofNat_lt (by omega)
  show Word.read _ i.val = _
  unfold winSums
  exact (winGo_spec _ _ _ Y (fun q hq => padGo_spec f (USize.ofNat (len + w)) 0 (FloatArray.emptyWithCapacity (len + w)) rfl (Nat.zero_le _) Y
    (fun j hj => hf j (by omega)) (fun q hq => absurd (show q < 0 from hq) (Nat.not_lt_zero q)) q (by omega))
    _ _ _ hw 0 (Nat.zero_le _) _ i.val i.isLt).trans (ite_eq_left (Nat.zero_le _))

end
end Roll
end Tabulean
