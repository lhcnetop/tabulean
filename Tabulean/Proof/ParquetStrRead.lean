import Tabulean.Proof.ParquetStr

/-! # Textos: o que o leitor monta

Da sequência de textos PLAIN (`plainStrs_read`) ou dos índices de dicionário (`dictStrs_read`), o leitor monta os offsets e os
bytes de um fragmento. `Built` diz quais são: os bytes dos textos das linhas, em ordem, e onde cada linha começa. -/

namespace Tabulean.Parquet
open Tabulean.IO Tabulean.Thrift
open IO.K IO.Snappy

/-- Os bytes das linhas `rs`. -/
def txt (rs : List (Option ByteArray)) : ByteArray := joined (somes rs)

theorem txt_append (a b : List (Option ByteArray)) : txt (a ++ b) = txt a ++ txt b := by unfold txt; rw [somes_append, joined_append]
theorem txt_one (v : ByteArray) : txt [some v] = v := by simp [txt, joined]
theorem txt_none : txt [none] = .empty := rfl
theorem size_txt_take (L : List (Option ByteArray)) (i : Nat) : (txt (L.take i)).size ≤ (txt L).size := by
  conv => rhs; rw [← List.take_append_drop i L]
  rw [txt_append, ByteArray.size_append]; omega

/-- `offs` e `data` com as linhas `L` já escritas, de um total de `n` linhas e `T` bytes. -/
structure Built (n T : Nat) (L : List (Option ByteArray)) (offs data : ByteArray) : Prop where
  size : offs.size = 4 * (n + 1)
  offs : ∀ i ≤ L.length, offAt offs i = (txt (L.take i)).size
  data : Filled T data (txt L)

theorem Built.start (n T : Nat) : Built n T [] (ByteArray.replicate (4 * (n + 1)) 0) (ByteArray.replicate T 0) where
  size := Buf.size_replicate ..
  offs i hi := by rw [show i = 0 by simpa using hi]; exact (offsTo_zeros n).zero
  data := ⟨Buf.size_replicate _ _, Nat.zero_le _, by simp [txt, joined]⟩

/-- Uma linha a mais: o offset do fim dela e, se for válida, os seus bytes. -/
theorem Built.step {n T : Nat} {L : List (Option ByteArray)} {offs data data' : ByteArray} (h : Built n T L offs data) (hn : n * 8 < USize.size)
    (hL : L.length < n) (hT : T < 2 ^ 32) (x : Option ByteArray) (hd : Filled T data' (txt L ++ txt [x])) :
    Built n T (L ++ [x]) (wru32 offs ((L.length + 1).toUSize <<< 2) ((txt L).size + (txt [x]).size).toUSize.toUInt32) data' where
  size := by rw [size_wru32]; exact h.size
  offs i hi := by
    have hf := hd.fits
    rw [ByteArray.size_append] at hf
    rw [offAt_wr h.size (by omega) hn (by omega)]
    simp only [List.length_append, List.length_singleton] at hi
    by_cases c : i = L.length + 1
    · rw [ite_eq_left c, c, List.take_of_length_le (by simp), txt_append, ByteArray.size_append]
    · rw [ite_eq_right c, h.offs i (by omega), List.take_append_of_le_length (by omega)]
  data := by rw [txt_append]; exact hd

/-- Copiar `len` bytes para o fim do que já foi escrito, por palavra ou por trecho. -/
theorem Filled.copyBytes {n : Nat} {out b v src : ByteArray} (h : Filled n out b) {s : Nat} (hs : s + v.size ≤ src.size) (hz : src.size < USize.size)
    (hn : b.size + v.size ≤ n) (hu : n + 8 < USize.size) (hv : ∀ k < v.size, IO.gb src (s + k) = IO.gb v k) :
    Filled n (K.copyBytes src s.toUSize out b.size.toUSize v.size.toUSize) (b ++ v) := by
  have hU := usize_big
  have tb := toUSize_toNat (n := b.size) (by omega)
  have ts := toUSize_toNat (n := s) (by omega)
  have tv := toUSize_toNat (n := v.size) (by omega)
  have hsz := h.size
  have t8 : (b.size.toUSize + 8).toNat = b.size + 8 := by
    rw [show (8 : USize) = (8 : Nat).toUSize from rfl, ofN_add (by omega), toUSize_toNat (by omega)]
  refine .of_gb ((size_copyBytes (by rw [tb, tv]; omega)).trans h.size) (by rw [ByteArray.size_append]; exact hn) fun i hi => ?_
  rw [ByteArray.size_append] at hi
  rw [gb_append]
  unfold K.copyBytes
  rw [t8]
  split
  · rename_i c
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c
    have c1 : v.size ≤ 8 := by
      have := USize.le_iff_toNat_le.1 c.1; rw [tv, show (8 : USize).toNat = 8 from toUSize_toNat (n := 8) (by omega)] at this
      exact this
    rw [wru64_eq _ _ (by omega) (by rw [tb]; omega), tb, gb_wr64 _ _ _ _ (by omega) (by omega), rdu64_eq, ts]
    by_cases ci : i < b.size
    · rw [ite_eq_right (by omega), ite_eq_left ci, h.gb ci]
    · rw [ite_eq_left (by omega), ite_eq_right ci, rd64_byte _ _ _ (by omega)]
      exact hv _ (by omega)
  · rw [tb, ts, tv, gb_copySlice _ _ _ _ _ _ _ hs (by omega)]
    by_cases ci : i < b.size
    · rw [ite_eq_right (by omega), ite_eq_left ci, h.gb ci]
    · rw [ite_eq_left (by omega), ite_eq_right ci]; exact hv _ (by omega)

/-! ## PLAIN -/

/-- `b` tem os bytes `V` a partir de `p`. -/
def HasAt (b : ByteArray) (p : Nat) (V : ByteArray) : Prop := p + V.size ≤ b.size ∧ ∀ k < V.size, gb b (p + k) = gb V k

theorem HasAt.left {b A B : ByteArray} {p : Nat} (h : HasAt b p (A ++ B)) : HasAt b p A :=
  ⟨by have := h.1; rw [ByteArray.size_append] at this; omega, fun k hk => by
    rw [h.2 k (by rw [ByteArray.size_append]; omega), gb_append, ite_eq_left hk]⟩

theorem HasAt.right {b A B : ByteArray} {p : Nat} (h : HasAt b p (A ++ B)) : HasAt b (p + A.size) B :=
  ⟨by have := h.1; rw [ByteArray.size_append] at this; omega, fun k hk => by
    rw [Nat.add_assoc, h.2 (A.size + k) (by rw [ByteArray.size_append]; omega), gb_append, ite_eq_right (by omega)]; congr 1; omega⟩

theorem HasAt.len {b : ByteArray} {p : Nat} {n : Nat} (h : HasAt b p (le32 n.toUInt32)) (hb : b.size < USize.size) : rdu32 b p.toUSize = n.toUInt32 := by
  have hz := h.1
  rw [size_le32] at hz
  rw [rdu32_eq, toUSize_toNat (by omega)]
  have hU := usize_big
  have e := rd32_append .empty .empty n.toUInt32 (by simp; omega)
  rw [ByteArray.empty_append, ByteArray.append_empty] at e
  rw [← e]
  exact rd32_congr fun k hk => by rw [h.2 k (by rw [size_le32]; exact hk)]; congr 1; simp

theorem plainStrTotal_eq {b : ByteArray} {stop : Nat} (hb : b.size < USize.size) (hs : stop < 2 ^ 63) : ∀ (vs : List ByteArray) (p tot : Nat),
    HasAt b p (encVs vs) → p + (encVs vs).size ≤ stop → tot + (encVs vs).size < 2 ^ 63 → (∀ v ∈ vs, v.size < 2 ^ 32) →
    plainStrTotal b stop.toUInt64 p.toUInt64 tot.toUInt64 vs.length = .ok (tot + (joined vs).size) := by
  intro vs
  induction vs with
  | nil => intro p tot _ _ h _; simp only [List.length_nil, plainStrTotal, joined]; rw [show tot.toUInt64.toNat = tot by simp; omega]; rfl
  | cons v vs ih =>
    intro p tot hH hp ht hv
    have hv1 := hv v (by simp)
    rw [encVs_cons] at hH
    have z : (encVs (v :: vs)).size = 4 + v.size + (encVs vs).size := by rw [encVs_cons]; simp only [ByteArray.size_append, size_le32]
    have hl := hH.left.left.len hb
    have hr := hH.right
    simp only [ByteArray.size_append, size_le32] at hr
    rw [z] at hp ht
    unfold plainStrTotal
    simp only [List.length_cons]
    rw [toUSize_of64, hl]
    have e1 : (p.toUInt64 + 4 + v.size.toUInt32.toUInt64) = (p + (4 + v.size)).toUInt64 := by
      apply UInt64.toNat_inj.1; simp; omega
    have e2 : (tot.toUInt64 + v.size.toUInt32.toUInt64) = (tot + v.size).toUInt64 := by
      apply UInt64.toNat_inj.1; simp; omega
    rw [e1, e2, ite_eq_right (by
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt]; simp; omega)]
    rw [ih _ _ hr (by omega) (by omega) (fun x hx => hv x (by simp [hx]))]
    simp only [joined, ByteArray.size_append, Nat.add_assoc]

theorem plainStrs_succ (b valid : ByteArray) (all : Bool) (p r n o : USize) (offs data : ByteArray) (bad : Bool) (f : Nat) :
    plainStrs b valid all p r n o offs data bad (f + 1) = if r < n then
      if (all || bitAtU valid r) = true then
        plainStrs b valid all (p + 4 + (rdu32 b p).toUSize) (r + 1) n (o + (rdu32 b p).toUSize)
          (wru32 offs ((r + 1) <<< 2) (o + (rdu32 b p).toUSize).toUInt32) (copyBytes b (p + 4) data o (rdu32 b p).toUSize)
          (bad || (decide ((rdu32 b p).toUSize > 0) && (gbu b (p + 4)) &&& 0xC0 == 0x80)) f
      else plainStrs b valid all p (r + 1) n o (wru32 offs ((r + 1) <<< 2) o.toUInt32) data bad f
    else (offs, data, bad) := rfl

theorem first_byte : ∀ n < 256, n.toUInt8.IsUTF8FirstByte → (n.toUInt8 &&& 0xC0 == 0x80) = false := by
  unfold UInt8.IsUTF8FirstByte
  decide +kernel

/-- Um texto válido não começa no meio de um caractere. -/
theorem utf8_first {v : ByteArray} (h : v.IsValidUTF8) (hz : 0 < v.size) : ((gb v 0) &&& 0xC0 == 0x80) = false := by
  have := h.isUTF8FirstByte_getElem_zero hz
  rw [gb_lt hz]
  have e := first_byte v[0].toNat (UInt8.toNat_lt _)
  rw [show v[0].toNat.toUInt8 = v[0] by simp] at e
  exact e this

theorem utf8_joined : ∀ {vs : List ByteArray}, (∀ v ∈ vs, v.IsValidUTF8) → (joined vs).IsValidUTF8
  | [], _ => ByteArray.isValidUTF8_empty
  | v :: vs, h => (h v (by simp)).append (utf8_joined fun x hx => h x (by simp [hx]))

theorem plainStrs_read {b pv : ByteArray} {all : Bool} {n T : Nat} (hb : b.size < USize.size) (hn : n * 8 < USize.size) (hT : T < 2 ^ 31) (hpv : all = true ∨ pv.size < USize.size) :
    ∀ (R L : List (Option ByteArray)) (p : Nat) (offs data : ByteArray), L.length + R.length = n → Built n T L offs data →
      (txt (L ++ R)).size ≤ T → HasAt b p (encVs (somes R)) → (∀ v ∈ somes R, v.IsValidUTF8) →
      (∀ i (h : i < R.length), (all || bitAt pv (L.length + i)) = R[i].isSome) →
      ∃ o d, plainStrs b pv all p.toUSize L.length.toUSize n.toUSize (txt L).size.toUSize offs data false R.length = (o, d, false) ∧
        Built n T (L ++ R) o d := by
  have hU := usize_big
  intro R
  induction R with
  | nil => intro L p offs data _ h _ _ _ _; exact ⟨_, _, rfl, by rw [List.append_nil]; exact h⟩
  | cons x R ih =>
    intro L p offs data hl hB ht hH hu hp
    simp only [List.length_cons] at hl ⊢
    have eL : L ++ x :: R = (L ++ [x]) ++ R := by simp
    have hp0 := hp 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at hp0
    have hp' : ∀ i (h : i < R.length), (all || bitAt pv ((L ++ [x]).length + i)) = R[i].isSome := by
      intro i hi
      have := hp (i + 1) (by simp; omega)
      rw [List.getElem_cons_succ] at this
      rw [← this, List.length_append, List.length_singleton]; congr 2; omega
    have cell : (all || bitAtU pv L.length.toUSize) = (all || bitAt pv L.length) := by
      rcases hpv with h | h
      · simp [h]
      · rw [bitAtU_eq _ h, toUSize_toNat (by omega)]
    have ht2 := ht
    rw [eL, txt_append, txt_append, ByteArray.size_append, ByteArray.size_append] at ht2
    rw [plainStrs_succ, ite_eq_left ((ofN_lt (by omega) (by omega)).2 (by omega)), cell, hp0, usize_succ (by omega), eL]
    rw [eL] at ht
    cases x with
    | none =>
      rw [ite_eq_right (by simp)]
      have B := hB.step hn (by omega) (by omega) none (by rw [txt_none, ByteArray.append_empty]; exact hB.data)
      have := ih (L ++ [none]) p _ _ (by simp; omega) B ht hH hu hp'
      simpa [txt_append, txt_none] using this
    | some v =>
      rw [ite_eq_left (by rfl)]
      rw [somes_some, encVs_cons] at hH
      rw [txt_one] at ht2
      have hle := hH.left.left.len hb
      have hv := hH.left.right
      have hr := hH.right
      have zH := hH.1
      simp only [size_le32, ByteArray.size_append] at hv hr zH
      have e1 : (v.size.toUInt32).toUSize = v.size.toUSize := by
        apply USize.toNat_inj.1; rw [UInt32.toNat_toUSize, toUSize_toNat (by omega)]; simp; omega
      have e4 : (4 : USize) = (4 : Nat).toUSize := rfl
      rw [hle, e1, e4, ofN_add (by omega), ofN_add (by omega), ofN_add (by omega)]
      have hbad : (false || (decide (v.size.toUSize > 0) && (gbu b (p + 4).toUSize) &&& 0xC0 == 0x80)) = false := by
        rw [Bool.false_or, gbu_eq _ hb, toUSize_toNat (by omega)]
        by_cases c : 0 < v.size
        · have := hv.2 0 c
          rw [Nat.add_zero] at this
          rw [this, utf8_first (hu v (by simp)) c, Bool.and_false]
        · rw [show v.size = 0 by omega]; rfl
      rw [hbad]
      have hf := hB.data.copyBytes (v := v) (src := b) (s := p + 4) hv.1 hb (by omega) (by omega) hv.2
      have B := hB.step hn (by omega) (by omega) (some v) (by rw [txt_one]; exact hf)
      have := ih (L ++ [some v]) (p + (4 + v.size)) _ _ (by simp; omega) B ht hr (fun x hx => hu x (by simp [hx])) hp'
      rw [txt_one] at this
      simpa only [txt_append, txt_one, ByteArray.size_append, List.length_append, List.length_singleton, Nat.add_assoc] using this

/-! ## Dicionário -/

/-- Um dicionário de `dn` textos, com `E` bytes. -/
structure Ents (doffs ddata : ByteArray) (dn E : Nat) : Prop where
  offs : OffsTo doffs dn dn E
  fit : E ≤ ddata.size
  dsize : ddata.size < USize.size
  len : E < 2 ^ 31
  small : dn * 8 + 8 < USize.size
  count : dn < 2 ^ 31

theorem Ents.ends {doffs ddata : ByteArray} {dn E i : Nat} (h : Ents doffs ddata dn E) (hi : i < dn) :
    offAt doffs i ≤ offAt doffs (i + 1) ∧ offAt doffs (i + 1) ≤ E ∧ (slice doffs ddata i).size = offAt doffs (i + 1) - offAt doffs i := by
  have h1 := h.offs.mono i (i + 1) (by omega) (by omega)
  have h2 := h.offs.mono (i + 1) dn (by omega) (Nat.le_refl _)
  have h3 := h.fit
  rw [h.offs.last] at h2
  exact ⟨h1, h2, by unfold slice; simp; omega⟩

/-- Os índices a partir do `k`-ésimo escolhem os textos `vs`. -/
def Picks (doffs ddata : ByteArray) (dn : Nat) (idx : ByteArray) (k : Nat) (vs : List ByteArray) : Prop :=
  ∀ j (h : j < vs.length), (rd32 idx (4 * (k + j))).toNat < dn ∧ slice doffs ddata (rd32 idx (4 * (k + j))).toNat = vs[j]

theorem Picks.tail {doffs ddata idx v : ByteArray} {dn k : Nat} {vs : List ByteArray} (h : Picks doffs ddata dn idx k (v :: vs)) :
    Picks doffs ddata dn idx (k + 1) vs := fun j hj => by
  have := h (j + 1) (by simp; omega)
  rw [List.getElem_cons_succ, show k + (j + 1) = k + 1 + j by omega] at this
  exact this

theorem dictStrTotal_eq {doffs ddata idx : ByteArray} {dn E : Nat} (hd : Ents doffs ddata dn E) : ∀ (vs : List ByteArray) (k tot : Nat),
    Picks doffs ddata dn idx k vs → (k + vs.length) * 4 < USize.size → tot + (joined vs).size < 2 ^ 63 →
    dictStrTotal doffs dn.toUInt64 idx k.toUSize tot.toUInt64 vs.length = .ok (tot + (joined vs).size) := by
  have hU := usize_big
  have hsm := hd.small
  have hct := hd.count
  intro vs
  induction vs with
  | nil => intro k tot _ _ h; simp only [List.length_nil, dictStrTotal, joined]; rw [show tot.toUInt64.toNat = tot by simp; omega]; rfl
  | cons v vs ih =>
    intro k tot hP hk ht
    obtain ⟨p1, p2⟩ := hP 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at p1 p2
    obtain ⟨e1, e2, e3⟩ := hd.ends p1
    rw [p2] at e3
    simp only [List.length_cons, joined, ByteArray.size_append] at hk ht ⊢
    have hl := hd.len
    unfold dictStrTotal
    dsimp only
    rw [rdu32_off (by omega)]
    generalize rd32 idx (4 * k) = ix at *
    have ei : ix.toUInt64.toUSize = ix.toNat.toUSize := by rw [← u32_usize _ (by omega)]; simp
    rw [ite_eq_left (by rw [UInt64.lt_iff_toNat_lt]; simp; omega), ei, usize_succ (by omega), usize_succ (by omega), rdu32_off (by omega), rdu32_off (by omega)]
    have ez : (tot.toUInt64 + (rd32 doffs (4 * (ix.toNat + 1)) - rd32 doffs (4 * ix.toNat)).toUInt64) = (tot + v.size).toUInt64 := by
      unfold offAt at e1 e2 e3
      apply UInt64.toNat_inj.1
      rw [UInt64.toNat_add, UInt32.toNat_toUInt64, UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.2 e1), ← e3]; simp
    rw [ez, ih _ _ hP.tail (by omega) (by omega), Nat.add_assoc]

theorem dictStrs_succ (doffs ddata idx valid : ByteArray) (all : Bool) (r k n o : USize) (offs data : ByteArray) (f : Nat) :
    dictStrs doffs ddata idx valid all r k n o offs data (f + 1) = if r < n then
      if (all || bitAtU valid r) = true then
        let ix := (rdu32 idx (k <<< 2)).toUSize
        let a := (rdu32 doffs (ix <<< 2)).toUSize
        let len := (rdu32 doffs ((ix + 1) <<< 2)).toUSize - a
        dictStrs doffs ddata idx valid all (r + 1) (k + 1) n (o + len)
          (wru32 offs ((r + 1) <<< 2) (o + len).toUInt32) (copyBytes ddata a data o len) f
      else dictStrs doffs ddata idx valid all (r + 1) k n o (wru32 offs ((r + 1) <<< 2) o.toUInt32) data f
    else (offs, data) := rfl

theorem dictStrs_read {doffs ddata idx pv : ByteArray} {all : Bool} {n T dn E : Nat} (hd : Ents doffs ddata dn E) (hn : n * 8 < USize.size) (hT : T < 2 ^ 31)
    (hpv : all = true ∨ pv.size < USize.size) :
    ∀ (R L : List (Option ByteArray)) (k : Nat) (offs data : ByteArray), L.length + R.length = n → Built n T L offs data →
      (txt (L ++ R)).size ≤ T → Picks doffs ddata dn idx k (somes R) → (k + (somes R).length) * 4 < USize.size →
      (∀ i (h : i < R.length), (all || bitAt pv (L.length + i)) = R[i].isSome) →
      ∃ o d, dictStrs doffs ddata idx pv all L.length.toUSize k.toUSize n.toUSize (txt L).size.toUSize offs data R.length = (o, d) ∧
        Built n T (L ++ R) o d := by
  have hU := usize_big
  have hsm := hd.small
  intro R
  induction R with
  | nil => intro L k offs data _ h _ _ _ _; exact ⟨_, _, rfl, by rw [List.append_nil]; exact h⟩
  | cons x R ih =>
    intro L k offs data hl hB ht hP hk hp
    simp only [List.length_cons] at hl ⊢
    have eL : L ++ x :: R = (L ++ [x]) ++ R := by simp
    have hp0 := hp 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at hp0
    have hp' : ∀ i (h : i < R.length), (all || bitAt pv ((L ++ [x]).length + i)) = R[i].isSome := by
      intro i hi
      have := hp (i + 1) (by simp; omega)
      rw [List.getElem_cons_succ] at this
      rw [← this, List.length_append, List.length_singleton]; congr 2; omega
    have cell : (all || bitAtU pv L.length.toUSize) = (all || bitAt pv L.length) := by
      rcases hpv with h | h
      · simp [h]
      · rw [bitAtU_eq _ h, toUSize_toNat (by omega)]
    have ht2 := ht
    rw [eL, txt_append, txt_append, ByteArray.size_append, ByteArray.size_append] at ht2
    rw [dictStrs_succ, ite_eq_left ((ofN_lt (by omega) (by omega)).2 (by omega)), cell, hp0, usize_succ (by omega), eL]
    rw [eL] at ht
    cases x with
    | none =>
      rw [ite_eq_right (by simp)]
      have B := hB.step hn (by omega) (by omega) none (by rw [txt_none, ByteArray.append_empty]; exact hB.data)
      have := ih (L ++ [none]) k _ _ (by simp; omega) B ht hP hk hp'
      simpa [txt_append, txt_none] using this
    | some v =>
      rw [ite_eq_left (by rfl)]
      rw [somes_some] at hP hk
      rw [txt_one] at ht2
      obtain ⟨p1, p2⟩ := hP 0 (by simp)
      simp only [Nat.add_zero, List.getElem_cons_zero] at p1 p2
      obtain ⟨e1, e2, e3⟩ := hd.ends p1
      have hl := hd.len
      have hfit := hd.fit
      have hds := hd.dsize
      simp only [List.length_cons] at hk
      dsimp only
      rw [rdu32_off (by omega)]
      have hv : ∀ j < v.size, gb ddata (offAt doffs (rd32 idx (4 * k)).toNat + j) = gb v j := by
        intro j hj
        rw [← p2] at hj ⊢
        unfold slice; rw [gb_extract', ite_eq_left (by omega)]
      rw [p2] at e3
      generalize rd32 idx (4 * k) = ix at *
      rw [u32_usize ix (by omega), usize_succ (r := ix.toNat) (by omega), usize_succ (r := k) (by omega), rdu32_off (by omega), rdu32_off (by omega),
        u32_usize _ (Nat.lt_of_lt_of_le (UInt32.toNat_lt _) hU), u32_usize _ (Nat.lt_of_lt_of_le (UInt32.toNat_lt _) hU)]
      change ∃ o d, dictStrs doffs ddata idx pv all _ _ _ ((txt L).size.toUSize + ((offAt doffs (ix.toNat + 1)).toUSize - (offAt doffs ix.toNat).toUSize))
        (wru32 offs _ ((txt L).size.toUSize + ((offAt doffs (ix.toNat + 1)).toUSize - (offAt doffs ix.toNat).toUSize)).toUInt32)
        (copyBytes ddata (offAt doffs ix.toNat).toUSize data (txt L).size.toUSize ((offAt doffs (ix.toNat + 1)).toUSize - (offAt doffs ix.toNat).toUSize)) _ = _ ∧ _
      rw [usize_sub e1 (by omega), ← e3, ofN_add (by omega)]
      have hf := hB.data.copyBytes (v := v) (src := ddata) (s := offAt doffs ix.toNat) (by omega) hds (by omega) (by omega) hv
      have B := hB.step hn (by omega) (by omega) (some v) (by rw [txt_one]; exact hf)
      have := ih (L ++ [some v]) (k + 1) _ _ (by simp; omega) B ht hP.tail (by omega) hp'
      rw [txt_one] at this
      simpa only [txt_append, txt_one, ByteArray.size_append, List.length_append, List.length_singleton, Nat.add_assoc] using this

end Tabulean.Parquet
