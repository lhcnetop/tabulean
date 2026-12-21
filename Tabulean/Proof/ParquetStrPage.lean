import Tabulean.Proof.ParquetStrRead

/-! # Textos: uma página vira um fragmento com as suas linhas

`decodeStr_plain` e `decodeStr_dict`: uma página PLAIN ou de índices com as linhas `R` é lida como um fragmento cujas linhas
são as de `R`. -/

namespace Tabulean.Parquet
open Tabulean.IO Tabulean.Thrift
open IO.K IO.Snappy

/-- O texto de um trecho de bytes. -/
def strOf (v : ByteArray) : String := Utf8.decode v 0 v.size

theorem slice_str {offs data : ByteArray} {i : Nat} (h1 : offAt offs i ≤ offAt offs (i + 1)) (h2 : offAt offs (i + 1) ≤ data.size) :
    strOf (slice offs data i) = Utf8.decode data (offAt offs i) (offAt offs (i + 1)) := by
  have hz : (slice offs data i).size = offAt offs (i + 1) - offAt offs i := by unfold slice; simp; omega
  have := decode_shift (a := slice offs data i) (b := data) (s := 0) (d := offAt offs i) (len := (slice offs data i).size) (by omega) (by omega) (by
    intro k hk; rw [Nat.zero_add]; unfold slice; rw [gb_extract', ite_eq_left (by omega)])
  unfold strOf
  rw [Nat.zero_add] at this
  rw [this, show offAt offs i + (slice offs data i).size = offAt offs (i + 1) by omega]

/-- As linhas de um fragmento montado. -/
theorem built_rows {R : List (Option ByteArray)} {o d valid : ByteArray} {nulls : Nat} (h : Built R.length (txt R).size R o d)
    (hv : ∀ i (h : i < R.length), (nulls == 0 || bitAt valid i) = R[i].isSome) :
    fragRows { nv := R.length, vals := d, offs := o, valid, nulls } = R.map (Option.map strOf) ∧
      flen { nv := R.length, vals := d, offs := o, valid, nulls } = (txt R).size := by
  have hd := h.data.done rfl
  subst hd
  refine ⟨?_, ?_⟩
  · apply List.ext_getElem
    · simp [fragRows]
    · intro i h1 h2
      simp only [fragRows, List.length_map, List.length_range] at h1
      simp only [fragRows, List.getElem_map, List.getElem_range, fragGet]
      have hi := hv i h1
      have o1 := h.offs i (by omega)
      have o2 := h.offs (i + 1) (by omega)
      rw [List.take_succ_eq_append_getElem h1, txt_append, ByteArray.size_append] at o2
      cases hr : R[i] with
      | none =>
        rw [hr] at hi
        simp only [Option.isSome_none, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hi
        rw [ite_eq_right (by simp [hi])]; rfl
      | some v =>
        rw [hr] at hi
        simp only [Option.isSome_some, Bool.or_eq_true, beq_iff_eq] at hi
        rw [ite_eq_left hi, o1, o2, hr, txt_one]
        simp only [Option.map_some, Option.some.injEq]
        have eR : txt R = txt (R.take i) ++ (v ++ txt (R.drop (i + 1))) := by
          conv => lhs; rw [← List.take_append_drop i R, List.drop_eq_getElem_cons h1, hr]
          rw [txt_append]; rfl
        have hz := congrArg ByteArray.size eR
        simp only [ByteArray.size_append] at hz
        have := decode_shift (a := txt R) (b := v) (s := (txt (R.take i)).size) (d := 0) (len := v.size) (by omega) (by omega) (by
          intro k hk
          rw [eR, gb_append, ite_eq_right (by omega), gb_append, Nat.add_sub_cancel_left, ite_eq_left hk, Nat.zero_add])
        rw [this, Nat.zero_add]; rfl
  · show offAt o R.length = _
    rw [h.offs _ (Nat.le_refl _), List.take_length]

/-- Os níveis de uma página de `R.length` linhas: `pv` e `pres` dizem quais têm texto. -/
structure LevelsOf (R : List (Option ByteArray)) (pv : ByteArray) (pres : Nat) : Prop where
  eq : pres = (somes R).length
  full : pres = R.length → ∀ i (h : i < R.length), R[i].isSome = true
  bits : pres ≠ R.length → pv.size < USize.size ∧ ∀ i (h : i < R.length), bitAt pv i = R[i].isSome

theorem somes_len (R : List (Option ByteArray)) : (somes R).length ≤ R.length := List.length_filterMap_le ..

theorem LevelsOf.cells {R : List (Option ByteArray)} {pv : ByteArray} {pres : Nat} (h : LevelsOf R pv pres) :
    let all := R.length - pres == 0
    let v := if all then ByteArray.empty else pv
    (all = true ∨ v.size < USize.size) ∧ ∀ i (h : i < R.length), (all || bitAt v i) = R[i].isSome := by
  have hl := somes_len R
  have hp := h.eq
  by_cases c : pres = R.length
  · have e : (R.length - pres == 0) = true := by simp; omega
    simp only [e, ↓reduceIte, Bool.true_or]
    exact ⟨.inl trivial, fun i hi => (h.full c i hi).symm⟩
  · have e : (R.length - pres == 0) = false := by simp; omega
    simp only [e, Bool.false_eq_true, ↓reduceIte, Bool.false_or]
    exact ⟨.inr (h.bits c).1, (h.bits c).2⟩

theorem checkStrCount_eq {n : Nat} (h1 : n < 2 ^ 31) (h2 : n * 8 < USize.size) : checkStrCount n = .ok () := by
  unfold checkStrCount; rw [ite_eq_right (by omega)]
theorem checkStrTotal_eq {n : Nat} (h1 : n < 2 ^ 31) : checkStrTotal n = .ok () := by
  unfold checkStrTotal; rw [ite_eq_right (by omega)]

theorem checkStrRange_eq {b : ByteArray} {s e : Nat} (h1 : s ≤ e) (h2 : e ≤ b.size) (h3 : b.size < 2 ^ 62) (h4 : b.size < USize.size) :
    checkStrRange b s e = .ok () := ite_eq_left ⟨h1, h2, h3, h4⟩

theorem checkUtf8_eq {vs : List ByteArray} (h : ∀ v ∈ vs, v.IsValidUTF8) : checkUtf8 (joined vs) false = .ok () := by
  unfold checkUtf8
  rw [ByteArray.validateUTF8_eq_true_iff.2 (utf8_joined h)]; rfl

/-- O que a página `pg` guarda: as linhas `R`, com os valores `V` no buffer `pb`. -/
structure StrPage (R : List (Option ByteArray)) (V : ByteArray) (pg : Page) (pb : PageBuf) : Prop where
  nv : pg.nv = R.length
  count : R.length < 2 ^ 31
  small : R.length * 8 + 64 < USize.size
  len : (txt R).size < 2 ^ 31
  levels : ∃ pv pres, K.defLevels pb.lb pb.ls pb.le R.length = .ok (pv, pres) ∧ LevelsOf R pv pres
  vals : HasAt pb.vb pb.vs V
  ve : pb.ve = pb.vs + V.size
  vsize : pb.vb.size < USize.size
  vsize60 : pb.vb.size < 2 ^ 60

/-- O fragmento `f` tem as linhas `R`. -/
def FragIs (R : List (Option ByteArray)) (f : Frag) : Prop := fragRows f = R.map (Option.map strOf) ∧ flen f = (txt R).size

theorem page_of_raw {R : List (Option ByteArray)} {opt : Bool} {d : Option Dict} {pg : Page} {pb : PageBuf} {g : Frag}
    (h : decodeStrRaw opt d pg pb = .ok g) (hi : FragIs R g) : ∃ f, decodeStrPage opt d pg pb = .ok f ∧ FragIs R f := by
  obtain ⟨c, e⟩ := decodeStrPage_of h
  exact ⟨_, e, hi⟩

theorem size_mem_joined : ∀ {vs : List ByteArray} {v : ByteArray}, v ∈ vs → v.size ≤ (joined vs).size
  | x :: vs, v, h => by
    simp only [joined, ByteArray.size_append]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := size_mem_joined h; omega

theorem decodeStr_plain {R : List (Option ByteArray)} {pg : Page} {pb : PageBuf} {d : Option Dict} (h : StrPage R (encVs (somes R)) pg pb)
    (he : pg.enc = 0) (hu : ∀ v ∈ somes R, v.IsValidUTF8) : ∃ f, decodeStrPage true d pg pb = .ok f ∧ FragIs R f := by
  obtain ⟨h1, h2, h3, h4, ⟨pv, pres, l1, l2⟩, h6, h7, h8, h9⟩ := h
  have hU := usize_big
  have hl := somes_len R
  have hz := size_encVs (somes R)
  have hH := h6.1
  change (joined (somes R)).size < 2 ^ 31 at h4
  obtain ⟨c1, c2⟩ := l2.cells
  have hp := l2.eq
  have hT := plainStrTotal_eq (b := pb.vb) (stop := pb.ve) h8 (by omega) (somes R) pb.vs 0 h6 (by omega) (by omega) (fun v hv => by
    have := size_mem_joined hv
    omega)
  obtain ⟨o, d, r1, r2⟩ := plainStrs_read (b := pb.vb) (T := (joined (somes R)).size) (n := R.length) h8 (by omega) h4 c1 R [] pb.vs _ _ (by simp) (.start _ _)
    (Nat.le_refl _) h6 hu (by simpa using c2)
  have hd := r2.data.done rfl
  rw [List.nil_append] at r2 hd
  refine page_of_raw ?_ (built_rows (valid := if (R.length - pres == 0) = true then ByteArray.empty else pv) (nulls := R.length - pres) r2 c2)
  rw [decodeStrRaw_eq, h1, checkStrCount_eq h2 (by omega)]
  simp only [pageLevels, ↓reduceIte, l1, bind, Except.bind, strTail, he, h1, hp, checkStrRange_eq (b := pb.vb) (s := pb.vs) (e := pb.ve) (by omega) (by omega) (by omega) h8]
  rw [← hp, show (0 : UInt64) = (0 : Nat).toUInt64 from rfl, hp, hT, Nat.zero_add]
  simp only [checkStrTotal_eq h4]
  rw [← hp]
  have r1' : plainStrs pb.vb (if (R.length - pres == 0) = true then ByteArray.empty else pv) (R.length - pres == 0) pb.vs.toUSize 0 R.length.toUSize 0
    (ByteArray.replicate (4 * (R.length + 1)) 0) (ByteArray.replicate (joined (somes R)).size 0) false R.length = (o, d, false) := r1
  rw [r1', hd]
  dsimp only
  unfold txt
  rw [checkUtf8_eq hu]; rfl

theorem decodeStr_dict {R : List (Option ByteArray)} {V : ByteArray} {pg : Page} {pb : PageBuf} {d : Dict} (h : StrPage R V pg pb)
    (he : pg.enc = 8) {E : Nat} (hd : Ents d.offs d.vals d.n E) {bw : Nat} (hbw : bw ≤ 32) (hV : 0 < V.size) (hb : gb V 0 = bw.toUInt8) {X : Nat → Nat}
    (hR : Runs V bw X (somes R).length 1 V.size) (hX : ∀ j < (somes R).length, X j < 2 ^ bw)
    (hP : ∀ j (h : j < (somes R).length), X j < d.n ∧ slice d.offs d.vals (X j) = (somes R)[j]) :
    ∃ f, decodeStrPage true (some d) pg pb = .ok f ∧ FragIs R f := by
  obtain ⟨h1, h2, h3, h4, ⟨pv, pres, l1, l2⟩, h6, h7, h8, h9⟩ := h
  have hU := usize_big
  have hl := somes_len R
  have hH := h6.1
  change (joined (somes R)).size < 2 ^ 31 at h4
  have hct := hd.count
  obtain ⟨c1, c2⟩ := l2.cells
  have hp := l2.eq
  have hb' : (gb pb.vb pb.vs).toNat = bw := by
    have := h6.2 0 hV
    rw [Nat.add_zero] at this
    rw [this, hb]; simp; omega
  have hR' := hR.shift (b' := pb.vb) (d := pb.vs) (fun x _ hx => by rw [Nat.add_comm]; exact h6.2 x hx)
  obtain ⟨idx, i1, i2, i3⟩ := indices_runs hbw (by omega) h8 h9 hR' hX (by omega) (by omega)
  rw [Nat.add_comm 1 pb.vs, Nat.add_comm V.size, ← h7] at i1
  have hPk : Picks d.offs d.vals d.n idx 0 (somes R) := fun j hj => by
    rw [Nat.zero_add, rd32_of_byt (x := X j) (by have := (hP j hj).1; omega) (i3 j hj)]
    exact hP j hj
  have hT := dictStrTotal_eq hd (somes R) 0 0 hPk (by omega) (by omega)
  obtain ⟨o, da, r1, r2⟩ := dictStrs_read (T := (joined (somes R)).size) (n := R.length) hd (by omega) h4 c1 R [] 0 _ _ (by simp) (.start _ _)
    (Nat.le_refl _) hPk (by omega) (by simpa using c2)
  rw [List.nil_append] at r2
  refine page_of_raw ?_ (built_rows (valid := if (R.length - pres == 0) = true then ByteArray.empty else pv) (nulls := R.length - pres) r2 c2)
  rw [decodeStrRaw_eq, h1, checkStrCount_eq h2 (by omega)]
  simp only [pageLevels, ↓reduceIte, l1, bind, Except.bind, strTail, he, h1, hb']
  rw [hp, i1]
  dsimp only
  rw [Nat.zero_add] at hT
  have hT' : dictStrTotal d.offs d.n.toUInt64 idx 0 0 (somes R).length = .ok (joined (somes R)).size := hT
  rw [hT']
  simp only [checkStrTotal_eq h4]
  rw [← hp]
  have r1' : dictStrs d.offs d.vals idx (if (R.length - pres == 0) = true then ByteArray.empty else pv) (R.length - pres == 0) 0 0 R.length.toUSize 0
    (ByteArray.replicate (4 * (R.length + 1)) 0) (ByteArray.replicate (joined (somes R)).size 0) R.length = (o, da) := r1
  rw [r1']; rfl

end Tabulean.Parquet
