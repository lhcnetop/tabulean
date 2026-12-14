import Tabulean.Proof.ParquetStrPage

/-! # O dicionário de textos que o escritor monta

`dictStr_spec`: quando `E.dictStr` devolve um dicionário, o índice de cada linha válida escolhe o texto da linha, e todo texto
do dicionário é o de alguma linha. Como no de largura fixa (`dictFixed_spec`), nada depende da qualidade do hash: a busca na
tabela para numa posição vazia ou na que tem os mesmos bytes. -/

namespace Tabulean.Parquet
open Tabulean.IO Tabulean.Thrift
open IO.K IO.Snappy

theorem eqBytes_spec {a b : ByteArray} (ha : a.size < USize.size) (hb : b.size < USize.size) : ∀ (f i j n : Nat),
    E.eqBytes a b i.toUSize j.toUSize n.toUSize f = true → n < f → i + n + 8 < USize.size → j + n + 8 < USize.size →
    ∀ k < n, gb a (i + k) = gb b (j + k) := by
  intro f
  induction f with
  | zero => intro i j n _ h; omega
  | succ f ih =>
    intro i j n h hf hi hj k hk
    have e8 : (8 : USize) = (8 : Nat).toUSize := rfl
    have e0 : (0 : USize) = (0 : Nat).toUSize := rfl
    unfold E.eqBytes at h
    rw [e8, e0] at h
    by_cases c : 8 ≤ n
    · rw [ite_eq_left ((usize_ge (by omega) (by omega)).2 c), ofN_add (by omega), ofN_add (by omega), usize_sub c (by omega), Bool.and_eq_true,
        beq_iff_eq, rdu64_eq, rdu64_eq, toUSize_toNat (by omega), toUSize_toNat (by omega)] at h
      by_cases ck : k < 8
      · rw [← rd64_byte a i k ck, ← rd64_byte b j k ck, h.1]
      · have := ih (i + 8) (j + 8) (n - 8) h.2 (by omega) (by omega) (by omega) (k - 8) (by omega)
        rwa [show i + 8 + (k - 8) = i + k by omega, show j + 8 + (k - 8) = j + k by omega] at this
    · rw [ite_eq_right (fun h => c ((usize_ge (by omega) (by omega)).1 h)), ite_eq_left ((ofN_lt (by omega) (by omega)).2 (show 0 < n by omega)),
        usize_succ (by omega), usize_succ (by omega), show (1 : USize) = (1 : Nat).toUSize from rfl, usize_sub (by omega) (by omega), Bool.and_eq_true,
        beq_iff_eq, gbu_eq _ ha, gbu_eq _ hb, toUSize_toNat (by omega), toUSize_toNat (by omega)] at h
      by_cases ck : k = 0
      · rw [ck]; exact h.1
      · have := ih (i + 1) (j + 1) (n - 1) h.2 (by omega) (by omega) (by omega) (k - 1) (by omega)
        rwa [show i + 1 + (k - 1) = i + k by omega, show j + 1 + (k - 1) = j + k by omega] at this

/-- O texto `j` do dicionário é `src[s, s + len)`? -/
def sameAs (doffs ddata src : ByteArray) (s len j : USize) : Bool :=
  E.sOff doffs (j + 1) - E.sOff doffs j == len && E.eqBytes ddata src (E.sOff doffs j) s len (len.toNat + 1)

theorem sprobe_spec {tab doffs ddata src : ByteArray} {s len : USize} {bits : Nat} (hb : 4 * 2 ^ bits < USize.size) {z : Nat} (hz : z < 2 ^ bits)
    (hfree : busy tab z = false) : ∀ (f h : Nat), h < 2 ^ bits → (z + 2 ^ bits - h) % 2 ^ bits < f →
    ∃ h' < 2 ^ bits, E.sprobe tab doffs ddata src s len (2 ^ bits - 1).toUSize h.toUSize f = h'.toUSize ∧
      (busy tab h' = true → sameAs doffs ddata src s len (rd32 tab (4 * h') - 1).toUSize = true) := by
  intro f
  induction f with
  | zero => intro h _ hd; omega
  | succ f ih =>
    intro h hh hd
    unfold E.sprobe
    rw [rdIdx _ (by omega)]
    dsimp only
    split
    · rename_i c
      refine ⟨h, hh, rfl, fun hb => ?_⟩
      simp only [beq_iff_eq] at c
      unfold busy at hb; rw [c] at hb; exact absurd hb (by decide)
    · rename_i c0
      split
      · rename_i c
        exact ⟨h, hh, rfl, fun _ => c⟩
      have hne : h ≠ z := by
        rintro rfl
        unfold busy at hfree
        apply c0; simp only [bne_eq_false_iff_eq] at hfree; rw [hfree]; rfl
      have e1 : (h.toUSize + 1) &&& (2 ^ bits - 1).toUSize = ((h + 1) % 2 ^ bits).toUSize := by
        rw [show (1 : USize) = (1 : Nat).toUSize from rfl, ofN_add (by omega)]
        apply USize.toNat_inj.1
        have := Nat.mod_lt (h + 1) (Nat.two_pow_pos bits)
        rw [USize.toNat_and, toUSize_toNat (by omega), toUSize_toNat (by omega), toUSize_toNat (by omega), Nat.and_two_pow_sub_one_eq_mod]
      rw [e1]
      refine ih _ (Nat.mod_lt _ (Nat.two_pow_pos _)) ?_
      generalize 2 ^ bits = N at *
      by_cases c1 : h + 1 = N
      · rw [c1, Nat.mod_self]
        by_cases c2 : z ≤ h
        · rw [show z + N - 0 = z + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hz]
          rw [show z + N - h = z + 1 by omega, Nat.mod_eq_of_lt (by omega)] at hd; omega
        · omega
      · rw [Nat.mod_eq_of_lt (a := h + 1) (by omega)]
        by_cases c2 : z < h
        · rw [Nat.mod_eq_of_lt (by omega)] at hd ⊢; omega
        · rw [show z + N - h = (z - h) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hd
          rw [show z + N - (h + 1) = (z - (h + 1)) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega

theorem slice_ext {o d o' d' : ByteArray} {i j : Nat} (h1 : offAt o i ≤ offAt o (i + 1)) (h2 : offAt o (i + 1) ≤ d.size) (h3 : offAt o' j ≤ offAt o' (j + 1))
    (h4 : offAt o' (j + 1) ≤ d'.size) (hz : offAt o (i + 1) - offAt o i = offAt o' (j + 1) - offAt o' j)
    (hb : ∀ k < offAt o (i + 1) - offAt o i, gb d (offAt o i + k) = gb d' (offAt o' j + k)) : slice o d i = slice o' d' j := by
  unfold slice
  apply ext_gb
  · simp; omega
  · intro k
    rw [gb_extract', gb_extract']
    by_cases c : offAt o i + k < offAt o (i + 1)
    · rw [ite_eq_left c, ite_eq_left (by omega)]; exact hb k (by omega)
    · rw [ite_eq_right c, ite_eq_right (by omega)]

/-! ## O laço -/

/-- Estado do laço depois dos textos `W`: `nd` distintos, com `dp` bytes. -/
structure SInv (N limit mb tot : Nat) (W : List ByteArray) (tab doffs ddata idx : ByteArray) (nd dp : Nat) : Prop where
  tsize : tab.size = 4 * N
  dsize : ddata.size = mb
  isize : idx.size = 4 * tot
  ndle : nd ≤ limit
  dple : dp ≤ mb
  load : cnt (busy tab) 0 N = nd
  ents : ∀ h < N, (rd32 tab (4 * h)).toNat ≤ nd
  offs : OffsTo doffs limit nd dp
  pick : Picks doffs ddata nd idx 0 W
  from_ : ∀ j < nd, slice doffs ddata j ∈ W

/-- O que se pede de um dicionário de textos: os índices escolhem os textos `W`, e só há textos de `W`. -/
structure SDictOK (W : List ByteArray) (limit mb : Nat) (d : E.SDictOut) : Prop where
  n : d.n ≤ limit
  ok : OffsOK d.offs d.data d.n
  zero : offAt d.offs 0 = 0
  last : offAt d.offs d.n = d.data.size
  bytes : d.data.size ≤ mb
  isize : d.idx.size = 4 * W.length
  pick : Picks d.offs d.data d.n d.idx 0 W
  from_ : ∀ j < d.n, slice d.offs d.data j ∈ W

theorem sdictGo_succ (offs data : ByteArray) (valid : Option ByteArray) (bits : UInt64) (mask limit maxBytes : USize)
    (tab doffs ddata idx : ByteArray) (nd dpos o r b : USize) (f : Nat) :
    E.sdictGo offs data valid bits mask limit maxBytes tab doffs ddata idx nd dpos o r b (f + 1) =
      if r ≥ b then some { offs := doffs.extract 0 ((nd + 1) * 4).toNat, data := ddata.extract 0 dpos.toNat, n := nd.toNat, idx } else
      if (!okU valid r) = true then E.sdictGo offs data valid bits mask limit maxBytes tab doffs ddata idx nd dpos o (r + 1) b f else
      let s := E.sOff offs r
      let len := E.sOff offs (r + 1) - s
      let h := E.sprobe tab doffs ddata data s len mask (E.hashU (E.hashBytes data s (s + len) (len.toUInt64 * 0x100000001B3) (len.toNat / 8 + 2)) bits) (mask.toNat + 1)
      if (rdu32 tab (h <<< 2) != 0) = true then
        E.sdictGo offs data valid bits mask limit maxBytes tab doffs ddata (wru32 idx (o <<< 2) (rdu32 tab (h <<< 2) - 1)) nd dpos (o + 1) (r + 1) b f
      else if (decide (nd ≥ limit) || decide (dpos + len > maxBytes)) = true then none
      else
        E.sdictGo offs data valid bits mask limit maxBytes (wru32 tab (h <<< 2) (nd + 1).toUInt32) (wru32 doffs ((nd + 1) <<< 2) (dpos + len).toUInt32)
          (data.copySlice s.toNat ddata dpos.toNat len.toNat false) (wru32 idx (o <<< 2) nd.toUInt32) (nd + 1) (dpos + len) (o + 1) (r + 1) b f := rfl

theorem offAt_extract {b : ByteArray} {m i : Nat} (h : 4 * i + 4 ≤ m) : offAt (b.extract 0 m) i = offAt b i := by
  unfold offAt; exact congrArg _ (rd32_congr fun k hk => gb_extract (by omega))

/-- O fim do laço. -/
theorem SInv.done {N limit mb : Nat} {W : List ByteArray} {tab doffs ddata idx : ByteArray} {nd dp : Nat} (h : SInv N limit mb W.length W tab doffs ddata idx nd dp)
    (hl : limit ≤ 2 ^ 26) (hm : mb ≤ 2 ^ 28) : SDictOK W limit mb { offs := doffs.extract 0 ((nd + 1) * 4), data := ddata.extract 0 dp, n := nd, idx } := by
  have hU := usize_big
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have hz := h8.size
  have eo : ∀ i ≤ nd, offAt (doffs.extract 0 ((nd + 1) * 4)) i = offAt doffs i := fun i hi => offAt_extract (by omega)
  have dz : (ddata.extract 0 dp).size = dp := by simp; omega
  have hmn := fun i (hi : i < nd) => h8.mono i (i + 1) (by omega) (by omega)
  have hle := fun i (hi : i < nd) => h8.mono (i + 1) nd (by omega) (Nat.le_refl _)
  rw [h8.last] at hle
  have es : ∀ j < nd, slice (doffs.extract 0 ((nd + 1) * 4)) (ddata.extract 0 dp) j = slice doffs ddata j := by
    intro j hj
    have := hmn j hj
    have := hle j hj
    refine slice_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> (try simp only [eo j (by omega), eo (j + 1) (by omega), dz]) <;> first | omega | skip
    intro k hk; exact gb_extract (by omega)
  refine ⟨h4, ⟨by simp; omega, fun i hi => by dsimp only at hi ⊢; rw [eo i (by omega), eo (i + 1) (by omega)]; exact hmn i hi, ?_, by rw [dz]; omega, ?_, by dsimp only; omega⟩,
    ?_, ?_, by rw [dz]; exact h5, h3, fun j hj => ?_, fun j hj => ?_⟩
  · dsimp only; rw [eo nd (Nat.le_refl _), h8.last, dz]; exact Nat.le_refl _
  · dsimp only; rw [eo nd (Nat.le_refl _), h8.last]; omega
  · dsimp only; rw [eo 0 (by omega), h8.zero]
  · dsimp only; rw [eo nd (Nat.le_refl _), h8.last, dz]
  · have := h9 j hj; dsimp only; exact ⟨this.1, by rw [es _ this.1]; exact this.2⟩
  · rw [es j hj]; exact h10 j hj

/-- Mais um índice. -/
theorem Picks.push {doffs ddata doffs' ddata' idx : ByteArray} {nd nd' : Nat} {W : List ByteArray} {v : ByteArray} {x : UInt32} (h : Picks doffs ddata nd idx 0 W)
    (hn : nd ≤ nd') (hs : ∀ j < nd, slice doffs' ddata' j = slice doffs ddata j) (hx : x.toNat < nd') (hv : slice doffs' ddata' x.toNat = v)
    (hi : 4 * W.length + 4 ≤ idx.size) (hu : idx.size < USize.size) : Picks doffs' ddata' nd' (wru32 idx (W.length.toUSize <<< 2) x) 0 (W ++ [v]) := by
  intro j hj
  simp only [List.length_append, List.length_singleton] at hj
  rw [wrIdx _ _ hi hu, rd32_wr32 _ _ _ _ hi hu, Nat.zero_add]
  by_cases c : j < W.length
  · rw [ite_eq_right (by omega), List.getElem_append_left c]
    have := h j c
    rw [Nat.zero_add] at this
    exact ⟨by omega, by rw [hs _ this.1]; exact this.2⟩
  · obtain rfl : j = W.length := by omega
    rw [ite_eq_left rfl, List.getElem_append_right (by omega)]
    simpa using ⟨hx, hv⟩

theorem toU32_toNat {n : Nat} (hn : n < 2 ^ 32) : n.toUSize.toUInt32.toNat = n := by
  have hU := usize_big
  rw [USize.toNat_toUInt32, toUSize_toNat (by omega)]; exact Nat.mod_eq_of_lt hn

theorem sameAs_slice {doffs ddata offs data : ByteArray} {j r : Nat} (hj : offAt doffs j ≤ offAt doffs (j + 1)) (hj2 : offAt doffs (j + 1) ≤ ddata.size)
    (hr : offAt offs r ≤ offAt offs (r + 1)) (hr2 : offAt offs (r + 1) ≤ data.size) (hd : ddata.size + 8 < USize.size) (hs : data.size < USize.size)
    (hs31 : offAt offs (r + 1) < 2 ^ 31) (hju : j * 8 + 16 < USize.size)
    (h : sameAs doffs ddata data (offAt offs r).toUSize (slice offs data r).size.toUSize j.toUSize = true) : slice doffs ddata j = slice offs data r := by
  have hU := usize_big
  have hz : (slice offs data r).size = offAt offs (r + 1) - offAt offs r := by unfold slice; simp; omega
  rw [hz] at h
  unfold sameAs at h
  rw [usize_succ (by omega), sOff_eq (by omega), sOff_eq (by omega), usize_sub hj (by omega), Bool.and_eq_true, beq_iff_eq, toUSize_toNat (by omega)] at h
  have e := congrArg USize.toNat h.1
  rw [toUSize_toNat (by omega), toUSize_toNat (by omega)] at e
  exact slice_ext hj hj2 hr hr2 e fun k hk => eqBytes_spec (by omega) hs _ _ _ _ h.2 (by omega) (by omega) (by omega) k (by omega)

theorem sdictGo_spec {valid : Option ByteArray} {offs data : ByteArray} {n b limit bits mb : Nat} {A : List ByteArray} (h : OffsOK offs data n)
    (hv : ∀ bm ∈ valid, bm.size < USize.size) (hb : b ≤ n) (h0 : 0 < bits) (h31 : bits < 30) (hlim : limit < 2 ^ bits) (hl : limit ≤ 2 ^ 26) (hm : mb ≤ 2 ^ 28)
    (hA : A.length * 4 + 8 < USize.size) :
    ∀ (f r nd dp : Nat) (W : List ByteArray) (tab doffs ddata idx : ByteArray), r ≤ b → b - r < f → W ++ somes (vrows valid offs data r (b - r)) = A →
      SInv (2 ^ bits) limit mb A.length W tab doffs ddata idx nd dp → ∀ d,
      E.sdictGo offs data valid bits.toUInt64 (2 ^ bits - 1).toUSize limit.toUSize mb.toUSize tab doffs ddata idx nd.toUSize dp.toUSize W.length.toUSize
        r.toUSize b.toUSize f = some d → SDictOK A limit mb d := by
  have hU := usize_big
  have hn := h.small
  have hN : 2 ^ bits ≤ 2 ^ 29 := Nat.pow_le_pow_right (by omega) (by omega)
  intro f
  induction f with
  | zero => intro r nd dp W tab doffs ddata idx _ h; omega
  | succ f ih =>
    intro r nd dp W tab doffs ddata idx hrb hf hW I d hd
    obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10⟩ := id I
    rw [sdictGo_succ] at hd
    by_cases c1 : b ≤ r
    · rw [ite_eq_left ((usize_ge (by omega) (by omega)).2 c1)] at hd
      rw [show b - r = 0 by omega] at hW
      obtain rfl : W = A := by rw [← hW]; exact (List.append_nil W).symm
      have e : ((nd.toUSize + 1) * 4).toNat = (nd + 1) * 4 := by
        rw [usize_succ (by omega), show (4 : USize) = (4 : Nat).toUSize from rfl,
          usize_toNat_mul_lt _ _ (by rw [toUSize_toNat (by omega), toUSize_toNat (by omega)]; omega), toUSize_toNat (by omega), toUSize_toNat (by omega)]
      rw [e, toUSize_toNat (by omega), toUSize_toNat (by omega)] at hd
      obtain rfl := Option.some.inj hd
      exact I.done hl hm
    rw [ite_eq_right (fun h => c1 ((usize_ge (by omega) (by omega)).1 h)), ok_eq hv (by omega), usize_succ (show r + 1 < USize.size by omega)] at hd
    rw [show b - r = (b - (r + 1)) + 1 by omega, vrows_succ] at hW
    unfold vrow at hW
    cases hvr : vbit valid r with
    | false =>
      rw [hvr] at hd hW
      simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, somes_none] at hd hW
      exact ih (r + 1) nd dp W tab doffs ddata idx (by omega) (by omega) hW I d hd
    | true =>
      rw [hvr] at hd hW
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, somes_some] at hd hW
      have hz := h.size_slice (show r < n by omega)
      have r1 := h.mono r (by omega)
      have r2 := h.le n (Nat.le_refl _) (r + 1) (by omega)
      have r3 := h.fit
      have r4 := h.last
      have r5 := h.dsize
      have hWl : W.length < A.length := by rw [← hW]; simp
      rw [sOff_eq (by omega), sOff_eq (by omega), usize_sub r1 (by omega), ← hz] at hd
      obtain ⟨x, x1, x2⟩ := hash_lt (E.hashBytes data (offAt offs r).toUSize ((offAt offs r).toUSize + (slice offs data r).size.toUSize)
        ((slice offs data r).size.toUSize.toUInt64 * 0x100000001B3) ((slice offs data r).size.toUSize.toNat / 8 + 2)) h0 (by omega)
      obtain ⟨z, z1, z2⟩ := exists_free (p := busy tab) (n := 2 ^ bits) (by omega)
      obtain ⟨p, p1, p2, p3⟩ := sprobe_spec (doffs := doffs) (ddata := ddata) (src := data) (s := (offAt offs r).toUSize)
        (len := (slice offs data r).size.toUSize) (by omega) z1 z2 (2 ^ bits - 1 + 1) x x1 (by have := Nat.mod_lt (z + 2 ^ bits - x) (Nat.two_pow_pos bits); omega)
      rw [x2, toUSize_toNat (show 2 ^ bits - 1 < USize.size by omega), p2, rdIdx _ (by omega), usize_succ (show W.length + 1 < USize.size by omega)] at hd
      have hWW : (W ++ [slice offs data r]) ++ somes (vrows valid offs data (r + 1) (b - (r + 1))) = A := by rw [← hW]; simp
      have eL : W.length + 1 = (W ++ [slice offs data r]).length := by simp
      rw [eL] at hd
      have hmn := fun i (hi : i < nd) => i8.mono i (i + 1) (by omega) (by omega)
      have hle := fun i (hi : i < nd) => i8.mono (i + 1) nd (by omega) (Nat.le_refl _)
      rw [i8.last] at hle
      have hent := i7 p p1
      by_cases he : rd32 tab (4 * p) = 0
      · -- texto novo
        simp only [he, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hd
        rw [ofN_add (by omega)] at hd
        split at hd
        · cases hd
        rename_i hc
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hc
        have hc1 : ¬ limit ≤ nd := fun h => hc.1 ((usize_ge (by omega) (by omega)).2 h)
        have hc2 : ¬ mb < dp + (slice offs data r).size := fun h => hc.2 ((ofN_lt (by omega) (by omega)).2 h)
        rw [usize_succ (by omega), toUSize_toNat (by omega), toUSize_toNat (by omega), toUSize_toNat (by omega)] at hd
        have B := i8.step (len := (slice offs data r).size) (by omega) (by omega) (by omega)
        have oa := offAt_wr (b := doffs) (i := nd + 1) (v := dp + (slice offs data r).size) i8.size (by omega) (by omega) (by omega)
        have gc := fun j => gb_copySlice data ddata (offAt offs r) dp (slice offs data r).size j false (by omega) (by omega)
        have zc := size_copySlice data ddata (offAt offs r) dp (slice offs data r).size false (by omega) (by omega)
        generalize hdo : wru32 doffs ((nd + 1).toUSize <<< 2) (dp + (slice offs data r).size).toUSize.toUInt32 = doffs' at *
        generalize hdd : data.copySlice (offAt offs r) ddata dp (slice offs data r).size false = ddata' at *
        have old : ∀ j < nd, slice doffs' ddata' j = slice doffs ddata j := by
          intro j hj
          have q1 := hmn j hj
          have q2 := hle j hj
          have e1 := oa j
          have e2 := oa (j + 1)
          rw [ite_eq_right (by omega)] at e1 e2
          refine slice_ext (by omega) (by omega) (by omega) (by omega) (by omega) fun k hk => ?_
          rw [gc, ite_eq_right (by omega), e1]
        have new : slice doffs' ddata' nd = slice offs data r := by
          have e1 := oa nd
          have e2 := oa (nd + 1)
          rw [ite_eq_right (by omega), i8.last] at e1
          rw [ite_eq_left rfl] at e2
          refine slice_ext (by omega) (by omega) (by omega) (by omega) (by omega) fun k hk => ?_
          rw [gc, ite_eq_left (by omega), e1, Nat.add_sub_cancel_left]
        have rt : ∀ j, rd32 (wru32 tab (p.toUSize <<< 2) (nd + 1).toUSize.toUInt32) (4 * j) =
            if p = j then (nd + 1).toUSize.toUInt32 else rd32 tab (4 * j) := by
          intro j; rw [wrIdx _ _ (by omega) (by omega), rd32_wr32 _ _ _ _ (by omega) (by omega)]
        refine ih (r + 1) (nd + 1) _ _ _ _ _ _ (by omega) (by omega) hWW ⟨(size_wru32 ..).trans i1, by omega, (size_wru32 ..).trans i3, by omega, by omega, ?_,
          fun j hj => ?_, B, ?_, fun j hj => ?_⟩ d hd
        · rw [cnt_set (p := busy tab) (z := p) (by unfold busy; rw [he]; rfl) (by
            unfold busy; rw [rt, ite_eq_left rfl]
            simp only [bne_iff_ne, ne_eq]; intro h; have := congrArg UInt32.toNat h
            rw [toU32_toNat (by omega)] at this; simp at this) (fun j hj => by unfold busy; rw [rt, ite_eq_right (Ne.symm hj)]), i6, ite_eq_left p1]
        · rw [rt]; split
          · rw [toU32_toNat (by omega)]; exact Nat.le_refl _
          · exact Nat.le_succ_of_le (i7 j hj)
        · exact i9.push (by omega) old (by rw [toU32_toNat (by omega)]; omega) (by rw [toU32_toNat (by omega)]; exact new) (by omega) (by omega)
        · by_cases c : j < nd
          · rw [old j c]; exact List.mem_append_left _ (i10 j c)
          · obtain rfl : j = nd := by omega
            rw [new]; exact List.mem_append_right _ (by simp)
      · -- texto já visto
        have hbu : busy tab p = true := by unfold busy; simpa using he
        have hkey := p3 hbu
        have c2 : (rd32 tab (4 * p) != 0) = true := hbu
        rw [ite_eq_left c2] at hd
        have hpos : 0 < (rd32 tab (4 * p)).toNat := Nat.pos_of_ne_zero fun h => he (UInt32.toNat_inj.1 h)
        have em : (rd32 tab (4 * p) - 1).toNat = (rd32 tab (4 * p)).toNat - 1 := by
          rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le]; exact hpos)]; rfl
        rw [u32_usize _ (by omega)] at hkey
        have q1 := hmn (rd32 tab (4 * p) - 1).toNat (by omega)
        have q2 := hle (rd32 tab (4 * p) - 1).toNat (by omega)
        have hs := sameAs_slice q1 (by omega) r1 (by omega) (by omega) r5 (by omega) (by omega) hkey
        exact ih (r + 1) nd dp _ _ _ _ _ (by omega) (by omega) hWW ⟨i1, i2, (size_wru32 ..).trans i3, i4, i5, i6, i7, i8,
          i9.push (Nat.le_refl _) (fun _ _ => rfl) (by omega) hs (by omega) (by omega), fun j hj => List.mem_append_left _ (i10 j hj)⟩ d hd

/-- **O dicionário de textos guarda cada linha.** -/
theorem dictStr_spec {valid : Option ByteArray} {offs data : ByteArray} {n a b limit mb : Nat} (h : OffsOK offs data n)
    (hv : ∀ bm ∈ valid, bm.size < USize.size) (hab : a ≤ b) (hb : b ≤ n) (hl : limit ≤ 2 ^ 26) (hm : mb ≤ 2 ^ 28) {d : E.SDictOut}
    (hd : E.dictStr offs data valid a b (cnt (vbit valid) a (b - a)) limit mb = some d) :
    SDictOK (somes (vrows valid offs data a (b - a))) limit mb d := by
  have hU := usize_big
  have hn := h.small
  have hlen := length_somes valid offs data (b - a) a
  have hc := cnt_le (vbit valid) a (b - a)
  unfold E.dictStr at hd
  have h1 : 2 * limit + 1 < 2 ^ (Nat.log2 (2 * limit + 1) + 1) := Nat.lt_log2_self
  have h2 : Nat.log2 (2 * limit + 1) < 28 := (Nat.log2_lt (by omega)).2 (by omega)
  generalize hg : Nat.log2 (2 * limit + 1) + 1 = bits at h1 hd
  simp only [Nat.one_shiftLeft] at hd
  have z4 : ∀ j, rd32 (ByteArray.replicate (4 * 2 ^ bits) 0) (4 * j) = 0 := by
    intro j
    apply UInt32.toNat_inj.1
    rw [rd32_sum]; simp [gb_replicate]
  refine sdictGo_spec (bits := bits) h hv hb (by omega) (by omega) (by omega) hl hm (by omega) (b - a + 1) a 0 0 [] _ _ _ _ hab (by omega) (by simp)
    ⟨Buf.size_replicate _ _, Buf.size_replicate _ _, by rw [hlen]; exact Buf.size_replicate _ _, by omega, by omega, ?_,
      fun h _ => by rw [z4]; exact Nat.le_refl _, offsTo_zeros limit, fun j hj => by simp at hj, fun j hj => by omega⟩ d hd
  have : ∀ n, cnt (busy (ByteArray.replicate (4 * 2 ^ bits) 0)) 0 n = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [show cnt _ 0 (n + 1) = _ from cnt_succ _ (Nat.zero_le n)]; simp only [Nat.sub_zero, ih]; unfold busy; rw [z4]; rfl
  exact this _

end Tabulean.Parquet
