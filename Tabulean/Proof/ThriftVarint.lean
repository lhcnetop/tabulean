import Tabulean.Thrift

/-! # Ida e volta do varint e do zigzag (Thrift compact protocol)

Primeira peça do teorema de ida e volta do Parquet: o inteiro que `W.varint` escreve é o que
`Thrift.varint` lê, em qualquer posição de um arquivo, e a leitura para logo depois dele. -/

namespace Tabulean.Thrift

/-- Bytes de um varint com no máximo `k` bytes. -/
def venc : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, v => if v < 128 then [v.toUInt8] else ((v % 128) + 128).toUInt8 :: venc k (v / 128)

theorem push_append (o : ByteArray) (x : UInt8) (l : List UInt8) :
    o.push x ++ ByteArray.mk l.toArray = o ++ ByteArray.mk (x :: l).toArray := by
  apply ByteArray.ext
  simp [ByteArray.push, ByteArray.data_append]

theorem write_loop (k : Nat) : ∀ (s : Nat) (o : ByteArray) (v : Nat), v < 128 ^ k → 0 < k →
    (do
      let r ← forIn (m := Id) (List.range' s k 1) ((none : Option ByteArray), o, v) fun _ st =>
        if st.2.2 < 128 then pure (ForInStep.done (some (st.2.1.push st.2.2.toUInt8), st.2.1, st.2.2))
        else pure (ForInStep.yield (none, st.2.1.push ((st.2.2 % 128) + 128).toUInt8, st.2.2 / 128))
      match r.1 with
      | some x => pure x
      | none => pure r.2.1 : Id ByteArray).run = o ++ ByteArray.mk (venc k v).toArray := by
  induction k with
  | zero => intro _ _ _ _ h; omega
  | succ k ih =>
    intro s o v hv _
    rw [List.range'_succ, List.forIn_cons]
    by_cases h : v < 128
    · simp only [h, ite_true, venc, pure_bind]
      rw [← push_append]; apply ByteArray.ext; simp [ByteArray.data_append]
    · simp only [h, ite_false, venc, pure_bind]
      have hk : 0 < k := by
        rcases Nat.eq_zero_or_pos k with e | e
        · subst e; simp at hv; omega
        · exact e
      rw [ih (s + 1) _ (v / 128) (by rw [Nat.div_lt_iff_lt_mul (by omega)]; rwa [Nat.pow_succ] at hv) hk, push_append]

/-- O que o escritor grava. -/
theorem write_varint (out : ByteArray) (n : Nat) (h : n < 128 ^ 10) :
    W.varint out n = out ++ ByteArray.mk (venc 10 n).toArray := by
  have := write_loop 10 0 out n h (by omega)
  unfold W.varint
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, show ((10 - 0 + 1 - 1) / 1 : Nat) = 10 from rfl]
  rw [← this]
  congr 2
  funext r
  rcases r with ⟨_ | _, _⟩ <;> rfl

theorem low7 (x : Nat) (h : x < 128) :
    (x.toUInt8 &&& 0x7f).toNat = x ∧ (x.toUInt8 &&& 0x80 == 0) = true ∧
      ((x + 128).toUInt8 &&& 0x7f).toNat = x ∧ ((x + 128).toUInt8 &&& 0x80 == 0) = false := by
  have : ∀ x : Fin 128, (x.val.toUInt8 &&& 0x7f).toNat = x.val ∧ (x.val.toUInt8 &&& 0x80 == 0) = true ∧
      ((x.val + 128).toUInt8 &&& 0x7f).toNat = x.val ∧ ((x.val + 128).toUInt8 &&& 0x80 == 0) = false := by decide
  exact this ⟨x, h⟩

theorem glue (acc v sh : Nat) : (acc ||| (v % 128) <<< sh) ||| (v / 128) <<< (sh + 7) = acc ||| v <<< sh := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, show (128 : Nat) = 2 ^ 7 from rfl, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow]
  by_cases h1 : sh ≤ i
  · by_cases h2 : sh + 7 ≤ i
    · have e2 : i - (sh + 7) + 7 = i - sh := by omega
      simp [h1, h2, e2, show ¬ i - sh < 7 by omega]
    · simp [h1, h2, show i - sh < 7 by omega]
  · simp [h1, show ¬ sh + 7 ≤ i by omega]

theorem byte_run (b : ByteArray) (p : Nat) (x : UInt8) (h : b[p]? = some x) :
    byte.run ⟨b, p⟩ = .ok (x, ⟨b, p + 1⟩) := by
  have hp : p < b.size := by
    apply Classical.byContradiction; intro hn
    rw [getElem?_neg b p hn] at h; cases h
  rw [getElem?_pos b p hp] at h
  have h := Option.some.inj h
  unfold byte
  simp [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, hp, set, StateT.set, pure,
    StateT.pure, Except.bind, Except.pure, h]

theorem read_loop (b : ByteArray) (k : Nat) : ∀ (s p acc sh v : Nat), v < 128 ^ k → 0 < k →
    (∀ i (h : i < (venc k v).length), b[p + i]? = some (venc k v)[i]) →
    (do
      let r ← forIn (m := P) (List.range' s k 1) ((none : Option Nat), acc, sh) fun _ st => do
        let x ← byte
        if (x &&& 0x80 == 0) = true then
          pure (ForInStep.done (some (st.2.1 ||| (x &&& 0x7f).toNat <<< st.2.2), st.2.1 ||| (x &&& 0x7f).toNat <<< st.2.2, st.2.2))
        else pure (ForInStep.yield (none, st.2.1 ||| (x &&& 0x7f).toNat <<< st.2.2, st.2.2 + 7))
      match r.1 with
      | some x => pure x
      | none => throw "thrift: varint longo demais" : P Nat).run ⟨b, p⟩ =
      .ok (acc ||| v <<< sh, ⟨b, p + (venc k v).length⟩) := by
  induction k with
  | zero => intro _ _ _ _ _ _ h; omega
  | succ k ih =>
    intro s p acc sh v hv _ hb
    rw [List.range'_succ, List.forIn_cons]
    by_cases h : v < 128
    · have hx := byte_run b p v.toUInt8 (by have := hb 0 (by simp [venc, h]); simpa [venc, h] using this)
      obtain ⟨l1, l2, _, _⟩ := low7 v h
      simp only [bind_assoc, StateT.run_bind, hx]
      simp [bind, Except.bind, l1, l2, pure, Except.pure, venc, h, StateT.run, StateT.pure]
    · have hx := byte_run b p ((v % 128) + 128).toUInt8 (by
        have := hb 0 (by simp [venc, h]); simpa [venc, h] using this)
      obtain ⟨_, _, l3, l4⟩ := low7 (v % 128) (Nat.mod_lt _ (by omega))
      have hk : 0 < k := by
        rcases Nat.eq_zero_or_pos k with e | e
        · subst e; simp at hv; omega
        · exact e
      have I := ih (s + 1) (p + 1) (acc ||| (v % 128) <<< sh) (sh + 7) (v / 128)
        (by rw [Nat.div_lt_iff_lt_mul (by omega)]; rwa [Nat.pow_succ] at hv) hk (by
          intro i hi
          have := hb (i + 1) (by simp [venc, h]; exact hi)
          simp only [venc, h, ite_false, List.getElem_cons_succ] at this
          rw [← this]; congr 1; omega)
      rw [glue] at I
      simp only [bind_assoc, StateT.run_bind, hx]
      simp only [bind, Except.bind, l3, l4, Bool.false_eq_true, ite_false]
      simp only [bind] at I
      simp only [venc, h, ite_false, List.length_cons]
      rw [show p + ((venc k (v / 128)).length + 1) = p + 1 + (venc k (v / 128)).length by omega]
      exact I

theorem getElem?_mid (pre mid suf : ByteArray) (i : Nat) (h : i < mid.size) :
    (pre ++ mid ++ suf)[pre.size + i]? = some mid[i] := by
  have h1 : pre.size + i < (pre ++ mid ++ suf).size := by simp only [ByteArray.size_append]; omega
  rw [getElem?_pos (pre ++ mid ++ suf) (pre.size + i) h1]
  congr 1
  rw [ByteArray.getElem_append_left (by simp only [ByteArray.size_append]; omega),
    ByteArray.getElem_append_right (by omega)]
  congr 1; omega

/-- **Ida e volta do varint**, no meio de um arquivo qualquer. -/
theorem varint_roundtrip (pre suf : ByteArray) (n : Nat) (h : n < 128 ^ 10) :
    varint.run ⟨W.varint pre n ++ suf, pre.size⟩ = .ok (n, ⟨W.varint pre n ++ suf, (W.varint pre n).size⟩) := by
  rw [write_varint pre n h]
  have := read_loop (pre ++ ByteArray.mk (venc 10 n).toArray ++ suf) 10 0 pre.size 0 0 n h (by omega) (by
    intro i hi
    have := getElem?_mid pre (ByteArray.mk (venc 10 n).toArray) suf i (by simpa [ByteArray.size] using hi)
    rw [this]; rfl)
  simp only [Nat.zero_or, Nat.shiftLeft_zero] at this
  unfold varint
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, show ((10 - 0 + 1 - 1) / 1 : Nat) = 10 from rfl]
  rw [show (pre ++ ByteArray.mk (venc 10 n).toArray).size = pre.size + (venc 10 n).length by
    rw [ByteArray.size_append]; rfl]
  rw [← this]
  congr 2
  funext r
  rcases r with ⟨_ | _, _⟩ <;> rfl

/-- **Ida e volta do zigzag.** -/
theorem zigzag_roundtrip (v : Int) : zigzag (W.zigzag v) = v := by
  unfold zigzag W.zigzag
  by_cases h : v ≥ 0
  · simp only [h, ite_true]
    have : 2 * v.toNat % 2 = 0 := by omega
    simp only [this]; simp; omega
  · simp only [h, ite_false]
    have : (2 * (-v).toNat - 1) % 2 = 1 := by omega
    simp only [this]; simp; omega

end Tabulean.Thrift
