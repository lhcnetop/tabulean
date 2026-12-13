/-! # Ida e volta de `Float` pelos bits

Os kernels guardam somas `Float` em `ByteArray` (`toBits`) e as leem de volta (`ofBits`). No
modelo lógico do Lean (`Float.Model`), `ofBits` canoniza `NaN`, e o modelo só contém padrões
válidos (com `NaN` canônico). Daí `Float.ofBits (Float.toBits x) = x`, provado aqui a partir
de `pack (unpack b) = b` para padrões válidos de qualquer formato. -/

namespace Tabulean.FloatBits
open Float.Model Float.Model.UnpackedFloat

theorem sign_toBitVec_ofBitVec (v : BitVec 1) : (Sign.ofBitVec v).toBitVec = v := by
  unfold Sign.ofBitVec
  split
  · rename_i h; simp [Sign.toBitVec, h]
  · rename_i h
    simp only [Sign.toBitVec]
    apply BitVec.eq_of_toNat_eq
    have h1 : v.toNat < 2 := v.isLt
    have h2 : v.toNat ≠ 0 := fun h' => h (BitVec.eq_of_toNat_eq (by simpa using h'))
    simp; omega

theorem recon {spec : Format} (b : BitVec spec.numBits) :
    packComponents spec (Sign.ofBitVec (unpackSign b)) (unpackExponent b) (unpackMantissa b) = b := by
  rw [packComponents, sign_toBitVec_ofBitVec]
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [BitVec.getLsbD_append, unpackSign, unpackExponent, unpackMantissa, BitVec.getLsbD_extractLsb']
  by_cases h1 : i < spec.mantissaBitsWithoutImplicit
  · simp [h1]
  · by_cases h2 : i - spec.mantissaBitsWithoutImplicit < spec.exponentBits
    · simp [h1, h2]; intro _; congr 1; omega
    · simp only [h1, h2, decide_false, Bool.false_and, ite_false]
      by_cases h3 : i - spec.mantissaBitsWithoutImplicit - spec.exponentBits < 1
      · simp [h3]; intro _; congr 1; omega
      · have : spec.numBits ≤ i := by simp [Format.numBits]; omega
        simp [h3, BitVec.getLsbD_of_ge b i this]

theorem pack_unpack {spec : Format} (b : BitVec spec.numBits) (hv : spec.Valid b) :
    UnpackedFloat.pack spec (UnpackedFloat.unpack spec b) = b := by
  have hmw := spec.hm
  have heb := spec.he
  have hmLt : (unpackMantissa b).toNat < 2 ^ spec.mantissaBitsWithoutImplicit := (unpackMantissa b).isLt
  have heLt : (unpackExponent b).toNat < 2 ^ spec.exponentBits := (unpackExponent b).isLt
  have e1 : ∀ x a c : Int, x - (a + c) + a + c = x := by intros; omega
  have e2 : ∀ x a c : Int, x - (a + c) + 1 + a + c = x + 1 := by intros; omega
  unfold UnpackedFloat.unpack
  simp only
  by_cases he : unpackExponent b = -1#_
  · by_cases hm : unpackMantissa b = 0#_
    · simp only [he, hm, ite_true, UnpackedFloat.pack, packedInfinity]
      conv => rhs; rw [← recon b]
      rw [he, hm]; rfl
    · simp only [he, hm, ite_true, ite_false, UnpackedFloat.pack]
      exact (hv.eq_packedNaN he hm).symm
  · by_cases hz : unpackExponent b = 0#_
    · by_cases hm : unpackMantissa b = 0#_
      · simp only [he, ite_false]; simp only [hz, ite_true, hm, ↓reduceDIte]
        simp only [UnpackedFloat.pack, packedZero]
        conv => rhs; rw [← recon b]
        rw [hz, hm]; rfl
      · simp only [he, ite_false]; simp only [hz, ite_true, hm, ↓reduceDIte]
        simp only [UnpackedFloat.pack, e2, BitVec.toNat_zero, Int.cast_ofNat_Int, Int.zero_add]
        have hm0 : (unpackMantissa b).toNat ≠ 0 := fun h => hm (BitVec.eq_of_toNat_eq (by simpa using h))
        have hlog : (unpackMantissa b).toNat.log2 < spec.mantissaBitsWithoutImplicit :=
          (Nat.log2_lt hm0).mpr hmLt
        have h4 : 4 ≤ 2 ^ spec.exponentBits := by
          calc 4 = 2 ^ 2 := rfl
            _ ≤ 2 ^ spec.exponentBits := Nat.pow_le_pow_right (by decide) heb
        split
        · rename_i h; exfalso; simp at h; omega
        · split
          · rename_i h; exfalso; simp [Format.mantissaBits] at h; omega
          · conv => rhs; rw [← recon b]
            rw [hz]
            congr 1
            exact BitVec.eq_of_toNat_eq (by simp)
    · simp only [he, ite_false, hz]
      simp only [UnpackedFloat.pack, e1, Int.toNat_natCast]
      have hn : (1#1 ++ unpackMantissa b).toNat = 2 ^ spec.mantissaBitsWithoutImplicit + (unpackMantissa b).toNat := by
        rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt hmLt, Nat.shiftLeft_eq]
        simp
      have hn0 : (1#1 ++ unpackMantissa b).toNat ≠ 0 := by
        rw [hn]; have := Nat.two_pow_pos spec.mantissaBitsWithoutImplicit; omega
      have hlog : (1#1 ++ unpackMantissa b).toNat.log2 = spec.mantissaBitsWithoutImplicit := by
        rw [Nat.log2_eq_iff hn0, hn, Nat.pow_succ]; omega
      have he1 : (unpackExponent b).toNat ≠ 2 ^ spec.exponentBits - 1 := by
        intro h; apply he; apply BitVec.eq_of_toNat_eq
        rw [h, BitVec.neg_one_eq_allOnes, BitVec.toNat_allOnes]
      split
      · rename_i h; exfalso; omega
      · split
        · conv => rhs; rw [← recon b]
          congr 1
          · exact BitVec.eq_of_toNat_eq (by simp)
          · apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_ofNat]
            rw [hn, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hmLt]
        · rename_i h; exfalso; rw [hlog] at h; simp [Format.mantissaBits] at h; omega

end Tabulean.FloatBits

namespace Tabulean

theorem Float.ofBits_toBits (x : Float) : Float.ofBits (Float.toBits x) = x := by
  obtain ⟨m⟩ := x
  simp only [Float.ofBits, Float.toBits, Float.ofModel.injEq]
  obtain ⟨b, hv⟩ := m
  simp only [Float.Model.ofBits, Float.Model.pack]
  congr 1
  rw [FloatBits.pack_unpack _ hv]

end Tabulean
