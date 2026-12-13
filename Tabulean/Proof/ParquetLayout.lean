import Tabulean.Proof.ParquetHeaders

/-! # Como `assemble` monta o arquivo

O escritor copia cada pedaço para um buffer único, na posição corrente. `assemble_eq`: o resultado é
"PAR1", os pedaços em sequência, o rodapé, seu tamanho (4 bytes, little-endian) e "PAR1", sem buraco
nem sobreposição. `wr32_eq` e `rd32_append` são a escrita e a leitura de 4 bytes que o rodapé usa. -/

namespace Tabulean.Parquet
open Tabulean.Thrift Tabulean.IO

/-! ## Inteiros de 32 bits -/

/-- Os 4 bytes, little-endian, de `v`. -/
def le32 (v : UInt32) : ByteArray :=
  [v.toUInt8, (v >>> 8).toUInt8, (v >>> 16).toUInt8, (v >>> 24).toUInt8].toByteArray

@[simp] theorem size_le32 (v : UInt32) : (le32 v).size = 4 := by simp [le32]

theorem wr32_eq (a : ByteArray) (i : Nat) (v : UInt32) (h : i + 4 ≤ a.size) (hs : a.size < USize.size) :
    wr32 a i v = a.extract 0 i ++ le32 v ++ a.extract (i + 4) a.size := by
  have hi : (USize.ofNat i).toNat = i := toNat_ofNat_lt (by omega)
  unfold wr32
  simp only [hi, h, and_self, ↓reduceDIte]
  apply ByteArray.ext_getElem
  · rw [W32.size_uset]; simp; omega
  · intro k h1 h2
    unfold ByteArray.usetUInt32LE
    simp only [hi, getElem_set!']
    rw [W32.size_uset] at h1
    have hmin : min i a.size = i := by omega
    by_cases c1 : k < i
    · rw [ByteArray.getElem_append_left (by simp; omega), ByteArray.getElem_append_left (by simp; omega)]
      simp [ByteArray.getElem_extract, show ¬ i + 3 = k by omega, show ¬ i + 2 = k by omega, show ¬ i + 1 = k by omega,
        show ¬ i = k by omega]
    · by_cases c2 : k < i + 4
      · rw [ByteArray.getElem_append_left (by simp; omega), ByteArray.getElem_append_right (by simp; omega)]
        obtain ⟨j, rfl⟩ : ∃ j, k = i + j := ⟨k - i, by omega⟩
        have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
        rcases hj with rfl | rfl | rfl | rfl <;> simp [hmin, le32, ByteArray.getElem_eq_getElem_data]
      · rw [ByteArray.getElem_append_right (by simp; omega)]
        simp [ByteArray.getElem_extract, hmin, show ¬ i + 3 = k by omega, show ¬ i + 2 = k by omega, show ¬ i + 1 = k by omega,
          show ¬ i = k by omega, show i + 4 + (k - (i + 4)) = k by omega]

theorem rd32_append (p s : ByteArray) (v : UInt32) (hs : (p ++ le32 v ++ s).size < USize.size) :
    rd32 (p ++ le32 v ++ s) p.size = v := by
  have hz : (p ++ le32 v ++ s).size = p.size + 4 + s.size := by simp [ByteArray.size_append]
  have hi : (USize.ofNat p.size).toNat = p.size := toNat_ofNat_lt (by omega)
  have g : ∀ j (hj : j < 4), (p ++ le32 v ++ s)[p.size + j]'(by omega) = (le32 v)[j]'(by simpa using hj) := by
    intro j hj
    rw [ByteArray.getElem_append_left (by simp; omega), ByteArray.getElem_append_right (by omega)]
    simp
  unfold rd32
  simp only [hi, hz, Nat.le_add_right, and_self, ↓reduceDIte]
  unfold ByteArray.ugetUInt32LE
  simp only [hi]
  rw [g 0 (by omega), g 1 (by omega), g 2 (by omega), g 3 (by omega)]
  simpa [le32, ByteArray.getElem_eq_getElem_data] using reassemble_UInt32 v

/-! ## Um buffer preenchido em sequência -/

/-- Concatenação dos pedaços. -/
def joined : List ByteArray → ByteArray
  | [] => .empty
  | p :: ps => p ++ joined ps

theorem joined_append (a b : List ByteArray) : joined (a ++ b) = joined a ++ joined b := by
  induction a with
  | nil => simp [joined]
  | cons p ps ih => simp [joined, ih, ByteArray.append_assoc]

/-- `out` tem `n` bytes e já contém `b` no começo. -/
structure Filled (n : Nat) (out b : ByteArray) : Prop where
  size : out.size = n
  fits : b.size ≤ n
  pre : out.extract 0 b.size = b

theorem Filled.done {n : Nat} {out b : ByteArray} (h : Filled n out b) (hn : b.size = n) : out = b := by
  have := h.pre
  rw [hn, ← h.size, ByteArray.extract_zero_size] at this
  exact this

/-- Todo buffer que começa por `b` serve, com o resto qualquer. -/
theorem Filled.of_append {n : Nat} (b r : ByteArray) (h : b.size + r.size = n) : Filled n (b ++ r) b :=
  ⟨by simpa using h, by omega, by simp [ByteArray.extract_append]⟩

theorem Filled.copy {n : Nat} {out b : ByteArray} (h : Filled n out b) (p : ByteArray) (hn : b.size + p.size ≤ n) :
    Filled n (p.copySlice 0 out b.size p.size false) (b ++ p) := by
  rw [ByteArray.copySlice_eq_append, h.pre]
  have e : p.extract 0 (0 + p.size) = p := by simp
  rw [e]
  exact .of_append _ _ (by have := h.size; simp; omega)

theorem Filled.wr32 {n : Nat} {out b : ByteArray} (h : Filled n out b) (v : UInt32) (hn : b.size + 4 ≤ n)
    (hs : n < USize.size) : Filled n (IO.wr32 out b.size v) (b ++ le32 v) := by
  rw [wr32_eq _ _ _ (by rw [h.size]; exact hn) (by rw [h.size]; exact hs), h.pre]
  exact .of_append _ _ (by have := h.size; simp; omega)

/-- Copia um pedaço para a posição corrente e avança. -/
def put (st : ByteArray × Nat) (p : ByteArray) : ByteArray × Nat :=
  (p.copySlice 0 st.1 st.2 p.size false, st.2 + p.size)

theorem filled_foldl {n : Nat} (ps : List ByteArray) : ∀ {out b : ByteArray}, Filled n out b →
    b.size + (joined ps).size ≤ n →
    Filled n (ps.foldl put (out, b.size)).1 (b ++ joined ps) ∧
      (ps.foldl put (out, b.size)).2 = b.size + (joined ps).size := by
  induction ps with
  | nil => intro out b h _; simpa [joined] using h
  | cons p ps ih =>
    intro out b h hn
    simp only [joined, ByteArray.size_append] at hn
    have := ih (h.copy p (by omega)) (by simp; omega)
    simp only [List.foldl_cons, put, joined]
    rw [ByteArray.size_append] at this
    refine ⟨by rw [← ByteArray.append_assoc]; exact this.1, ?_⟩
    rw [this.2]; simp; omega

/-! ## O arquivo -/

/-- Todos os pedaços dos chunks, na ordem do arquivo. -/
def allPieces (chunks : Array (Array ChunkOut)) : List ByteArray :=
  chunks.toList.flatMap fun cs => cs.toList.flatMap fun ch => ch.pieces.toList

/-- Os 4 bytes do começo e do fim do arquivo. -/
def magic : ByteArray := "PAR1".toUTF8
theorem size_magic : magic.size = 4 := by decide +kernel

theorem assemble_unfold (chunks : Array (Array ChunkOut)) (fmd : ByteArray) (n : Nat) :
    assemble chunks fmd n =
      (let st := (allPieces chunks).foldl put (put (ByteArray.replicate n 0, 0) magic)
       let out := fmd.copySlice 0 st.1 st.2 fmd.size false
       let out := IO.wr32 out (st.2 + fmd.size) fmd.size.toUInt32
       magic.copySlice 0 out (st.2 + fmd.size + 4) 4 false) := by
  have e : (allPieces chunks).foldl put (put (ByteArray.replicate n 0, 0) magic) =
      chunks.foldl (fun st cs => cs.foldl (fun st ch => ch.pieces.foldl put st) st)
        (magic.copySlice 0 (ByteArray.replicate n 0) 0 4 false, 4) := by
    unfold allPieces
    simp only [put, size_magic, List.foldl_flatMap, Array.foldl_toList, Nat.zero_add]
  rw [e]
  unfold assemble
  simp [Id.run]
  rfl

/-- O conteúdo do buffer montado. `n` é o tamanho exato, que `writeRaw` calcula antes. -/
theorem assemble_eq (chunks : Array (Array ChunkOut)) (fmd : ByteArray) (n : Nat)
    (hn : n = 4 + (joined (allPieces chunks)).size + fmd.size + 8) (hs : n < USize.size) :
    assemble chunks fmd n =
      magic ++ joined (allPieces chunks) ++ fmd ++ le32 fmd.size.toUInt32 ++ magic := by
  rw [assemble_unfold]
  have hm := size_magic
  have h0 : Filled n (ByteArray.replicate n 0) .empty := ⟨Buf.size_replicate _ _, by simp, by simp⟩
  have h1 := h0.copy magic (by show 0 + magic.size ≤ n; omega)
  rw [ByteArray.empty_append] at h1
  have h2 := filled_foldl (allPieces chunks) h1 (by omega)
  have e : put (ByteArray.replicate n 0, 0) magic =
      (magic.copySlice 0 (ByteArray.replicate n 0) ByteArray.empty.size magic.size false, magic.size) := by
    simp [put]
  rw [e]
  generalize (allPieces chunks).foldl put _ = st at h2
  obtain ⟨h2, h2'⟩ := h2
  have h3 := h2.copy fmd (by simp; omega)
  have h4 := h3.wr32 fmd.size.toUInt32 (by simp; omega) hs
  have h5 := h4.copy magic (by simp; omega)
  have := h5.done (by simp; omega)
  rw [← this]
  simp [h2', hm, Nat.add_assoc]

end Tabulean.Parquet
