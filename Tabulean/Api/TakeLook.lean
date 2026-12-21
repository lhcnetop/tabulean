import Tabulean.Api.Take
import Tabulean.Compute.Blocks
import Tabulean.Compute.ChainOne

/-! # Copiar as linhas do lado direito de um join, por um buffer `u32`

`Cols.takeLook cs b` dá, na linha `j`, a linha de `cs` que o código `b[j]` guarda (`Chain.rowsOf`), ou nulos se
não guarda nenhuma. É o `Cols.takeOpt` com os índices num buffer de 4 bytes por linha, e cada coluna é feita em
blocos: valores, bitmap e texto. Se todas as linhas têm par, o bitmap só existe quando a coluna tem nulos. -/

namespace Tabulean

/-! ## Texto: bytes e posições num laço só -/

namespace Slices
variable {m : Nat}

theorem copySlice_eq (d a : ByteArray) (lo hi : Nat) : d.copySlice lo a a.size (hi - lo) false = a ++ d.extract lo hi := by
  ext1
  simp only [ByteArray.copySlice, ByteArray.data_append, ByteArray.data_extract]
  rw [show a.size = a.data.size from rfl, Array.extract_size, Array.extract_eq_empty_of_le (as := a.data) (i := _ + _) (by omega), Array.append_empty]
  congr 1
  by_cases h : lo ≤ hi
  · rw [Nat.add_sub_cancel' h]
  · rw [Array.extract_eq_empty_of_le (by omega), Array.extract_eq_empty_of_le (by omega)]

/-- Cola os bytes do trecho `span k, span (k + 1), …` de `d` em `out` e escreve o fim de cada um em `a`. -/
@[specialize] def fuseGo (d : ByteArray) (span : Fin m → Nat × Nat) (mU : USize) (hm : mU.toNat = m) (k : USize) (out : ByteArray)
    (pos : UInt32) (a : ByteArray) (ha : a.size = (m + 1) * Word.width UInt32) (hus : a.size < USize.size) :
    ByteArray × {a' : ByteArray // a'.size = (m + 1) * Word.width UInt32} :=
  if h : k < mU then
    have hk : k.toNat < m := hm ▸ USize.lt_iff_toNat_lt.mp h
    match span ⟨k.toNat, hk⟩ with
    | (s, e) =>
      let p := pos + UInt32.ofNat (min e d.size - s)
      fuseGo d span mU hm (k + 1) (d.copySlice s out out.size (e - s) false) p
        (Word.uwrite a (k + 1) p ⟨Buf.idx_bound ha _ (by rw [usize_toNat_succ k mU h]; omega), hus⟩)
        (by rw [Word.uwrite_eq, Word.size_write]; exact ha) (by rw [Word.uwrite_eq, Word.size_write]; exact hus)
  else (out, ⟨a, ha⟩)
termination_by m - k.toNat
decreasing_by rw [usize_toNat_succ k mU h]; omega

/-- O laço único faz o mesmo que o dos bytes e o das posições. -/
theorem fuseGo_eq (d : ByteArray) (span : Fin m → Nat × Nat) (mU : USize) (hm : mU.toNat = m) (k : USize) (out : ByteArray)
    (pos : UInt32) (a : ByteArray) (ha hus) :
    fuseGo d span mU hm k out pos a ha hus =
      (foldR (fun a j => d.copySlice (span j).1 a a.size ((span j).2 - (span j).1) false) k.toNat m out,
        endsGo (fun j => min (span j).2 d.size - (span j).1) mU hm k pos a ha hus) := by
  induction hd : m - k.toNat generalizing k out pos a with
  | zero =>
    have h : ¬ k < mU := fun h => by have := USize.lt_iff_toNat_lt.mp h; omega
    rw [fuseGo, endsGo, dif_neg h, dif_neg h, foldR_stop_of_ge _ _ _ _ (by omega)]
  | succ x ih =>
    have hk : k.toNat < m := by omega
    have h : k < mU := USize.lt_iff_toNat_lt.mpr (hm ▸ hk)
    have hs := usize_toNat_succ k mU h
    rw [fuseGo, endsGo, dif_pos h, dif_pos h]
    simp only
    rw [ih _ _ _ _ _ _ (by omega), foldR_step _ k.toNat m out hk hk, hs]

end Slices

namespace TextBuf
variable {m : Nat}

/-- A coluna com os bytes e as posições que um laço escreveu. -/
@[inline] def ofParts (r : ByteArray × {a : ByteArray // a.size = (m + 1) * Word.width UInt32}) (h : m * 8 < USize.size) : Option (TextBuf m) :=
  if r.1.size < 2 ^ 31 then some { offsets := ⟨r.2.1, r.2.2, by rw [r.2.2]; exact TextBuf.offs_small m h⟩, data := r.1 } else none

/-- `slices?` com os dois laços num só. -/
@[specialize] def slicesF? (d : ByteArray) (span : Fin m → Nat × Nat) (h : m * 8 < USize.size) : Option (TextBuf m) :=
  ofParts (Slices.fuseGo d span (USize.ofNat m) (toNat_ofNat_lt (by omega)) 0 .empty 0
    (Word.write (ByteArray.replicate ((m + 1) * Word.width UInt32) 0) 0 (0 : UInt32)) (by rw [Word.size_write, Buf.size_replicate])
    (by rw [Word.size_write, Buf.size_replicate]; exact TextBuf.offs_small m h)) h

theorem slicesF?_eq (d : ByteArray) (span : Fin m → Nat × Nat) (h : m * 8 < USize.size) :
    slicesF? d span h = slices? d (fun j => (span j).1) (fun j => (span j).2) h 1 := by
  have e : foldR (fun a j => d.copySlice (span j).1 a a.size ((span j).2 - (span j).1) false) (0 : USize).toNat m .empty =
      Slices.bytes d (fun j => (span j).1) (fun j => (span j).2) 1 := by
    rw [USize.toNat_zero]
    unfold Slices.bytes
    have e : (fun (a : ByteArray) (j : Fin m) => d.copySlice (span j).1 a a.size ((span j).2 - (span j).1) false) =
        fun a j => a ++ d.extract (span j).1 (span j).2 := by
      funext a j; exact Slices.copySlice_eq ..
    simp only [e]
    rw [parCombine_eq, foldR_blocks _ ByteArray.empty blockSize (nBlocks m) (nBlocks_cover m) (· ++ ·)
      (fun acc lo hi => (Slices.foldR_append _ lo hi acc).symm)]
  unfold slicesF? slices?
  show ofParts _ h = _
  rw [Slices.fuseGo_eq, e]
  rfl

end TextBuf

namespace StrBuf
variable {n m : Nat}

/-- Os textos `idx j`, com início e fim em `span s j`. Onde `ok j` é falso, o valor não importa. -/
@[specialize] def takeF (s : StrBuf n) (span : TextBuf n → Fin m → Nat × Nat) (idx : Fin m → Fin n) (h : m * 8 < USize.size) : StrBuf m :=
  let aVoltas := fun (_ : Unit) => build m (fun j => s.load (idx j)) h
  match s.text? with
  | none => aVoltas ()
  | some s =>
    match hs : TextBuf.slicesF? s.data (span s) h with
    | some r => .plain (r.carry s.facts (TextBuf.ascii_slices ((TextBuf.slicesF?_eq ..).symm.trans hs)))
    | none => aVoltas ()

theorem load_takeF (s : StrBuf n) (span : TextBuf n → Fin m → Nat × Nat) (idx : Fin m → Fin n) (h : m * 8 < USize.size) (j : Fin m)
    (hj : ∀ s, span s j = (s.start (idx j), s.stop (idx j))) : (s.takeF span idx h).load j = s.load (idx j) := by
  unfold takeF
  simp only
  split
  · exact load_build _ _ h j
  · rename_i b hb
    split
    · rename_i r e
      rw [TextBuf.slicesF?_eq] at e
      rw [← load_text? hb]
      show r.load j = _
      rw [TextBuf.load_slices? e j, hj]; rfl
    · exact load_build _ _ h j

end StrBuf

/-! ## Colunas -/

namespace Column
variable {t : DType} {n m : Nat}

/-- As linhas `idx 0, idx 1, …`. `span s j` é o trecho do texto `idx j` em `s`; onde não for, o valor do texto não importa. -/
@[inline] def lookBase (c : Column t n) (span : TextBuf n → Fin m → Nat × Nat) (idx : Fin m → Fin n) (h : m * 8 < USize.size) : Column t m :=
  match t, c with
  | .utf8, c => { data := StrBuf.takeF c.data span idx h, valid := c.valid.map (·.gather idx h) }
  | _, c => c.gather idx h

theorem get_lookBase (c : Column t n) (span : TextBuf n → Fin m → Nat × Nat) (idx : Fin m → Fin n) (h) (j : Fin m)
    (hv : ∀ s, span s j = (s.start (idx j), s.stop (idx j))) :
    (c.lookBase span idx h).get j = c.get (idx j) := by
  cases t with
  | utf8 =>
    obtain ⟨d, v⟩ := c
    have := StrBuf.load_takeF d span idx h j hv
    cases v with
    | none => exact congrArg some this
    | some v =>
      show (if (v.gather _ h).get j then some (StrBuf.load _ j) else none) = _
      rw [Bitmap.get_gather]
      exact congrArg (fun x => if v.get (idx j) = true then some x else none) this
  | _ => exact get_gather c _ h j

/-- As linhas `idx 0, idx 1, …`, nulas onde `ok j` é falso. `full` diz que isso não acontece. -/
@[inline] def lookFn (c : Column t n) (span : TextBuf n → Fin m → Nat × Nat) (idx : Fin m → Fin n) (ok : Fin m → Bool) (full : Bool) (h : m * 8 < USize.size) :
    Column t m :=
  let c' := c.lookBase span idx h
  if full then c' else { data := c'.data, valid := some (Bitmap.ofFn m (fun j => ok j && c.validAt (idx j)) h) }

theorem get_lookFn (c : Column t n) (span : TextBuf n → Fin m → Nat × Nat) (idx : Fin m → Fin n) (ok : Fin m → Bool) (full : Bool) (hf : full = true → ∀ j, ok j = true)
    (hsp : ∀ s j, ok j = true → span s j = (s.start (idx j), s.stop (idx j)))
    (h) (j : Fin m) : (c.lookFn span idx ok full h).get j = if ok j then c.get (idx j) else none := by
  unfold lookFn
  simp only
  split
  · rename_i e
    rw [ite_eq_left (hf e j)]; exact get_lookBase c span idx h j fun s => hsp s j (hf e j)
  · rw [get_eq_validAt]
    simp only [validAt, Bitmap.get_ofFn]
    cases hv : ok j with
    | false => rfl
    | true =>
      have hb := get_lookBase c span idx h j fun s => hsp s j hv
      rw [get_eq_validAt, get_eq_validAt (c := c)] at hb
      rw [ite_eq_left rfl, get_eq_validAt (c := c)]
      simp only [Bool.true_and]
      show (if c.validAt (idx j) = true then _ else none) = _
      cases hc : c.validAt (idx j) with
      | false => rfl
      | true =>
        rw [hc] at hb
        simp only [ite_true] at hb ⊢
        split at hb
        · exact hb
        · cases hb

/-- As linhas `8 * q … o + len - 1` de `takeLook`. -/
def lookPiece (c : Column t n) (b : Buf UInt32 m) (full : Bool) (hn : 0 < n) (o len : Nat) (hq : o + len ≤ m)
    (h : len * 8 < USize.size) : Column t len :=
  c.lookFn (fun s j =>
      let v := (b.get ⟨o + j.val, by omega⟩ - 1).toNat
      if hv : v < n then (s.start ⟨v, hv⟩, s.stop ⟨v, hv⟩) else (0, 0))
    (fun j => orZero hn (b.get ⟨o + j.val, by omega⟩ - 1).toNat) (fun j => (b.get ⟨o + j.val, by omega⟩ - 1).toNat < n) full h

theorem get_lookPiece (c : Column t n) (b : Buf UInt32 m) (full : Bool) (hf : full = true → ∀ j, (b.get j - 1).toNat < n) (hn : 0 < n)
    (o len : Nat) (hq : o + len ≤ m) (h) (j : Fin len) : (c.lookPiece b full hn o len hq h).get j =
      if hv : (b.get ⟨o + j.val, by omega⟩ - 1).toNat < n then c.get ⟨_, hv⟩ else none := by
  unfold lookPiece
  rw [get_lookFn _ _ _ _ _ (fun e _ => decide_eq_true (hf e _)) (fun s j hv => by
    have hv := of_decide_eq_true hv
    simp only [hv, dite_true, orZero])]
  by_cases hv : (b.get ⟨o + j.val, by omega⟩ - 1).toNat < n
  · rw [ite_eq_left (decide_eq_true hv), dite_eq_left hv]; congr 1; simp [orZero, hv]
  · rw [ite_eq_right (by simpa using hv), dite_eq_right hv]

/-- Uma coluna de `Cols.takeLook`, em blocos. -/
def takeLook (c : Column t n) (b : Buf UInt32 m) (full : Bool) (h : m * 8 < USize.size) (T : Nat) : Column t m :=
  if hn : 0 < n then
    blocks (fun q len hq => c.lookPiece b full hn (8 * q) len hq (by omega)) T (fun _ => c.lookPiece b full hn 0 m (by omega) h)
  else ofFn m (fun _ => none) h

theorem get_takeLook (c : Column t n) (b : Buf UInt32 m) (full : Bool) (hf : full = true → ∀ j, (b.get j - 1).toNat < n) (h) (T : Nat)
    (j : Fin m) : (c.takeLook b full h T).get j = if hv : (b.get j - 1).toNat < n then c.get ⟨_, hv⟩ else none := by
  unfold takeLook
  split
  · rename_i hn
    rw [get_blocks h _ _ _ (fun q len hq i => by rw [get_lookPiece _ _ _ hf, get_lookPiece _ _ _ hf]; simp), get_lookPiece _ _ _ hf]
    simp
  · rw [get_ofFn, dite_eq_right (by omega)]; rfl

end Column

namespace Cols

/-- Linha `j`: a linha de `cs` que `b[j]` guarda, ou nulos. `full` diz que todas guardam. -/
def takeLook : {σ : Schema} → {n m : Nat} → Cols σ n → Buf UInt32 m → Bool → m * 8 < USize.size → Nat → Cols σ m
  | [], _, _, .nil, _, _, _, _ => .nil
  | _ :: _, _, _, .cons nm c rest, b, full, h, T =>
    let c' := c.takeLook b full h T
    .cons nm c' (rest.takeLook b full h T)

theorem row_takeLook {σ : Schema} {n m : Nat} (cs : Cols σ n) (b : Buf UInt32 m) (full : Bool)
    (hf : full = true → ∀ j, (b.get j - 1).toNat < n) (h) (T : Nat) (j : Fin m) :
    (cs.takeLook b full h T).row j = match Chain.rowsOf n (b.get j) with | r :: _ => cs.row r | [] => Row.nulls σ := by
  unfold Chain.rowsOf
  induction cs with
  | nil => split <;> rfl
  | cons nm c rest ih =>
    rename_i n₀ σ₀ t₀
    show (_, _) = _
    rw [ih hf, Column.get_takeLook _ _ _ hf]
    by_cases hv : (b.get j - 1).toNat < n₀ <;> simp only [hv, dite_true, dite_false] <;> rfl

end Cols
end Tabulean
