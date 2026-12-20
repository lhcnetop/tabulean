import Tabulean.Proof.ParquetDictPage
import Tabulean.Proof.ParquetSnappyRoundtrip

/-! # O chunk que o escritor grava com dicionário

`encodeChunk_dict`: quando `dictFixed` monta um dicionário, o chunk é a página do dicionário seguida de uma página de índices
para cada trecho de linhas, e os metadados cabem no formato. `encodeChunk_none`: sem dicionário possível, o chunk é o mesmo
da gravação sem dicionário. -/

namespace Tabulean.Parquet
open Tabulean.IO Tabulean.Thrift
open IO.K

/-! ## Fronteiras e contagens -/

theorem boundsFrom_get {pr b : Nat} : ∀ (f s i : Nat) (h : i < (boundsFrom pr b f s).length),
    (boundsFrom pr b f s)[i] = (s + i * pr, min b (s + i * pr + pr)) ∧ s + i * pr < b := by
  intro f
  induction f with
  | zero => intro s i h; simp [boundsFrom] at h
  | succ f ih =>
    intro s i h
    by_cases hs : s < b
    · have e : boundsFrom pr b (f + 1) s = (s, min b (s + pr)) :: boundsFrom pr b f (s + pr) := by simp [boundsFrom, hs]
      simp only [e] at h ⊢
      cases i with
      | zero => simp [hs]
      | succ i =>
        have := ih (s + pr) i (by simpa using h)
        simp only [List.getElem_cons_succ]
        rw [this.1]
        have e2 : s + pr + i * pr = s + (i + 1) * pr := by rw [Nat.succ_mul]; omega
        rw [← e2]; exact ⟨rfl, this.2⟩
    · simp [boundsFrom, hs] at h

theorem counts_sum {valid : Option ByteArray} {n pr b : Nat} (hv : ValidOK valid n) (hb : b ≤ n) (hn : n * 8 < USize.size)
    (hp0 : 0 < pr) (hp8 : pr % 8 = 0) : ∀ (f s t : Nat), s % 8 = 0 → s ≤ b → b - s < f * pr →
      (boundsFrom pr b f s).foldl (fun t x => t + E.countValid valid x.1 x.2) t = t + cnt (vbit valid) s (b - s) := by
  have hU := usize_big
  intro f
  induction f with
  | zero => intro s t _ _ h; omega
  | succ f ih =>
    intro s t h8 hsb h
    rw [Nat.succ_mul] at h
    by_cases hs : s < b
    · simp only [boundsFrom, hs, ↓reduceIte, List.foldl_cons]
      rw [countValid_eq hv (by omega) (by omega) h8 (by omega)]
      by_cases hl : s + pr ≤ b
      · rw [ih (s + pr) _ (by omega) hl (by omega), show min b (s + pr) - s = pr by omega]
        have := cnt_add (vbit valid) s pr (b - (s + pr))
        rw [show pr + (b - (s + pr)) = b - s by omega] at this
        omega
      · have : boundsFrom pr b f (s + pr) = [] := by cases f <;> simp [boundsFrom, show ¬ s + pr < b by omega]
        rw [this, show min b (s + pr) - s = b - s by omega]; rfl
    · simp only [boundsFrom, hs, ↓reduceIte, List.foldl_nil]
      rw [show b - s = 0 by omega]; simp [cnt]

/-! ## As páginas -/

/-- Índices de uma página: a largura em bits e os índices no híbrido. `k` é a posição do primeiro. -/
def dictVals (d : E.DictOut) (k m : Nat) : ByteArray :=
  (ByteArray.empty.push (E.bitWidth d.n).toUInt8) ++ E.hybrid d.idx k (k + m) (E.bitWidth d.n)

/-- A página de dados das linhas `[s, e)` de um chunk que começa em `a`, gravado com o dicionário `d`. -/
def dictPage (o : WriteOpts) (c : RawCol) (d : E.DictOut) (a s e : Nat) : WPage :=
  let m := E.countValid c.valid s e
  dataPageOf o (e - s) (e - s - m) 8 (E.defLevels c.valid s e m) (dictVals d (cnt (vbit c.valid) a (s - a)) m)

/-- A página do dicionário. -/
def headPage (o : WriteOpts) (d : E.DictOut) : WPage :=
  { kind := .dict d.n, usize := d.vals.size, crc := if o.crc then some (crc32Pieces #[compressBody o.codec d.vals]) else none
    body := compressBody o.codec d.vals }

def dictPages (o : WriteOpts) (c : RawCol) (d : E.DictOut) (a b : Nat) : List WPage :=
  (pageBounds (max 8 (o.pageRows / 8 * 8)) a b).toList.map fun x => dictPage o c d a x.1 x.2

theorem headPage_bytes (o : WriteOpts) (d : E.DictOut) :
    joined (page o 2 d.vals.size #[compressBody o.codec d.vals] (7, .struct #[(1, .i32 d.n), (2, .i32 0)])).1.toList =
      (headPage o d).bytes := by
  unfold page headPage WPage.bytes WPage.header
  simp [joined, PageKind.typ, PageKind.sub, pieces_size]

/-! ## O laço das páginas -/

/-- Um laço sobre `[0, n)` com um invariante que depende da volta. -/
theorem forIn'_index {σ : Type} {n : Nat} (M : Nat → σ → Prop) (F : (i : Nat) → i ∈ List.range' 0 n → σ → σ)
    (h : ∀ i hi s, M i s → M (i + 1) (F i hi s)) (s0 : σ) (h0 : M 0 s0) :
    M n (forIn' (m := Id) (List.range' 0 n) s0 fun i hi s => pure (.yield (F i hi s))) := by
  rw [List.forIn'_pure_yield_eq_foldl]
  have : ∀ (l : List Nat) (a k : Nat) (hl : l = List.range' a k) (hm : ∀ i ∈ l, i ∈ List.range' 0 n) (s : σ), M a s →
      M (a + k) (l.attach.foldl (fun s x => F x.1 (hm x.1 x.2) s) s) := by
    intro l
    induction l with
    | nil =>
      intro a k hl _ s hs
      have : k = 0 := by have := congrArg List.length hl; simpa using this.symm
      subst this; exact hs
    | cons x l ih =>
      intro a k hl hm s hs
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := congrArg List.length hl; simp at this; omega⟩
      rw [List.range'_succ] at hl
      obtain ⟨rfl, hl⟩ := List.cons.inj hl
      rw [List.attach_cons, List.foldl_cons, List.foldl_map]
      have := ih (x + 1) k hl (fun i hi => hm i (List.mem_cons_of_mem _ hi)) _ (h x (hm x List.mem_cons_self) s hs)
      rw [show x + (k + 1) = x + 1 + k by omega]; exact this
  have := this (List.range' 0 n) 0 n rfl (fun _ h => h) s0 h0
  rwa [Nat.zero_add] at this

/-- Sem dicionário que caiba, o chunk é o da gravação sem dicionário. -/
theorem encodeChunk_none {o : WriteOpts} {c : RawCol} {n w : Nat} {src : ByteArray} (hF : Fixed c n w src) {a b : Nat} (ha : a % 8 = 0)
    (hab : a ≤ b) (hb : b ≤ n) (hd : o.dictionary = true → w ≤ 8 → E.dictFixed w src c.valid a b (cnt (vbit c.valid) a (b - a)) (o.maxDictBytes / w) = none) :
    encodeChunk o c a b = encodeChunk { o with dictionary := false } c a b := by
  cases hdi : o.dictionary with
  | false => obtain ⟨⟩ := o; simp only at hdi; subst hdi; rfl
  | true =>
    have ht : ((pageBounds (max 8 (o.pageRows / 8 * 8)) a b).map fun x => E.countValid c.valid x.1 x.2).foldl (· + ·) 0 =
        cnt (vbit c.valid) a (b - a) := by
      rw [Array.foldl_map, ← Array.foldl_toList, pageBounds_eq, counts_sum hF.valid hb hF.small (by omega) (by omega) _ a 0 ha hab (by
        have := Nat.lt_div_mul_add (a := b - a) (b := max 8 (o.pageRows / 8 * 8)) (by omega)
        rw [Nat.succ_mul]; exact this), Nat.zero_add]
    unfold encodeChunk
    by_cases hw8 : w ≤ 8
    · simp only [Id.run, hdi, hF.vals, ht, hd hdi hw8, hw8, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, Option.map_none]
      rfl
    · simp only [Id.run, hdi, hF.vals, ht, hw8, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      rfl

/-- Estado do laço das páginas depois de `i` páginas: o que já foi gravado e a posição do próximo índice. -/
def DictLoop (K : Nat → Nat → Prop) (o : WriteOpts) (c : RawCol) (d : E.DictOut) (a b i : Nat) (st : Pieces × Nat × Nat) : Prop :=
  joined st.1.toList = (headPage o d).bytes ++ pagesBytes (((pageBounds (max 8 (o.pageRows / 8 * 8)) a b).toList.take i).map
    fun x => dictPage o c d a x.1 x.2) ∧ K st.2.1 (Pieces.size st.1) ∧
  (i < (pageBounds (max 8 (o.pageRows / 8 * 8)) a b).size → st.2.2 = cnt (vbit c.valid) a (i * max 8 (o.pageRows / 8 * 8)))

/-- **O chunk com dicionário:** a página do dicionário e depois as páginas de índices; e o que vai nos metadados. `K` é uma
relação aditiva entre o tamanho descomprimido e o gravado, válida em cada página. -/
theorem encodeChunk_dict {K : Nat → Nat → Prop} (hadd : ∀ {a b c d}, K a b → K c d → K (a + c) (b + d))
    {o : WriteOpts} {c : RawCol} {n w : Nat} {src : ByteArray} (hF : Fixed c n w src) {a b : Nat} (ha : a % 8 = 0)
    (hab : a ≤ b) (hb : b ≤ n) (hdi : o.dictionary = true) (h8 : w ≤ 8) {d : E.DictOut}
    (hd : E.dictFixed w src c.valid a b (cnt (vbit c.valid) a (b - a)) (o.maxDictBytes / w) = some d)
    (hK0 : let pg := page o 2 d.vals.size #[compressBody o.codec d.vals] (7, .struct #[(1, .i32 d.n), (2, .i32 0)]); K pg.2 (Pieces.size pg.1))
    (hK : ∀ x ∈ (pageBounds (max 8 (o.pageRows / 8 * 8)) a b).toList,
      let m := E.countValid c.valid x.1 x.2
      let pg := dataPage o (x.2 - x.1) (x.2 - x.1 - m) 8 (E.defLevels c.valid x.1 x.2 m) (dictVals d (cnt (vbit c.valid) a (x.1 - a)) m)
      K pg.2 (Pieces.size pg.1)) :
    joined (encodeChunk o c a b).pieces.toList = pagesBytes (headPage o d :: dictPages o c d a b) ∧
      (encodeChunk o c a b).dictLen = some (headPage o d).bytes.size ∧ (encodeChunk o c a b).numValues = b - a ∧
      (encodeChunk o c a b).encodings = #[0, 3, 8] ∧ K (encodeChunk o c a b).usize (encodeChunk o c a b).size ∧
      (encodeChunk o c a b).stats = statsW (b - a - cnt (vbit c.valid) a (b - a)) (E.statsFixed (statKind c.t) d.vals d.n) := by
  have hpr : 0 < max 8 (o.pageRows / 8 * 8) := by omega
  have hfu : b - a < ((b - a) / max 8 (o.pageRows / 8 * 8) + 1) * max 8 (o.pageRows / 8 * 8) := by
    have := Nat.lt_div_mul_add (a := b - a) hpr
    rw [Nat.succ_mul]; exact this
  have ht : ((pageBounds (max 8 (o.pageRows / 8 * 8)) a b).map fun x => E.countValid c.valid x.1 x.2).foldl (· + ·) 0 =
      cnt (vbit c.valid) a (b - a) := by
    rw [Array.foldl_map, ← Array.foldl_toList, pageBounds_eq, counts_sum hF.valid hb hF.small (by omega) (by omega) _ a 0 ha hab hfu, Nat.zero_add]
  have hget : ∀ i (hi : i < (pageBounds (max 8 (o.pageRows / 8 * 8)) a b).size), (pageBounds (max 8 (o.pageRows / 8 * 8)) a b)[i] =
      (a + i * max 8 (o.pageRows / 8 * 8), min b (a + i * max 8 (o.pageRows / 8 * 8) + max 8 (o.pageRows / 8 * 8))) ∧
      a + i * max 8 (o.pageRows / 8 * 8) < b := by
    intro i hi
    have e := pageBounds_eq (max 8 (o.pageRows / 8 * 8)) a b
    have hl : i < (boundsFrom (max 8 (o.pageRows / 8 * 8)) b ((b - a) / max 8 (o.pageRows / 8 * 8) + 1) a).length := by
      rw [← e, Array.length_toList]; exact hi
    have := boundsFrom_get _ _ _ hl
    rw [← Array.getElem_toList]
    simp only [e]; exact this
  have hp8 : max 8 (o.pageRows / 8 * 8) % 8 = 0 := by omega
  have hz : ∀ n, [:n].size = n := by intro n; simp [Std.Legacy.Range.size]
  have hU := usize_big
  have hsm := hF.small
  have key : ∃ st : Pieces × Nat × Nat,
      DictLoop K o c d a b (pageBounds (max 8 (o.pageRows / 8 * 8)) a b).size st ∧
      encodeChunk o c a b = { pieces := st.1, size := Pieces.size st.1, dictLen := some (headPage o d).bytes.size, numValues := b - a
                              usize := st.2.1, encodings := #[0, 3, 8]
                              stats := statsW (b - a - cnt (vbit c.valid) a (b - a)) (E.statsFixed (statKind c.t) d.vals d.n) } := by
    have hh := headPage_bytes o d
    unfold encodeChunk
    simp only [Id.run, hdi, hF.vals, ht, hd, h8, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Option.map_some,
      Std.Legacy.Range.forIn'_eq_forIn'_range', hz]
    refine ⟨_, ?_, by rw [← hh, ← pieces_size]; rfl⟩
    refine forIn'_index (DictLoop K o c d a b) _ ?_ _ ?_
    · rintro i hi ⟨out, us, k⟩ ⟨h1, h2, h3⟩
      dsimp only at h1 h2 h3 ⊢
      have hi' : i < (pageBounds (max 8 (o.pageRows / 8 * 8)) a b).size := by simp at hi; exact hi
      obtain ⟨g1, g2⟩ := hget i hi'
      have hcn : ((pageBounds (max 8 (o.pageRows / 8 * 8)) a b).map fun x => E.countValid c.valid x.1 x.2)[i]! =
          E.countValid c.valid ((pageBounds (max 8 (o.pageRows / 8 * 8)) a b)[i]).1 ((pageBounds (max 8 (o.pageRows / 8 * 8)) a b)[i]).2 := by
        rw [getElem!_pos _ i (by simpa using hi')]; simp
      have hmem := Array.getElem_mem_toList hi'
      have hk : k = cnt (vbit c.valid) a ((pageBounds (max 8 (o.pageRows / 8 * 8)) a b)[i].1 - a) := by
        rw [h3 hi', g1]; congr 1; omega
      simp only [hcn]
      refine ⟨?_, ?_, ?_⟩
      · rw [List.take_add_one, List.map_append, Array.toList_append, joined_append, h1, dataPage_bytes, hk]
        simp only [pagesBytes, List.map_append, joined_append, ByteArray.append_assoc]
        congr 2
        rw [List.getElem?_eq_getElem (by simpa using hi')]
        simp [joined, dictPage, dictVals]
      · rw [pieces_append, hk]
        exact hadd h2 (hK _ hmem)
      · intro hi2
        obtain ⟨_, g4⟩ := hget (i + 1) hi2
        rw [Nat.succ_mul] at g4 ⊢
        rw [h3 hi', g1]
        dsimp only
        rw [show min b (a + i * max 8 (o.pageRows / 8 * 8) + max 8 (o.pageRows / 8 * 8)) =
          a + i * max 8 (o.pageRows / 8 * 8) + max 8 (o.pageRows / 8 * 8) by omega]
        rw [countValid_eq hF.valid (by omega) (by omega) (by rw [Nat.add_mod, Nat.mul_mod, hp8, ha]; simp) (by omega), cnt_add]
        congr 2; omega
    · refine ⟨?_, ?_, fun _ => by simp [cnt]⟩
      · simp only [List.take_zero, List.map_nil, pagesBytes, joined, ByteArray.append_empty]
        rw [← hh]; simp
      · simp only [Nat.zero_add]
        rw [show (#[] ++ (page o 2 d.vals.size #[compressBody o.codec d.vals] (7, .struct #[(1, .i32 d.n), (2, .i32 0)])).1 : Pieces) =
          (page o 2 d.vals.size #[compressBody o.codec d.vals] (7, .struct #[(1, .i32 d.n), (2, .i32 0)])).1 by simp]
        exact hK0
  obtain ⟨st, ⟨h1, h2, _⟩, e⟩ := key
  rw [e]
  refine ⟨?_, rfl, rfl, rfl, h2, rfl⟩
  dsimp only
  rw [h1, ← Array.length_toList, List.take_length]
  simp [pagesBytes, joined, dictPages]

end Tabulean.Parquet
