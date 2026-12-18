import Tabulean.Proof.ParquetTime
import Tabulean.Proof.ParquetLayout
import Tabulean.Parquet

/-! # O leitor acha e entende o rodapé que o escritor grava

Etapa 2 do teorema de ida e volta (`docs/parquet-ida-e-volta.md`), primeiro grupo de lemas:

* `writeRaw_eq`: os bytes do arquivo, para quaisquer colunas e opções;
* `readFooter_writeRaw`: de um arquivo de `writeRaw`, o leitor tira o número de linhas, as colunas e a
  posição exata de cada chunk (`groupSpec`), que é onde o escritor o pôs. -/

namespace Tabulean.Parquet
open Tabulean.Thrift Tabulean.Thrift.W Tabulean.IO

/-- O rodapé é achado pelo fim do arquivo, seja qual for o miolo. -/
theorem readFooter_file (body : ByteArray) (fs : Array (Nat × W)) (hw : (W.struct fs).WF)
    (hl : (W.encode (.struct fs)).size < 2 ^ 32)
    (hs : 4 + body.size + (W.encode (.struct fs)).size + 8 < USize.size) :
    readFooter (magic ++ body ++ W.encode (.struct fs) ++ le32 (W.encode (.struct fs)).size.toUInt32 ++ magic) =
      .ok (fileMetaOf (W.struct fs).toVal) := by
  have hrs := readStruct_encode (magic ++ body) (le32 (W.encode (.struct fs)).size.toUInt32 ++ magic) fs hw
  generalize W.encode (.struct fs) = fmd at *
  have hm := size_magic
  have hz : (magic ++ body ++ fmd ++ le32 fmd.size.toUInt32 ++ magic).size = 4 + body.size + fmd.size + 8 := by
    simp; omega
  have hv : fmd.size.toUInt32.toNat = fmd.size := by simp; omega
  have hr := rd32_append (magic ++ body ++ fmd) magic fmd.size.toUInt32 (by rw [hz]; exact hs)
  have e1 : 4 + body.size + fmd.size + 8 - 8 = (magic ++ body ++ fmd).size := by simp; omega
  have hmg : (magic ++ body ++ fmd ++ le32 fmd.size.toUInt32 ++ magic).extract
      (4 + body.size + fmd.size + 8 - 4) (4 + body.size + fmd.size + 8) = magic :=
    ByteArray.extract_append_eq_right (by simp; omega) (by simp; omega)
  unfold readFooter
  simp only [hz, hmg, e1, hr, hv]
  have e2 : (magic ++ body ++ fmd).size - fmd.size = (magic ++ body).size := by simp
  have e3 : magic ++ body ++ fmd ++ le32 fmd.size.toUInt32 ++ magic =
      magic ++ body ++ fmd ++ (le32 fmd.size.toUInt32 ++ magic) := ByteArray.append_assoc
  rw [e2, e3, hrs]
  have c1 : ¬ 4 + body.size + fmd.size + 8 < 12 := by omega
  have c2 : ¬ fmd.size + 12 > 4 + body.size + fmd.size + 8 := by omega
  have c3 : (magic != "PAR1".toUTF8) = false := by simp [magic]
  simp only [c1, c2, c3]
  rfl

/-! ## Schema -/

theorem fromUTF8?_toUTF8 (s : String) : String.fromUTF8? s.toUTF8 = some s := by
  unfold String.fromUTF8?
  have h : s.toUTF8.IsValidUTF8 := s.isValidUTF8
  simp only [h, ↓reduceDIte]
  rfl

/-- Laço `for` sobre um intervalo em que cada passo leva o estado `st i` ao `st (i + 1)`. -/
theorem forIn_range'_states {σ : Type} {m : Type → Type} [Monad m] [LawfulMonad m] (f : Nat → σ → m (ForInStep σ))
    (st : Nat → σ) (a : Nat) : ∀ n, (∀ i, i < n → f (a + i) (st i) = pure (.yield (st (i + 1)))) →
    forIn (List.range' a n) (st 0) f = pure (st n) := by
  intro n
  induction n generalizing a st with
  | zero => intro _; simp
  | succ n ih =>
    intro h
    rw [List.range'_succ, List.forIn_cons]
    have h0 := h 0 (by omega)
    simp only [Nat.add_zero, Nat.zero_add] at h0
    rw [h0]
    simp only [pure_bind]
    exact ih (fun i => st (i + 1)) (a + 1) fun i hi => by
      have := h (i + 1) (by omega)
      rw [← this]; congr 1; omega

theorem forIn_range'_states' {σ : Type} {m : Type → Type} [Monad m] [LawfulMonad m] {f : Nat → σ → m (ForInStep σ)}
    (st : Nat → σ) {a n : Nat} {s0 : σ} (hs : s0 = st 0)
    (h : ∀ i, i < n → f (a + i) (st i) = pure (.yield (st (i + 1)))) :
    forIn (List.range' a n) s0 f = pure (st n) := hs ▸ forIn_range'_states f st a n h

/-- A folha que `schemaLeaves` deve ver para cada coluna gravada. -/
def leafRaw (c : RawCol) : Leaf :=
  { name := c.name, phys := physOf c.t, rep := 1, conv := (schemaElem c).toVal.getNat 6,
    logical := (schemaElem c).toVal.field 10, nested := false,
    prec := ((schemaElem c).toVal.getNat 8).getD 0, scale := ((schemaElem c).toVal.getNat 7).getD 0 }

theorem schemaElem_getNat5 (c : RawCol) : (schemaElem c).toVal.getNat 5 = none := by
  unfold schemaElem; cases c.t <;> simp [toVal, toFields, Val.getNat, Val.getInt, Val.field]

theorem schemaElem_name (c : RawCol) : (schemaElem c).toVal.getStr 4 = some c.name := by
  unfold schemaElem
  cases c.t <;> simp [toVal, toFields, Val.getStr, Val.field, W.str, Val.str?]
  all_goals exact fromUTF8?_toUTF8 _

theorem schemaElem_phys (c : RawCol) : (schemaElem c).toVal.getNat 1 = some (physOf c.t) := by
  unfold schemaElem; cases c.t <;> simp [toVal, toFields, Val.getNat, Val.getInt, Val.field, Val.int?] <;> rfl

theorem schemaElem_rep (c : RawCol) : (schemaElem c).toVal.getNat 3 = some 1 := by
  unfold schemaElem; cases c.t <;> simp [toVal, toFields, Val.getNat, Val.getInt, Val.field, Val.int?]

theorem schemaLeaves_spec (n : Nat) (cols : List RawCol) :
    schemaLeaves ((W.struct #[(4, .str "schema"), (5, .i32 (n : Int))]).toVal ::
      cols.map fun c => (schemaElem c).toVal).toArray = (cols.map leafRaw).toArray := by
  have hr : (W.struct #[(4, .str "schema"), (5, .i32 (n : Int))]).toVal.getNat 5 = some n := by
    simp [toVal, toFields, Val.getNat, Val.getInt, Val.field, Val.int?]
  generalize (W.struct #[(4, .str "schema"), (5, .i32 (n : Int))]).toVal = root at *
  have h0 : (root :: cols.map fun c => (schemaElem c).toVal).toArray[0]?.bind (·.getNat 5) = some n := by simp [hr]
  have hz : [1:(root :: cols.map fun c => (schemaElem c).toVal).toArray.size].size = cols.length := by
    simp [Std.Legacy.Range.size]
  unfold schemaLeaves
  simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', h0, hz, Option.getD_some]
  rw [forIn_range'_states' (fun i => ([n - i], ((cols.take i).map leafRaw).toArray)) (by simp)]
  · simp; rfl
  · intro i hi
    have hg : (root :: cols.map fun c => (schemaElem c).toVal).toArray[1 + i]! = (schemaElem cols[i]).toVal := by
      rw [Nat.add_comm]; simp [hi]
    have ht : (cols.take (i + 1)).map leafRaw = (cols.take i).map leafRaw ++ [leafRaw cols[i]] := by
      rw [List.take_succ_eq_append_getElem hi, List.map_append]; rfl
    simp only [hg, schemaElem_getNat5, schemaElem_name, schemaElem_phys, schemaElem_rep, Option.getD_none,
      Option.getD_some, ht]
    have : n - i - 1 = n - (i + 1) := by omega
    rw [this]
    generalize n - (i + 1) = k
    generalize (cols.take i).map leafRaw = pre
    cases k <;> simp [Std.Legacy.Range.size, leafRaw] <;> rfl

/-- A folha completa: o escritor declara a ordem do tipo em `column_orders`. -/
def leafOf (c : RawCol) : Leaf := { leafRaw c with typeOrder := true }

/-- O escritor nunca grava horas em microssegundos. -/
theorem leafOf_nanos (cols : Array RawCol) : (cols.map leafOf).any (·.annot == .timeMicros) = false := by
  rw [Array.any_eq_false']
  intro l hl
  obtain ⟨⟨nm, t, v, d⟩, _, rfl⟩ := Array.mem_map.1 hl
  cases t <;> exact Bool.false_ne_true

/-- O que o escritor grava é lido sem conversão. -/
theorem nanosCols_written {fm : FileMeta} {cols : Array RawCol} (hl : fm.leaves = cols.map leafOf) {n : Nat} (h : n * 8 < USize.size) {σ : Schema}
    (cs : Cols σ n) : nanosCols fm h cs = cs := nanosCols_id (by rw [hl]; exact leafOf_nanos cols) h cs

/-! ## Row groups e chunks -/

/-- O que o leitor deve ver de um chunk gravado a partir de `off`. -/
def chunkMeta (codec : Codec) (c : RawCol) (ch : ChunkOut) (off : Nat) : ColMeta :=
  { name := c.name, physType := physOf c.t, codec := codec.id, numValues := ch.numValues,
    dataPageOffset := off + ch.dictLen.getD 0, dictPageOffset := ch.dictLen.map fun _ => off,
    totalCompressed := ch.size
    stats := { nullCount := ch.stats.toVal.getInt 3, min := (ch.stats.toVal.field 6).bind Val.bin?
               max := (ch.stats.toVal.field 5).bind Val.bin? } }

theorem toVals_map (xs : List W) : toVals xs = xs.map toVal := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [toVals, ih]

theorem colMetaOf_columnChunk (c : RawCol) (codec : Codec) (ch : ChunkOut) (off : Nat) :
    colMetaOf (columnChunk c codec ch off).toVal = some (chunkMeta codec c ch off) := by
  have hn : ".".intercalate (List.filterMap Val.str? [Val.bin c.name.toUTF8]) = c.name := by
    have h : Val.str? (Val.bin c.name.toUTF8) = some c.name := fromUTF8?_toUTF8 c.name
    simp only [List.filterMap_cons, h, List.filterMap_nil]
    simp
  unfold columnChunk colMetaOf chunkMeta rawStats
  cases ch.dictLen <;>
    simp [toVal, toFields, toVals, Val.getNat, Val.getInt, Val.getList, Val.list?, Val.field, Val.int?, W.str]
  · exact hn
  · exact ⟨hn, by omega⟩

/-- Os chunks de um row group, em sequência a partir de `pos`. -/
def chunkSpec (codec : Codec) : List (RawCol × ChunkOut) → Nat → List ColMeta
  | [], _ => []
  | (c, ch) :: rest, pos => chunkMeta codec c ch pos :: chunkSpec codec rest (pos + ch.size)

/-- Bytes ocupados pelos chunks. -/
def chunksSize (l : List (RawCol × ChunkOut)) : Nat := (l.map (·.2.size)).sum

/-- Bytes descomprimidos dos chunks. -/
def chunksUsize (l : List (RawCol × ChunkOut)) : Nat := (l.map (·.2.usize)).sum

/-- O que os metadados de um chunk exigem: o tamanho declarado é o dos pedaços, o dicionário (se há)
está dentro dele, e os números cabem em 64 bits. -/
structure ChunkOK (ch : ChunkOut) : Prop where
  size : ch.size = Pieces.size ch.pieces
  dict : ch.dictLen.getD 0 ≤ ch.size
  numValues : ch.numValues < 2 ^ 64
  encs : ch.encodings.size < 2 ^ 64 ∧ ∀ e ∈ ch.encodings.toList, e < 2 ^ 64
  stats : ch.stats.WF

/-- Structs que cabem no formato. -/
def AllWF (xs : Array W) : Prop := ∀ x ∈ xs.toList, x.ctype = 12 ∧ x.WF

theorem AllWF.push {xs : Array W} {x : W} (h : AllWF xs) (h1 : x.ctype = 12) (h2 : x.WF) : AllWF (xs.push x) := by
  intro y hy
  simp at hy
  rcases hy with hy | rfl
  · exact h y (by simpa using hy)
  · exact ⟨h1, h2⟩

theorem chunkMetas_spec (codec : Codec) (l : List (RawCol × ChunkOut)) : ∀ (pos tot : Nat) (acc : Array W),
    (chunkMetas codec l pos tot acc).2 = (pos + chunksSize l, tot + chunksUsize l) ∧
    (chunkMetas codec l pos tot acc).1.size = acc.size + l.length ∧
    ((chunkMetas codec l pos tot acc).1.toList.map toVal).filterMap colMetaOf =
      (acc.toList.map toVal).filterMap colMetaOf ++ chunkSpec codec l pos := by
  induction l with
  | nil => intro pos tot acc; simp [chunkMetas, chunksSize, chunksUsize, chunkSpec]
  | cons x l ih =>
    obtain ⟨c, ch⟩ := x
    intro pos tot acc
    obtain ⟨h1, h2, h3⟩ := ih (pos + ch.size) (tot + ch.usize) (acc.push (columnChunk c codec ch pos))
    simp only [chunkMetas]
    refine ⟨?_, ?_, ?_⟩
    · rw [h1]; simp [chunksSize, chunksUsize, Nat.add_assoc]
    · rw [h2]; simp; omega
    · rw [h3]; simp [chunkSpec, colMetaOf_columnChunk]

theorem chunkMetas_wf (codec : Codec) (l : List (RawCol × ChunkOut)) : ∀ (pos tot : Nat) (acc : Array W),
    AllWF acc → pos + chunksSize l < 2 ^ 64 → tot + chunksUsize l < 2 ^ 64 →
    (∀ x ∈ l, x.1.name.toUTF8.size < 2 ^ 64 ∧ ChunkOK x.2) → AllWF (chunkMetas codec l pos tot acc).1 := by
  induction l with
  | nil => intro pos tot acc h _ _ _; exact h
  | cons x l ih =>
    obtain ⟨c, ch⟩ := x
    intro pos tot acc h hp ht hl
    have hx := hl (c, ch) List.mem_cons_self
    simp only [chunksSize, chunksUsize, List.map_cons, List.sum_cons] at hp ht
    simp only [chunkMetas]
    refine ih _ _ _ (h.push rfl (wf_columnChunk hx.1 ?_)) (by simp only [chunksSize]; omega)
      (by simp only [chunksUsize]; omega) fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have := hx.2.dict
    dsimp only at this
    exact ⟨by omega, hx.2.numValues, by omega, by omega, hx.2.encs, hx.2.stats⟩

/-- Row groups (linhas `[a, b)` e chunks) em sequência a partir de `pos`: linhas e chunks. -/
def groupSpec (cols : Array RawCol) (codec : Codec) :
    List ((Nat × Nat) × Array ChunkOut) → Nat → List (Nat × Array ColMeta)
  | [], _ => []
  | ((a, b), chs) :: rest, pos =>
    (b - a, (chunkSpec codec (cols.zip chs).toList pos).toArray) ::
      groupSpec cols codec rest (pos + chunksSize (cols.zip chs).toList)

/-- Bytes ocupados pelos row groups. -/
def groupsSize (cols : Array RawCol) (l : List ((Nat × Nat) × Array ChunkOut)) : Nat :=
  (l.map fun x => chunksSize (cols.zip x.2).toList).sum

theorem groupMetaOf_rowGroupW (ccs : Array W) (usize rows start size g : Nat) :
    groupMetaOf (rowGroupW ccs usize rows start size g).toVal =
      (rows, ((ccs.toList.map toVal).filterMap colMetaOf).toArray) := by
  unfold rowGroupW groupMetaOf
  simp [toVal, toFields, toVals_map, Val.getNat, Val.getInt, Val.getList, Val.list?, Val.field, Val.int?]

theorem groupMetas_spec (cols : Array RawCol) (codec : Codec) (l : List ((Nat × Nat) × Array ChunkOut)) :
    ∀ (g pos : Nat) (acc : Array W),
    (groupMetas cols codec l g pos acc).2 = pos + groupsSize cols l ∧
    (groupMetas cols codec l g pos acc).1.size = acc.size + l.length ∧
    (groupMetas cols codec l g pos acc).1.toList.map (groupMetaOf ∘ toVal) =
      acc.toList.map (groupMetaOf ∘ toVal) ++ groupSpec cols codec l pos := by
  induction l with
  | nil => intro g pos acc; simp [groupMetas, groupsSize, groupSpec]
  | cons x l ih =>
    obtain ⟨⟨a, b⟩, chs⟩ := x
    intro g pos acc
    obtain ⟨c1, _, c3⟩ := chunkMetas_spec codec (cols.zip chs).toList pos 0 #[]
    simp only [groupMetas]
    generalize chunkMetas codec (cols.zip chs).toList pos 0 #[] = r at *
    obtain ⟨ccs, stop, tot⟩ := r
    simp only [Prod.mk.injEq] at c1
    obtain ⟨rfl, rfl⟩ := c1
    obtain ⟨h1, h2, h3⟩ := ih (g + 1) (pos + chunksSize (cols.zip chs).toList) (acc.push (rowGroupW ccs
      (0 + chunksUsize (cols.zip chs).toList) (b - a) pos (pos + chunksSize (cols.zip chs).toList - pos) g))
    refine ⟨?_, ?_, ?_⟩
    · rw [h1]; simp [groupsSize, Nat.add_assoc]
    · rw [h2]; simp; omega
    · rw [h3]; simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil, Function.comp,
        groupMetaOf_rowGroupW, groupSpec]
      rw [c3]; simp

theorem groupMetas_wf (cols : Array RawCol) (codec : Codec) (l : List ((Nat × Nat) × Array ChunkOut)) :
    ∀ (g pos : Nat) (acc : Array W), AllWF acc → pos + groupsSize cols l < 2 ^ 64 → g + l.length < 2 ^ 64 →
    cols.size < 2 ^ 64 → (∀ c ∈ cols.toList, c.name.toUTF8.size < 2 ^ 64) →
    (∀ x ∈ l, x.1.2 < 2 ^ 64 ∧ chunksUsize (cols.zip x.2).toList < 2 ^ 64 ∧ ∀ ch ∈ x.2.toList, ChunkOK ch) →
    AllWF (groupMetas cols codec l g pos acc).1 := by
  induction l with
  | nil => intro g pos acc h _ _ _ _ _; exact h
  | cons x l ih =>
    obtain ⟨⟨a, b⟩, chs⟩ := x
    intro g pos acc h hp hg hc hnm hl
    obtain ⟨x1, x2, x3⟩ := hl ((a, b), chs) List.mem_cons_self
    simp only at x1 x2 x3
    simp only [groupsSize, List.map_cons, List.sum_cons, List.length_cons] at hp hg
    obtain ⟨c1, c2, _⟩ := chunkMetas_spec codec (cols.zip chs).toList pos 0 #[]
    have w := chunkMetas_wf codec (cols.zip chs).toList pos 0 #[] (by intro y hy; simp at hy) (by omega) (by omega)
      (by
        intro y hy
        have := List.of_mem_zip (a := y.1) (b := y.2) (by simpa using hy)
        exact ⟨hnm _ this.1, x3 _ this.2⟩)
    simp only [groupMetas]
    generalize chunkMetas codec (cols.zip chs).toList pos 0 #[] = r at *
    obtain ⟨ccs, stop, tot⟩ := r
    simp only [Prod.mk.injEq] at c1
    obtain ⟨rfl, rfl⟩ := c1
    simp only [Array.size_empty, Nat.zero_add, Array.length_toList, Array.size_zip] at c2
    dsimp only
    dsimp only at w
    refine ih _ _ _ (h.push rfl (wf_rowGroupW (by omega) w (by omega) (by omega) (by omega) (by omega) (by omega)))
      (by simp only [groupsSize]; omega) (by omega) hc hnm fun y hy => hl y (List.mem_cons_of_mem _ hy)

/-! ## O rodapé inteiro -/

theorem fileMetaOf_fields (cols : Array RawCol) (n : Nat) (rgs : Array W) :
    fileMetaOf (W.struct (fileMetaFields cols n rgs)).toVal =
      { numRows := n, leaves := cols.map leafOf, rowGroups := (rgs.toList.map (groupMetaOf ∘ toVal)).toArray } := by
  have h := schemaLeaves_spec cols.size cols.toList
  have e : (cols.toList.map leafRaw).toArray = cols.map leafRaw := by rw [← Array.toList_map]
  rw [e] at h
  unfold fileMetaFields fileMetaOf
  simp [toVal, toFields, toVals_map, Val.getNat, Val.getInt, Val.getList, Val.list?, Val.field, Val.int?]
  simp [toVal, toFields, Function.comp_def] at h ⊢
  rw [h]
  apply Array.ext (by simp)
  intro i h1 h2
  have hi : i < cols.size := by simpa using h2
  simp [leafOf, hi]

/-! ## O arquivo de `writeRaw` -/

/-- Os row groups de `writeRaw`: linhas `[a, b)`. -/
def groupsOf (n : Nat) (o : WriteOpts) : Array (Nat × Nat) := pageBounds (max 8 (o.rowGroupRows / 8 * 8)) 0 n

/-- Todos os chunks de `writeRaw`, por row group. -/
def chunksOf (cols : Array RawCol) (n : Nat) (o : WriteOpts) : Array (Array ChunkOut) :=
  (groupsOf n o).map fun (a, b) => cols.map fun c => encodeChunk o c a b

/-- Row groups e seus chunks. -/
def layoutOf (cols : Array RawCol) (n : Nat) (o : WriteOpts) : List ((Nat × Nat) × Array ChunkOut) :=
  (groupsOf n o).toList.map fun (a, b) => ((a, b), cols.map fun c => encodeChunk o c a b)

/-- O rodapé de `writeRaw`. -/
def footerOf (cols : Array RawCol) (n : Nat) (o : WriteOpts) : Array (Nat × W) :=
  fileMetaFields cols n (groupMetas cols o.codec (layoutOf cols n o) 0 4 #[]).1

theorem encodeGroups_eq (cols : Array RawCol) (n : Nat) (o : WriteOpts) :
    encodeGroups cols (groupsOf n o) o = chunksOf cols n o := by
  unfold encodeGroups chunksOf
  simp only [Array.map_map]
  congr 1; funext x; simp only [Function.comp, Array.map_map]
  congr 1; funext c; simp only [Function.comp]
  split <;> rfl

theorem zip_map_self {α β : Type} (f : α → β) (l : List α) : l.zip (l.map f) = l.map fun x => (x, f x) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih]

theorem zip_chunksOf (cols : Array RawCol) (n : Nat) (o : WriteOpts) :
    ((groupsOf n o).zip (chunksOf cols n o)).toList = layoutOf cols n o := by
  unfold chunksOf layoutOf
  rw [Array.toList_zip, Array.toList_map, zip_map_self]

theorem encodeChunk_size (o : WriteOpts) (c : RawCol) (a b : Nat) :
    (encodeChunk o c a b).size = Pieces.size (encodeChunk o c a b).pieces := by
  unfold encodeChunk
  simp only [Id.run]
  split <;> rfl

/-- Sem dicionário, um chunk cumpre `ChunkOK` se as linhas e as estatísticas cabem no formato. -/
theorem chunkOK_plain {o : WriteOpts} (hd : o.dictionary = false) (c : RawCol) (a b : Nat) (hb : b - a < 2 ^ 64)
    (hs : (encodeChunk o c a b).stats.WF) : ChunkOK (encodeChunk o c a b) := by
  have e : (encodeChunk o c a b).dictLen = none ∧ (encodeChunk o c a b).numValues = b - a ∧
      (encodeChunk o c a b).encodings = #[0, 3] := by
    unfold encodeChunk
    simp only [Id.run, hd]
    exact ⟨rfl, rfl, rfl⟩
  refine ⟨encodeChunk_size .., by simp [e.1], by rw [e.2.1]; exact hb, ?_, hs⟩
  rw [e.2.2]
  refine ⟨lt64 rfl, fun x hx => ?_⟩
  simp at hx
  rcases hx with rfl | rfl <;> exact lt64 rfl

theorem pieces_size (p : Pieces) : Pieces.size p = (joined p.toList).size := by
  have h : ∀ (l : List ByteArray) (a : Nat), l.foldl (· + ·.size) a = a + (joined l).size := by
    intro l
    induction l with
    | nil => intro a; simp [joined]
    | cons x l ih => intro a; simp [joined, ih, Nat.add_assoc]
  unfold Pieces.size
  rw [← Array.foldl_toList, h, Nat.zero_add]

theorem size_group (cols : Array RawCol) (o : WriteOpts) (a b : Nat) :
    (joined ((cols.map fun c => encodeChunk o c a b).toList.flatMap fun ch => ch.pieces.toList)).size =
      chunksSize (cols.zip (cols.map fun c => encodeChunk o c a b)).toList := by
  unfold chunksSize
  rw [Array.toList_zip, Array.toList_map, zip_map_self]
  induction cols.toList with
  | nil => rfl
  | cons c l ih =>
    simp only [List.map_cons, List.flatMap_cons, joined_append, ByteArray.size_append, List.sum_cons, ih,
      encodeChunk_size, pieces_size]

/-- Os metadados contam exatamente os bytes gravados. -/
theorem size_body (cols : Array RawCol) (n : Nat) (o : WriteOpts) :
    (joined (allPieces (chunksOf cols n o))).size = groupsSize cols (layoutOf cols n o) := by
  unfold allPieces chunksOf groupsSize layoutOf
  rw [Array.toList_map]
  induction (groupsOf n o).toList with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, List.flatMap_cons, joined_append, ByteArray.size_append, List.sum_cons, ih, size_group]

/-- **Formato do arquivo:** "PAR1", os pedaços dos chunks em sequência, o rodapé, o tamanho do rodapé
(4 bytes, little-endian) e "PAR1". A única hipótese é o tamanho: o arquivo cabe na memória. -/
theorem writeRaw_eq (cols : Array RawCol) (n : Nat) (o : WriteOpts)
    (hs : 4 + groupsSize cols (layoutOf cols n o) + (W.encode (.struct (footerOf cols n o))).size + 8 < USize.size) :
    let fmd := W.encode (.struct (footerOf cols n o))
    writeRaw cols n o =
      magic ++ joined (allPieces (chunksOf cols n o)) ++ fmd ++ le32 fmd.size.toUInt32 ++ magic := by
  have hp := (groupMetas_spec cols o.codec (layoutOf cols n o) 0 4 #[]).1
  have e : writeRaw cols n o = assemble (chunksOf cols n o) (W.encode (.struct (footerOf cols n o)))
      ((groupMetas cols o.codec (layoutOf cols n o) 0 4 #[]).2 + (W.encode (.struct (footerOf cols n o))).size + 8) := by
    unfold writeRaw footerOf
    rw [← zip_chunksOf, ← encodeGroups_eq]
    rfl
  dsimp only
  rw [e, hp]
  exact assemble_eq _ _ _ (by rw [size_body]) hs

/-- O que se pede das colunas e dos chunks para o rodapé caber no formato. Só limites de tamanho,
exceto `chunks`, que o codificador cumpre. -/
structure FooterFits (cols : Array RawCol) (n : Nat) (o : WriteOpts) : Prop where
  ncols : cols.size + 1 < 2 ^ 64
  names : ∀ c ∈ cols.toList, c.name.toUTF8.size < 2 ^ 64
  nrows : n < 2 ^ 64
  groups : (groupsOf n o).size < 2 ^ 64 ∧ ∀ x ∈ (groupsOf n o).toList, x.2 < 2 ^ 64
  usize : ∀ x ∈ layoutOf cols n o, chunksUsize (cols.zip x.2).toList < 2 ^ 64
  chunks : ∀ x ∈ (groupsOf n o).toList, ∀ c ∈ cols.toList, ChunkOK (encodeChunk o c x.1 x.2)
  footer : (W.encode (.struct (footerOf cols n o))).size < 2 ^ 32
  file : 4 + groupsSize cols (layoutOf cols n o) + (W.encode (.struct (footerOf cols n o))).size + 8 < USize.size

theorem usize_le : USize.size ≤ 2 ^ 64 := by
  unfold USize.size
  rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide

theorem wf_footerOf {cols : Array RawCol} {n : Nat} {o : WriteOpts} (h : FooterFits cols n o) :
    (W.struct (footerOf cols n o)).WF := by
  have hu := usize_le
  have hf := h.file
  have hlen : (layoutOf cols n o).length = (groupsOf n o).size := by simp [layoutOf]
  have hg := h.groups.1
  have hc := h.ncols
  refine wf_fileMeta h.ncols h.names h.nrows ?_ ?_
  · rw [(groupMetas_spec cols o.codec (layoutOf cols n o) 0 4 #[]).2.1, hlen]; simpa using hg
  · refine groupMetas_wf cols o.codec _ 0 4 #[] (by intro y hy; simp at hy) (by omega) (by omega) (by omega) h.names ?_
    intro x hx
    have hx' := hx
    simp only [layoutOf, List.mem_map] at hx'
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := hx'
    refine ⟨h.groups.2 _ hab, h.usize _ hx, ?_⟩
    intro ch hch
    simp at hch
    obtain ⟨c, hcm, rfl⟩ := hch
    exact h.chunks _ hab c (by simpa using hcm)

/-- **O leitor entende o rodapé do escritor:** de um arquivo gravado por `writeRaw`, `readFooter`
tira o número de linhas, as colunas (nome e tipo) e, de cada row group, as linhas e a posição exata
de cada chunk. -/
theorem readFooter_writeRaw {cols : Array RawCol} {n : Nat} {o : WriteOpts} (h : FooterFits cols n o) :
    readFooter (writeRaw cols n o) = .ok
      { numRows := n, leaves := cols.map leafOf
        rowGroups := (groupSpec cols o.codec (layoutOf cols n o) 4).toArray } := by
  have hm := (groupMetas_spec cols o.codec (layoutOf cols n o) 0 4 #[]).2.2
  rw [writeRaw_eq cols n o h.file]
  rw [readFooter_file _ _ (wf_footerOf h) h.footer (by rw [size_body]; exact h.file)]
  unfold footerOf
  rw [fileMetaOf_fields, hm]
  rfl

end Tabulean.Parquet
