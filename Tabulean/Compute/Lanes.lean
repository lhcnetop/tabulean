import Tabulean.Compute.Concat
import Tabulean.Compute.Agg

/-! # Blocos calculados em `T` filas e juntados à medida que ficam prontos

`lanes nb T r` são `nb` tarefas, uma por bloco, em `T` filas: a tarefa do bloco `b` começa quando a do bloco
`b - T` termina. Assim nunca há mais de `T` rodando, e os blocos ficam prontos mais ou menos em ordem. Quem
junta percorre a lista uma vez e solta cada bloco depois de copiá-lo: a memória dele serve para os próximos,
em vez de guardar o resultado inteiro duas vezes. -/

set_option linter.deprecated false

namespace Tabulean

/-- Os blocos `r 0, r 1, …`, um por tarefa, em `T` filas. -/
@[specialize] def lanes {β : Type} (nb T : Nat) (r : Fin nb → β) : List (Task β) :=
  (foldR (fun (a : Array (Task β)) b =>
    a.push (match if T ≤ b.val then a[b.val - T]? else none with
      | some t => t.map fun _ => r b
      | none => Task.spawn fun _ => r b)) 0 nb #[]).toList

theorem lanes_get {β : Type} (nb T : Nat) (r : Fin nb → β) : (lanes nb T r).map Task.get = List.ofFn r := by
  have key : ∀ k, k ≤ nb → (foldR (fun (a : Array (Task β)) b =>
      a.push (match if T ≤ b.val then a[b.val - T]? else none with
        | some t => t.map fun _ => r b
        | none => Task.spawn fun _ => r b)) 0 k #[]).toList.map Task.get = (List.ofFn r).take k := by
    intro k hk
    induction k with
    | zero => rw [foldR_stop_of_ge _ _ _ _ (by omega)]; simp
    | succ k ih =>
      rw [foldR_split _ 0 k (k + 1) _ (by omega) (by omega), foldR_step _ k (k + 1) _ (by omega) (by omega),
        foldR_stop_of_ge _ (k + 1) (k + 1) _ (by omega), Array.toList_push, List.map_append, ih (by omega)]
      rw [List.take_add_one]
      congr 1
      simp only [List.map_cons, List.map_nil]
      rw [List.getElem?_ofFn, dif_pos (by omega)]
      simp only [Option.toList_some]
      split <;> rfl
  exact (key nb (Nat.le_refl _)).trans (List.take_of_length_le (by simp))

/-- Se cada bloco representa as suas `blockSize` linhas, os blocos em ordem representam a lista toda. -/
theorem flatMap_ofFn_blocks {n : Nat} {β γ : Type} (r : Fin (nBlocks n) → β) (L : β → List γ) (l : List γ) (hl : l.length = n)
    (h : ∀ b, L (r b) = (l.drop (b.val * blockSize)).take blockSize) : (List.ofFn r).flatMap L = l := by
  have key : ∀ b, b ≤ nBlocks n → ((List.ofFn r).take b).flatMap L = l.take (b * blockSize) := by
    intro b hb
    induction b with
    | zero => simp
    | succ b ih =>
      rw [List.take_add_one, List.flatMap_append, ih (by omega), List.getElem?_ofFn, dif_pos (by omega), Nat.succ_mul, List.take_add]
      simp [h]
  have := key _ (Nat.le_refl _)
  rw [List.take_of_length_le (by simp), List.take_of_length_le (by rw [hl]; exact nBlocks_cover n)] at this
  exact this

namespace Cat

/-- `cat?` de blocos que ainda estão sendo calculados. -/
def catT? {α : Type} [Word α] (ts : List (Task ((n : Nat) × Buf α n))) (m : Nat) : Option (Buf α m) :=
  let bytes := ts.foldl (fun (a : ByteArray) p => a ++ p.get.2.bytes) (ByteArray.emptyWithCapacity (m * Word.width α))
  if h : bytes.size = m * Word.width α ∧ bytes.size < USize.size then some ⟨bytes, h.1, h.2⟩ else none

theorem catT?_eq {α : Type} [Word α] (ts : List (Task ((n : Nat) × Buf α n))) (m : Nat) :
    catT? ts m = cat? (ts.map Task.get) m := by
  have e : ts.foldl (fun (a : ByteArray) p => a ++ p.get.2.bytes) (ByteArray.emptyWithCapacity (m * Word.width α)) =
      (ts.map Task.get).foldl (fun (a : ByteArray) p => a ++ p.2.bytes) (ByteArray.emptyWithCapacity (m * Word.width α)) := by
    rw [List.foldl_map]
  unfold catT? cat?
  simp only [e]

/-- `store?` de blocos que ainda estão sendo calculados. -/
def storeT? (t : DType) (ts : List (Task ((n : Nat) × t.Store n))) (m : Nat) : Option (t.Store m) := go t.layout ts
where
  go : (l : Layout) → List (Task ((n : Nat) × l.Store n)) → Option (l.Store m)
    | .w8, ts => catT? (α := UInt8) ts m
    | .w16, ts => catT? (α := UInt16) ts m
    | .w32, ts => catT? (α := UInt32) ts m
    | .w64, ts => catT? (α := UInt64) ts m
    | l, ts => storeL? l (ts.map Task.get) m

theorem storeT?_eq (t : DType) (ts : List (Task ((n : Nat) × t.Store n))) (m : Nat) :
    storeT? t ts m = store? t (ts.map Task.get) m := by
  have key : ∀ (l : Layout) (ts : List (Task ((n : Nat) × l.Store n))), storeT?.go m l ts = storeL? l (ts.map Task.get) m := fun l ts => by
    cases l <;> first | rfl | exact catT?_eq ts m
  exact key _ ts

/-- `catBits?` lido de outra lista com os mesmos tamanhos e bytes. -/
theorem catBits?_map {P Q : Type} (f : P → Q) (ps : List P) (len : Q → Nat) (src : Q → ByteArray) (m : Nat) :
    catBits? (ps.map f) len src m = catBits? ps (fun p => len (f p)) (fun p => src (f p)) m := by
  unfold catBits?
  simp only [List.foldl_map]

end Cat

namespace Column
variable {t : DType}

/-- `validBytes` a partir do bitmap. -/
def vbytes {n : Nat} (v : Option (Bitmap n)) : ByteArray :=
  match v with
  | none => ByteArray.replicate ((n + 7) / 8) 0xFF
  | some v => v.bytes

theorem validBytes_eq {n : Nat} (c : Column t n) : c.validBytes = vbytes c.valid := by
  obtain ⟨_, v⟩ := c
  cases v <;> rfl

/-- `cat?` de blocos que ainda estão sendo calculados. Os valores e a validade de cada bloco vão em tarefas
separadas, para os valores serem soltos assim que copiados. -/
def catT? (ts : List (Task ((n : Nat) × Column t n))) (m : Nat) : Option (Column t m) :=
  let (ds, vs) := ts.foldr (fun tk (a : List (Task ((n : Nat) × t.Store n)) × List (Task ((n : Nat) × Option (Bitmap n)))) =>
    (tk.map (sync := true) (fun p => ⟨p.1, p.2.data⟩) :: a.1, tk.map (sync := true) (fun p => ⟨p.1, p.2.valid⟩) :: a.2)) ([], [])
  match Cat.storeT? t ds m with
  | none => none
  | some data =>
    if vs.all (fun p => p.get.2.isNone) then some { data, valid := none }
    else match Cat.catBits? vs (fun p => p.get.1) (fun p => vbytes p.get.2) m with
      | none => none
      | some v => some { data, valid := some v }

theorem catT?_eq (ts : List (Task ((n : Nat) × Column t n))) (m : Nat) : catT? ts m = cat? (ts.map Task.get) m := by
  have e : ∀ ts : List (Task ((n : Nat) × Column t n)),
      ts.foldr (fun tk (a : List (Task ((n : Nat) × t.Store n)) × List (Task ((n : Nat) × Option (Bitmap n)))) =>
        (tk.map (sync := true) (fun p => ⟨p.1, p.2.data⟩) :: a.1, tk.map (sync := true) (fun p => ⟨p.1, p.2.valid⟩) :: a.2)) ([], [])
      = (ts.map fun tk => tk.map (sync := true) (fun p => ⟨p.1, p.2.data⟩), ts.map fun tk => tk.map (sync := true) (fun p => ⟨p.1, p.2.valid⟩)) := by
    intro ts
    induction ts with
    | nil => rfl
    | cons tk ts ih => rw [List.foldr_cons, ih]; rfl
  unfold catT? cat?
  rw [e]
  simp only [Cat.storeT?_eq, List.map_map, List.all_map, Cat.catBits?_map, validBytes_eq]
  rfl

end Column
end Tabulean
