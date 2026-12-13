import Tabulean.Proof.ThriftVarint

/-! # Ida e volta do Thrift: `readStruct (encode w) = w`

Etapa 1 do teorema de ida e volta do Parquet (`docs/parquet-ida-e-volta.md`). O escritor monta
cabeçalhos de página e rodapé como valores `W` (com o tipo Thrift explícito); o leitor devolve `Val`
(sem distinguir i32 de i64). `W.toVal` é a correspondência entre os dois. O resultado,
`readStruct_encode`, vale em qualquer posição de um arquivo e diz também onde a leitura para. -/

namespace Tabulean.Thrift

/-! ## O que os valores significam, e quando cabem no formato -/

namespace W

mutual
/-- O valor que o leitor deve devolver. -/
def toVal : W → Val
  | .bool b => .bool b
  | .i32 v | .i64 v => .int v
  | .bin b => .bin b
  | .list _ xs => .list (toVals xs.toList).toArray
  | .struct fs => .struct (toFields fs.toList).toArray
def toVals : List W → List Val
  | [] => []
  | x :: xs => toVal x :: toVals xs
def toFields : List (Nat × W) → List (Nat × Val)
  | [] => []
  | (id, v) :: rest => (id, toVal v) :: toFields rest
end

mutual
/-- `w` cabe no formato: inteiros, tamanhos e números de campo em até 10 bytes de varint (70 bits;
todo `Int64` cabe) e listas homogêneas, com o tipo declarado. -/
def WF : W → Prop
  | .bool _ => True
  | .i32 v | .i64 v => zigzag v < 128 ^ 10
  | .bin b => b.size < 128 ^ 10
  | .list et xs => et < 16 ∧ xs.size < 128 ^ 10 ∧ WFs et xs.toList
  | .struct fs => WFf fs.toList
def WFs (et : UInt8) : List W → Prop
  | [] => True
  | x :: xs => x.ctype = et ∧ WF x ∧ WFs et xs
def WFf : List (Nat × W) → Prop
  | [] => True
  | (id, v) :: rest => zigzag id < 128 ^ 10 ∧ WF v ∧ WFf rest
end

/-! ## Os bytes, como lista -/

def listHdr (et : UInt8) (n : Nat) : List UInt8 :=
  if n < 15 then [(n.toUInt8 <<< 4) ||| et] else (0xF0 ||| et) :: venc 10 n

/-- Tipo no cabeçalho de campo: o próprio booleano vai no tipo. -/
def fty : W → UInt8
  | .bool b => if b then 1 else 2
  | v => v.ctype

def fieldHdr (last id : Nat) (ty : UInt8) : List UInt8 :=
  if id > last && id - last ≤ 15 then [((id - last).toUInt8 <<< 4) ||| ty] else ty :: venc 10 (zigzag id)

mutual
def bytesVal : W → List UInt8
  | .bool b => [if b then 1 else 2]
  | .i32 v | .i64 v => venc 10 (zigzag v)
  | .bin b => venc 10 b.size ++ b.data.toList
  | .list et xs => listHdr et xs.size ++ bytesList xs.toList
  | .struct fs => bytesFields 0 fs.toList ++ [0]
def bytesList : List W → List UInt8
  | [] => []
  | x :: xs => bytesVal x ++ bytesList xs
def bytesFields (last : Nat) : List (Nat × W) → List UInt8
  | [] => []
  | (id, v) :: rest =>
    fieldHdr last id (fty v) ++ ((match v with | .bool _ => [] | v => bytesVal v) ++ bytesFields id rest)
end

end W

/-- `out` seguido dos bytes `l`. -/
def app (out : ByteArray) (l : List UInt8) : ByteArray := out ++ ByteArray.mk l.toArray

theorem app_nil (o : ByteArray) : app o [] = o := by apply ByteArray.ext; simp [app, ByteArray.data_append]
theorem app_app (o : ByteArray) (a b : List UInt8) : app (app o a) b = app o (a ++ b) := by
  apply ByteArray.ext; simp [app, ByteArray.data_append]
theorem push_app (o : ByteArray) (x : UInt8) (l : List UInt8) : app (o.push x) l = app o (x :: l) := push_append o x l
theorem push_eq_app (o : ByteArray) (x : UInt8) : o.push x = app o [x] := by rw [← push_app, app_nil]

namespace W

theorem varint_eq (o : ByteArray) (n : Nat) (h : n < 128 ^ 10) : varint o n = app o (venc 10 n) := write_varint o n h

theorem listHdr_eq (o : ByteArray) (et : UInt8) (n : Nat) (h : n < 128 ^ 10) :
    (if n < 15 then o.push ((n.toUInt8 <<< 4) ||| et) else varint (o.push (0xF0 ||| et)) n) = app o (listHdr et n) := by
  unfold listHdr
  split
  · exact push_eq_app _ _
  · rw [varint_eq _ _ h, push_app]

theorem fieldHdr_eq (o : ByteArray) (last id : Nat) (ty : UInt8) (h : zigzag id < 128 ^ 10) :
    (if id > last && id - last ≤ 15 then o.push (((id - last).toUInt8 <<< 4) ||| ty)
      else varint (o.push ty) (zigzag id)) = app o (fieldHdr last id ty) := by
  unfold fieldHdr
  split
  · exact push_eq_app _ _
  · rw [varint_eq _ _ h, push_app]

theorem writeFields_nil (o : ByteArray) (last : Nat) : writeFields o last [] = o := rfl
theorem writeFields_cons (o : ByteArray) (last id : Nat) (v : W) (rest : List (Nat × W)) :
    writeFields o last ((id, v) :: rest) =
      let o := if id > last && id - last ≤ 15 then o.push (((id - last).toUInt8 <<< 4) ||| fty v)
        else varint (o.push (fty v)) (zigzag id)
      writeFields (match v with | .bool _ => o | v => writeVal o v) id rest := by cases v <;> rfl
theorem bytesFields_cons (last id : Nat) (v : W) (rest : List (Nat × W)) :
    bytesFields last ((id, v) :: rest) = fieldHdr last id (fty v) ++
      ((match v with | .bool _ => [] | v => bytesVal v) ++ bytesFields id rest) := by cases v <;> rfl

mutual
/-- O escritor acrescenta exatamente `bytesVal`. -/
theorem writeVal_eq (w : W) (o : ByteArray) (h : w.WF) : writeVal o w = app o (bytesVal w) := by
  cases w with
  | bool b => simp only [writeVal, bytesVal]; exact push_eq_app _ _
  | i32 v => simp only [writeVal, bytesVal, WF] at *; exact varint_eq _ _ h
  | i64 v => simp only [writeVal, bytesVal, WF] at *; exact varint_eq _ _ h
  | bin b =>
    simp only [writeVal, bytesVal, WF] at *
    rw [varint_eq _ _ h, ← app_app]; rfl
  | list et xs =>
    simp only [writeVal, bytesVal, WF] at *
    rw [writeList_eq xs.toList et _ h.2.2, listHdr_eq _ _ _ h.2.1, app_app]
  | struct fs =>
    simp only [writeVal, bytesVal, WF] at *
    rw [writeFields_eq fs.toList 0 _ h, push_eq_app, app_app]
theorem writeList_eq (xs : List W) (et : UInt8) (o : ByteArray) (h : WFs et xs) :
    writeList o xs = app o (bytesList xs) := by
  cases xs with
  | nil => simp only [writeList, bytesList, app_nil]
  | cons x xs =>
    simp only [writeList, bytesList, WFs] at *
    rw [writeVal_eq x o h.2.1, writeList_eq xs et _ h.2.2, app_app]
theorem writeFields_eq (fs : List (Nat × W)) (last : Nat) (o : ByteArray) (h : WFf fs) :
    writeFields o last fs = app o (bytesFields last fs) := by
  cases fs with
  | nil => rw [writeFields_nil]; exact (app_nil o).symm
  | cons f rest =>
    obtain ⟨id, v⟩ := f
    simp only [WFf] at h
    have hv := fun o => writeVal_eq v o h.2.1
    rw [writeFields_cons, bytesFields_cons, fieldHdr_eq _ _ _ _ h.1, ← app_app, ← app_app]
    simp only
    rw [writeFields_eq rest id _ h.2.2]
    cases v with
    | bool b => simp only [app_nil]
    | _ => simp only [hv]
end

end W

/-! ## Leitura: passos -/

/-- Os bytes `l` estão em `b` a partir da posição `p`. -/
def At (b : ByteArray) (p : Nat) (l : List UInt8) : Prop :=
  p + l.length ≤ b.size ∧ ∀ i (h : i < l.length), b[p + i]? = some l[i]

theorem At.left {b : ByteArray} {p : Nat} {l1 l2 : List UInt8} (h : At b p (l1 ++ l2)) : At b p l1 := by
  refine ⟨by have := h.1; simp at this; omega, fun i hi => ?_⟩
  rw [h.2 i (by simp; omega), List.getElem_append_left hi]

theorem At.right {b : ByteArray} {p : Nat} {l1 l2 : List UInt8} (h : At b p (l1 ++ l2)) : At b (p + l1.length) l2 := by
  refine ⟨by have := h.1; simp at this; omega, fun i hi => ?_⟩
  have := h.2 (l1.length + i) (by simp; omega)
  rw [← Nat.add_assoc] at this
  rw [this, List.getElem_append_right (by omega)]
  simp

theorem At.mid (pre suf : ByteArray) (l : List UInt8) : At (app pre l ++ suf) pre.size l := by
  refine ⟨by simp only [app, ByteArray.size_append]; show _ ≤ _ + l.toArray.size + _; simp, fun i hi => ?_⟩
  have := getElem?_mid pre (ByteArray.mk l.toArray) suf i (by simpa [ByteArray.size] using hi)
  unfold app
  rw [this]; rfl

/-- `m`, a partir de `p`, devolve `v` e para em `q`. -/
def Reads {α : Type} (b : ByteArray) (p : Nat) (m : P α) (v : α) (q : Nat) : Prop := m.run ⟨b, p⟩ = .ok (v, ⟨b, q⟩)

theorem Reads.bind {α β : Type} {b : ByteArray} {p q r : Nat} {m : P α} {f : α → P β} {v : α} {w : β}
    (h1 : Reads b p m v q) (h2 : Reads b q (f v) w r) : Reads b p (m >>= f) w r := by
  unfold Reads at *
  rw [StateT.run_bind, h1]; exact h2

theorem Reads.pure {α : Type} {b : ByteArray} {p : Nat} (v : α) : Reads b p (pure v : P α) v p := rfl

theorem reads_byte {b : ByteArray} {p : Nat} {x : UInt8} {l : List UInt8} (h : At b p (x :: l)) :
    Reads b p byte x (p + 1) := byte_run b p x (h.2 0 (by simp))

theorem At.tail {b : ByteArray} {p : Nat} {x : UInt8} {l : List UInt8} (h : At b p (x :: l)) : At b (p + 1) l :=
  At.right (l1 := [x]) h

theorem reads_varint {b : ByteArray} {p n : Nat} (hn : n < 128 ^ 10) (h : At b p (venc 10 n)) :
    Reads b p varint n (p + (venc 10 n).length) := by
  have := read_loop b 10 0 p 0 0 n hn (by omega) h.2
  simp only [Nat.zero_or, Nat.shiftLeft_zero] at this
  unfold Reads varint
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, show ((10 - 0 + 1 - 1) / 1 : Nat) = 10 from rfl]
  rw [← this]
  congr 2
  funext r
  rcases r with ⟨_ | _, _⟩ <;> rfl

theorem reads_bytes {b c : ByteArray} {p : Nat} (h : At b p c.data.toList) : Reads b p (bytes c.size) c (p + c.size) := by
  have hs : c.data.toList.length = c.size := Array.length_toList
  have h1 := h.1
  rw [hs] at h1
  have e : b.extract p (p + c.size) = c := by
    apply ByteArray.ext_getElem
    · rw [ByteArray.size_extract]; omega
    · intro i hi hi'
      have h2 := h.2 i (by rw [hs]; exact hi')
      rw [getElem?_pos b (p + i) (by omega)] at h2
      rw [ByteArray.getElem_extract]
      exact Option.some.inj h2
  unfold Reads bytes
  simp only [StateT.run, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, Except.bind, Except.pure, h1,
    ite_true, e]
  rfl

/-! ## Cabeçalhos de um byte -/

theorem hdr_byte (d : Nat) (ty : UInt8) (hd : d < 16) (ht : ty < 16) :
    ((d.toUInt8 <<< 4) ||| ty) >>> 4 = d.toUInt8 ∧ ((d.toUInt8 <<< 4) ||| ty) &&& 15 = ty ∧ d.toUInt8.toNat = d ∧
      (0 < ty → (((d.toUInt8 <<< 4) ||| ty) == 0) = false) := by
  have key : ∀ d ty : Fin 16, ((d.val.toUInt8 <<< 4) ||| ty.val.toUInt8) >>> 4 = d.val.toUInt8 ∧
      ((d.val.toUInt8 <<< 4) ||| ty.val.toUInt8) &&& 15 = ty.val.toUInt8 ∧ d.val.toUInt8.toNat = d.val ∧
      (0 < ty.val.toUInt8 → (((d.val.toUInt8 <<< 4) ||| ty.val.toUInt8) == 0) = false) := by decide +kernel
  have := key ⟨d, hd⟩ ⟨ty.toNat, ht⟩
  have e : ty.toNat.toUInt8 = ty := UInt8.ofNat_toNat
  simp only [e] at this
  exact this

theorem long_hdr (et : UInt8) (ht : et < 16) : (0xF0 ||| et) >>> 4 = 15 ∧ (0xF0 ||| et) &&& 15 = et := by
  have := hdr_byte 15 et (by omega) ht
  exact ⟨this.1, this.2.1⟩

/-! ## Corpos dos laços do leitor -/

def listBody (f : Nat) (et : UInt8) (_ : Nat) (acc : Array Val) : P (ForInStep (Array Val)) :=
  if (et == 1 || et == 2) = true then do
    let x ← byte
    pure (ForInStep.yield (acc.push (Val.bool (x == 1))))
  else do
    let v ← value f et
    pure (ForInStep.yield (acc.push v))

abbrev FS := Option Val × Array (Nat × Val) × Nat

def fieldBody (f : Nat) (_ : Nat) (s : FS) : P (ForInStep FS) := do
  let h ← byte
  if (h == 0) = true then pure (ForInStep.done (some (Val.struct s.2.1), s.2.1, s.2.2))
  else if ((h >>> 4).toNat == 0) = true then do
    let n ← varint
    let fid ← pure (zigzag n).toNat
    let v ← value f (h &&& 15)
    pure (ForInStep.yield (none, s.2.1.push (fid, v), fid))
  else do
    let fid ← pure (s.2.2 + (h >>> 4).toNat)
    let v ← value f (h &&& 15)
    pure (ForInStep.yield (none, s.2.1.push (fid, v), fid))

theorem value_list (f : Nat) : value (f + 1) 9 = (do
    let h ← byte
    let n ← if (h >>> 4 == 15) = true then varint else pure (h >>> 4).toNat
    let xs ← forIn (List.range' 0 n 1) #[] (listBody f (h &&& 15))
    pure (Val.list xs)) := by
  simp only [value, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  congr 1; funext h
  split <;> (congr 1; funext n; simp only [Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]; rfl)

def finishStruct (r : FS) : P Val :=
  match r.1 with
  | some v => pure v
  | none => throw "thrift: struct longa demais"

theorem value_struct (f : Nat) :
    value (f + 1) 12 = forIn (List.range' 0 f 1) ((none, #[], 0) : FS) (fieldBody f) >>= finishStruct := by
  simp only [value, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one]
  congr 1
  funext r
  rcases r with ⟨_ | _, _⟩ <;> rfl

theorem fieldBody_reads {b : ByteArray} {p q f last id i : Nat} {ty : UInt8} {v : Val} {acc : Array (Nat × Val)}
    (hid : W.zigzag id < 128 ^ 10) (h0 : 0 < ty) (h16 : ty < 16) (h : At b p (W.fieldHdr last id ty))
    (hv : Reads b (p + (W.fieldHdr last id ty).length) (value f ty) v q) :
    Reads b p (fieldBody f i (none, acc, last)) (.yield (none, acc.push (id, v), id)) q := by
  unfold W.fieldHdr at h hv
  unfold fieldBody
  split at h
  · rename_i hc
    simp only [hc, ite_true, List.length_singleton] at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨e1, e2, e3, e4⟩ := hdr_byte (id - last) ty (by omega) h16
    refine (reads_byte h).bind ?_
    simp only [e4 h0, e1, e2, e3, Bool.false_eq_true, ite_false, beq_iff_eq, show ¬ (id - last = 0) by omega, pure_bind]
    refine hv.bind ?_
    rw [show last + (id - last) = id by omega]
    exact Reads.pure _
  · rename_i hc
    simp only [hc] at hv
    obtain ⟨e1, e2, _, e4⟩ := hdr_byte 0 ty (by omega) h16
    have z : (((0 : Nat).toUInt8 <<< 4) ||| ty) = ty := by simp
    rw [z] at e1 e2 e4
    refine (reads_byte h).bind ?_
    simp only [e4 h0, e1, e2, Bool.false_eq_true, ite_false, pure_bind]
    simp only [show ((0 : Nat).toUInt8.toNat == 0) = true from rfl, ite_true]
    refine (reads_varint hid h.tail).bind ?_
    rw [zigzag_roundtrip, Int.toNat_natCast]
    refine Reads.bind (v := v) (q := q) ?_ (Reads.pure _)
    simpa [Nat.add_assoc, Nat.add_comm 1] using hv

namespace W

theorem ctype_lt (w : W) : 0 < w.ctype ∧ w.ctype < 16 := by cases w <;> (simp only [ctype]; decide)
theorem fty_lt (w : W) : 0 < w.fty ∧ w.fty < 16 := by
  cases w with
  | bool b => cases b <;> decide
  | _ => exact ctype_lt _

theorem fieldHdr_pos (last id : Nat) (ty : UInt8) : 0 < (fieldHdr last id ty).length := by
  unfold fieldHdr; split <;> simp

theorem length_fields (fs : List (Nat × W)) : ∀ last, fs.length ≤ (bytesFields last fs).length := by
  induction fs with
  | nil => intro _; simp
  | cons f rest ih =>
    intro last
    obtain ⟨id, v⟩ := f
    rw [bytesFields_cons]
    have := ih id; have := fieldHdr_pos last id v.fty
    simp only [List.length_append, List.length_cons]; omega

mutual
/-- Valor que não é booleano (booleanos não têm bytes próprios num campo, e um byte numa lista). -/
theorem reads_val (w : W) (f : Nat) (b : ByteArray) (p : Nat) (hw : w.WF) (hb : ∀ x, w ≠ .bool x)
    (h : At b p (bytesVal w)) (hf : (bytesVal w).length ≤ f) :
    Reads b p (value (f + 1) w.ctype) w.toVal (p + (bytesVal w).length) := by
  cases w with
  | bool x => exact absurd rfl (hb x)
  | i32 v =>
    simp only [bytesVal, WF, toVal] at *
    refine Reads.bind (f := fun n => (pure (Val.int (Thrift.zigzag n)) : P Val)) (reads_varint hw h) ?_
    rw [zigzag_roundtrip]; exact Reads.pure _
  | i64 v =>
    simp only [bytesVal, WF, toVal] at *
    refine Reads.bind (f := fun n => (pure (Val.int (Thrift.zigzag n)) : P Val)) (reads_varint hw h) ?_
    rw [zigzag_roundtrip]; exact Reads.pure _
  | bin c =>
    simp only [bytesVal, WF, toVal] at *
    refine Reads.bind (f := fun n => (bytes n >>= fun x => pure (Val.bin x) : P Val)) (reads_varint hw h.left) ?_
    refine (reads_bytes h.right).bind ?_
    rw [List.length_append, ← Nat.add_assoc, Array.length_toList]; exact Reads.pure _
  | list et xs =>
    simp only [bytesVal, WF, toVal] at *
    show Reads b p (value (f + 1) 9) _ _
    rw [value_list]
    rw [List.length_append] at hf
    have L := fun acc s hp => reads_list xs.toList et f b (p + (listHdr et xs.size).length) acc s hw.2.2 h.right hp
    simp only [Array.length_toList] at L
    have hl := h.left
    unfold listHdr at hl hf L ⊢
    split at hl
    · rename_i hn
      simp only [hn, ite_true, List.length_singleton] at hf L ⊢
      obtain ⟨e1, e2, e3, _⟩ := hdr_byte xs.size et (by omega) hw.1
      refine (reads_byte hl).bind ?_
      have e5 : (xs.size.toUInt8 == 15) = false := by
        rw [beq_eq_false_iff_ne]; intro e
        have := congrArg UInt8.toNat e
        rw [e3] at this; simp at this; omega
      simp only [e1, e2, e3, e5, Bool.false_eq_true, ite_false, pure_bind]
      refine (L #[] 0 (by omega)).bind ?_
      simp only [Array.empty_append, List.length_append, List.length_singleton, ← Nat.add_assoc]
      exact Reads.pure _
    · rename_i hn
      simp only [hn, ite_false, List.length_cons] at hf L ⊢
      obtain ⟨e1, e2⟩ := long_hdr et hw.1
      refine (reads_byte hl).bind ?_
      simp only [e1, e2, beq_self_eq_true, ite_true]
      refine (reads_varint hw.2.1 hl.tail).bind ?_
      have := L #[] 0 (by omega)
      rw [show p + ((venc 10 xs.size).length + 1) = p + 1 + (venc 10 xs.size).length by omega] at this
      refine this.bind ?_
      simp only [Array.empty_append, List.length_append, List.length_cons]
      rw [show p + ((venc 10 xs.size).length + 1 + (bytesList xs.toList).length)
        = p + 1 + (venc 10 xs.size).length + (bytesList xs.toList).length by omega]
      exact Reads.pure _
  | struct fs =>
    simp only [bytesVal, WF, toVal] at *
    show Reads b p (value (f + 1) 12) _ _
    rw [value_struct]
    rw [List.length_append, List.length_singleton] at hf ⊢
    have := length_fields fs.toList 0
    have := reads_fields fs.toList 0 f b p #[] 0 f hw h (by omega) (by omega)
    simpa [Nat.add_assoc] using this
theorem reads_list (xs : List W) (et : UInt8) (f : Nat) (b : ByteArray) (p : Nat) (acc : Array Val) (s : Nat)
    (hw : WFs et xs) (h : At b p (bytesList xs)) (hf : (bytesList xs).length + 1 ≤ f) :
    Reads b p (forIn (List.range' s xs.length 1) acc (listBody f et)) (acc ++ (toVals xs).toArray)
      (p + (bytesList xs).length) := by
  cases xs with
  | nil => simp only [toVals, bytesList]; simp [Reads.pure]
  | cons x xs =>
    simp only [bytesList, WFs] at h hw hf
    rw [List.length_append] at hf
    rw [List.length_cons, List.range'_succ, List.forIn_cons]
    have R := reads_list xs et f b (p + (bytesVal x).length) (acc.push x.toVal) (s + 1) hw.2.2 h.right (by omega)
    have S : Reads b p (listBody f et s acc) (.yield (acc.push x.toVal)) (p + (bytesVal x).length) := by
      unfold listBody
      by_cases hx : ∃ y, x = .bool y
      · obtain ⟨y, rfl⟩ := hx
        have he : et = 1 := hw.1.symm
        subst he
        simp only [bytesVal] at h
        have := reads_byte h.left
        simp only [beq_self_eq_true, Bool.true_or, ite_true]
        refine this.bind ?_
        cases y <;> exact Reads.pure _
      · have hx : ∀ y, x ≠ .bool y := fun y e => hx ⟨y, e⟩
        obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
        have V := reads_val x f b p hw.2.1 hx h.left (by omega)
        have he : (et == 1 || et == 2) = false := by
          rw [← hw.1]; cases x <;> first | exact absurd rfl (hx _) | rfl
        simp only [he, Bool.false_eq_true, ite_false]
        rw [← hw.1]
        exact V.bind (Reads.pure _)
    refine S.bind ?_
    simp only [toVals, bytesList, List.length_append]
    have e : acc ++ (x.toVal :: toVals xs).toArray = acc.push x.toVal ++ (toVals xs).toArray := by simp
    rw [e, ← Nat.add_assoc]
    exact R
theorem reads_fields (fs : List (Nat × W)) (last f : Nat) (b : ByteArray) (p : Nat) (acc : Array (Nat × Val)) (s k : Nat)
    (hw : WFf fs) (h : At b p (bytesFields last fs ++ [0])) (hf : (bytesFields last fs).length + 1 ≤ f)
    (hk : fs.length + 1 ≤ k) :
    Reads b p (forIn (List.range' s k 1) ((none, acc, last) : FS) (fieldBody f) >>= finishStruct)
      (.struct (acc ++ (toFields fs).toArray)) (p + (bytesFields last fs).length + 1) := by
  obtain ⟨k, rfl⟩ : ∃ g, k = g + 1 := ⟨k - 1, by omega⟩
  rw [List.range'_succ, List.forIn_cons, bind_assoc]
  cases fs with
  | nil =>
    have S : Reads b p (fieldBody f s (none, acc, last)) (.done (some (.struct acc), acc, last)) (p + 1) := by
      refine (reads_byte (l := []) h).bind ?_
      exact Reads.pure _
    refine S.bind ?_
    have e : acc ++ (toFields []).toArray = acc := by simp [toFields]
    rw [e]
    exact Reads.pure _
  | cons x rest =>
    obtain ⟨id, v⟩ := x
    simp only [WFf] at hw
    rw [bytesFields_cons] at h hf ⊢
    simp only [List.length_append, List.length_cons, List.append_assoc] at h hf hk ⊢
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have hp := fieldHdr_pos last id v.fty
    have V : Reads b (p + (fieldHdr last id v.fty).length) (value (f + 1) v.fty) v.toVal
        (p + (fieldHdr last id v.fty).length + (match v with | .bool _ => [] | v => bytesVal v).length) := by
      have h2 := h.right.left
      cases v with
      | bool y => cases y <;> exact Reads.pure _
      | _ => exact reads_val _ f b _ hw.2.1 (by intro y e; cases e) h2 (by simp only at hf; omega)
    refine (fieldBody_reads (i := s) (acc := acc) hw.1 (fty_lt v).1 (fty_lt v).2 h.left V).bind ?_
    have R := reads_fields rest id (f + 1) b _ (acc.push (id, v.toVal)) (s + 1) k hw.2.2 h.right.right (by omega) (by omega)
    simp only
    have e : acc ++ (toFields ((id, v) :: rest)).toArray = acc.push (id, v.toVal) ++ (toFields rest).toArray := by
      simp [toFields]
    rw [e]
    simpa only [Nat.add_assoc] using R
end

theorem size_app (o : ByteArray) (l : List UInt8) : (app o l).size = o.size + l.length := by
  unfold app; rw [ByteArray.size_append]; rfl

/-- **Ida e volta do Thrift.** Uma struct que cabe no formato, gravada em qualquer posição de um
arquivo, é lida de volta igual, e a leitura para logo depois dela. -/
theorem readStruct_encode (pre suf : ByteArray) (fs : Array (Nat × W)) (h : (W.struct fs).WF) :
    readStruct (pre ++ encode (.struct fs) ++ suf) pre.size =
      .ok ((W.struct fs).toVal, pre.size + (encode (.struct fs)).size) := by
  have e1 : encode (.struct fs) = app .empty (bytesVal (.struct fs)) := writeVal_eq _ _ h
  have e2 : pre ++ encode (.struct fs) = app pre (bytesVal (.struct fs)) := by
    rw [e1]; apply ByteArray.ext; simp [app, ByteArray.data_append]
  have hA := At.mid pre suf (bytesVal (.struct fs))
  have hR := reads_val (.struct fs) ((app pre (bytesVal (.struct fs)) ++ suf).size - pre.size + 1) _ _ h
    (by intro x e; cases e) hA (by have := hA.1; omega)
  rw [e2, e1, size_app, show (ByteArray.empty).size = 0 from rfl, Nat.zero_add]
  unfold readStruct
  have hR : (value ((app pre (bytesVal (.struct fs)) ++ suf).size - pre.size + 2) 12).run
      ⟨app pre (bytesVal (.struct fs)) ++ suf, pre.size⟩ = _ := hR
  rw [hR]; rfl

end W
end Tabulean.Thrift
