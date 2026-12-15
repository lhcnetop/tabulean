import Tabulean.Api.Concat
import Tabulean.Api.Take

/-! # Repetir linhas

Os dois lados de um produto (`crossJoin`), sem lista de índices:

* `Cols.repeatEach cs r`: cada linha `r` vezes seguidas. Em largura fixa, um laço lê cada valor uma vez e o
  escreve `r` vezes (`Buf.repeatEach`).
* `Cols.tile cs k`: o bloco inteiro `k` vezes, copiado em bytes (`Cols.cat`). Um bloco pequeno é antes
  repetido até umas 4 mil linhas, para as cópias serem poucas. -/

namespace Tabulean

theorem div_lt_of_mul {n r : Nat} (j : Fin (n * r)) : j.val / r < n :=
  (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero fun h => by
    have := j.isLt; simp only [h, Nat.mul_zero] at this; omega)).mpr j.isLt

/-! ## Cada valor `r` vezes -/

namespace Buf
variable {α : Type} [Word α] {n r : Nat}

/-- Escreve `x = f i` mais `left` vezes a partir da posição `k`, e depois `f (i+1)`, … `r` vezes cada. -/
@[specialize] def repeatGo (f : Fin n → α) (nU rU mU : USize) (hn : nU.toNat = n) (hm : mU.toNat = n * r) (x : α) (i left k : USize)
    (a : ByteArray) (ha : a.size = n * r * Word.width α) (hus : a.size < USize.size) :
    {a' : ByteArray // a'.size = n * r * Word.width α} :=
  if h : k < mU then
    have hk : k.toNat < n * r := hm ▸ USize.lt_iff_toNat_lt.mp h
    let a' := Word.uwrite a k x ⟨idx_bound ha _ hk, hus⟩
    have ha' : a'.size = n * r * Word.width α := by simp only [a', Word.uwrite_eq, Word.size_write]; exact ha
    if left = 1 then
      if hi : i + 1 < nU then
        repeatGo f nU rU mU hn hm (f ⟨(i + 1).toNat, hn ▸ USize.lt_iff_toNat_lt.mp hi⟩) (i + 1) rU (k + 1) a' ha' (by rw [ha', ← ha]; exact hus)
      else ⟨a', ha'⟩
    else repeatGo f nU rU mU hn hm x i (left - 1) (k + 1) a' ha' (by rw [ha', ← ha]; exact hus)
  else ⟨a, ha⟩
termination_by n * r - k.toNat
decreasing_by all_goals rw [usize_toNat_succ k mU h]; omega

theorem repeatGo_eq (f : Fin n → α) (nU rU mU : USize) (hn : nU.toNat = n) (hr : rU.toNat = r) (hm : mU.toNat = n * r) (x : α) (i left k : USize)
    (a : ByteArray) (ha hus) (hi : i.toNat < n) (hx : x = f ⟨i.toNat, hi⟩) (h0 : 0 < left.toNat) (hl : left.toNat ≤ r)
    (hk : k.toNat + left.toNat = (i.toNat + 1) * r) :
    repeatGo f nU rU mU hn hm x i left k a ha hus = ufill (fun j : Fin (n * r) => f ⟨j.val / r, div_lt_of_mul j⟩) mU hm k a ha hus := by
  induction x, i, left, k, a, ha, hus using repeatGo.induct (f := f) (nU := nU) (rU := rU) (mU := mU) (hn := hn) (hm := hm) with
  | case1 x i k a ha hus h hkm a' ha' hi' ih =>
    have hs := usize_toNat_succ k mU h
    have his : (i + 1).toNat = i.toNat + 1 := usize_toNat_succ i nU (USize.lt_iff_toNat_lt.mpr (hn ▸ hi))
    have h1 : (1 : USize).toNat = 1 := by simp
    have e : k.toNat / r = i.toNat := by
      have : k.toNat = i.toNat * r + (r - 1) := by rw [Nat.succ_mul] at hk; omega
      rw [this, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    rw [repeatGo, dite_eq_left h, ite_eq_left rfl, dite_eq_left hi', ufill, dite_eq_left h]
    rw [ih (hn ▸ USize.lt_iff_toNat_lt.mp hi') rfl (by omega) (by omega) (by rw [hs, his, hr, Nat.succ_mul (i.toNat + 1)]; omega)]
    simp only [a', hx, e]
  | case2 x i k a ha hus h hkm a' ha' hi' =>
    have hs := usize_toNat_succ k mU h
    have his : (i + 1).toNat = i.toNat + 1 := usize_toNat_succ i nU (USize.lt_iff_toNat_lt.mpr (hn ▸ hi))
    have h1 : (1 : USize).toNat = 1 := by simp
    have e : k.toNat / r = i.toNat := by
      have : k.toNat = i.toNat * r + (r - 1) := by rw [Nat.succ_mul] at hk; omega
      rw [this, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    have hlast : n = i.toNat + 1 := by
      have : ¬ (i + 1).toNat < nU.toNat := fun h => hi' (USize.lt_iff_toNat_lt.mpr h)
      omega
    have hend : ¬ k + 1 < mU := fun h' => by
      have := USize.lt_iff_toNat_lt.mp h'
      rw [hs, hm, hlast] at this; omega
    rw [repeatGo, dite_eq_left h, ite_eq_left rfl, dite_eq_right hi', ufill, dite_eq_left h, ufill, dite_eq_right hend]
    simp only [hx, e]
  | case3 x i left k a ha hus h hkm a' ha' hl1 ih =>
    have hs := usize_toNat_succ k mU h
    have h1 : left.toNat ≠ 1 := fun e => hl1 (USize.toNat_inj.mp (by rw [e]; simp))
    have hd : (left - 1).toNat = left.toNat - 1 := by
      rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by simp; omega))]; simp
    have e : k.toNat / r = i.toNat := by
      have : k.toNat = i.toNat * r + (r - left.toNat) := by rw [Nat.succ_mul] at hk; omega
      rw [this, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
    rw [repeatGo, dite_eq_left h, ite_eq_right hl1, ufill, dite_eq_left h, ih hi hx (by omega) (by omega) (by omega)]
    simp only [a', hx, e]
  | case4 x i left k a ha hus h => rw [repeatGo, dite_eq_right h, ufill, dite_eq_right h]

/-- Cada palavra `r` vezes seguidas. -/
@[specialize] def repeatEach (b : Buf α n) (r : Nat) (h : n * r * Word.width α < USize.size) : Buf α (n * r) :=
  if h0 : 0 < n ∧ 0 < r then
    have hm : n * r < USize.size := lt_usize_of Word.width_pos h
    let x := repeatGo (n := n) (r := r) b.get (USize.ofNat n) (USize.ofNat r) (USize.ofNat (n * r))
      (toNat_ofNat_lt (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right n h0.2) hm)) (toNat_ofNat_lt hm) (b.get ⟨0, h0.1⟩) 0 (USize.ofNat r) 0
      (ByteArray.replicate (n * r * Word.width α) 0) (size_replicate _ _) (by rw [size_replicate]; exact h)
    ⟨x.1, x.2, by rw [x.2]; exact h⟩
  else ofFn (n * r) (fun j => b.get ⟨j.val / r, div_lt_of_mul j⟩) h

theorem get_repeatEach (b : Buf α n) (r : Nat) (h) (j : Fin (n * r)) : (b.repeatEach r h).get j = b.get ⟨j.val / r, div_lt_of_mul j⟩ := by
  have key : b.repeatEach r h = ofFn (n * r) (fun j => b.get ⟨j.val / r, div_lt_of_mul j⟩) h := by
    unfold repeatEach
    split
    · rename_i h0
      have hm : n * r < USize.size := lt_usize_of Word.width_pos h
      have hr : (USize.ofNat r).toNat = r := toNat_ofNat_lt (Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left r h0.1) hm)
      rw [ofFn_eq_ofFnU]
      unfold ofFnU
      simp only
      congr 2
      rw [repeatGo_eq _ _ _ _ _ hr _ _ _ _ _ _ _ _ (by simpa using h0.1) (by simp) (by omega) (by omega) (by simp [hr])]
    · rfl
  rw [key, get_ofFn]

end Buf

namespace Column
variable {t : DType} {n : Nat}

/-- Cada valor `r` vezes seguidas. O texto é copiado em bytes, em até `T` tarefas. -/
def repeatEach (c : Column t n) (r : Nat) (h : n * r * 8 < USize.size) (T : Nat) : Column t (n * r) :=
  let valid := c.valid.map fun v => v.gather (fun j => ⟨j.val / r, div_lt_of_mul j⟩) h
  match t, c with
  | .bool, c => ⟨Bitmap.gather c.data (fun j => ⟨j.val / r, div_lt_of_mul j⟩) h, valid⟩
  | .int32, c => ⟨Buf.repeatEach c.data r (by show _ * 4 < _; omega), valid⟩
  | .int64, c => ⟨Buf.repeatEach c.data r h, valid⟩
  | .float64, c => ⟨Buf.repeatEach c.data r h, valid⟩
  | .float32, c => ⟨Buf.repeatEach c.data r (by show _ * 4 < _; omega), valid⟩
  | .timestamp, c => ⟨Buf.repeatEach c.data r h, valid⟩
  | .date, c => ⟨Buf.repeatEach c.data r (by show _ * 4 < _; omega), valid⟩
  | .utf8, c => ⟨StrBuf.take c.data (fun j => ⟨j.val / r, div_lt_of_mul j⟩) (fun _ => true) h T, valid⟩

theorem get_repeatEach (c : Column t n) (r : Nat) (h) (T : Nat) (j : Fin (n * r)) :
    (c.repeatEach r h T).get j = c.get ⟨j.val / r, div_lt_of_mul j⟩ := by
  have key : ∀ (d : t.Store (n * r)), t.load d j = t.load c.data ⟨j.val / r, div_lt_of_mul j⟩ →
      (⟨d, c.valid.map fun v => v.gather (fun j => ⟨j.val / r, div_lt_of_mul j⟩) h⟩ : Column t (n * r)).get j =
        c.get ⟨j.val / r, div_lt_of_mul j⟩ := by
    intro d hd
    obtain ⟨cd, cv⟩ := c
    cases cv with
    | none => exact congrArg some hd
    | some v =>
      show (if (v.gather _ h).get j then some (t.load d j) else none) = if v.get _ then some (t.load cd _) else none
      rw [Bitmap.get_gather, hd]
  cases t with
  | bool => exact key _ (Bitmap.get_gather _ _ _ _)
  | int32 => exact key _ (congrArg UInt32.toInt32 (Buf.get_repeatEach _ _ _ _))
  | int64 => exact key _ (congrArg UInt64.toInt64 (Buf.get_repeatEach _ _ _ _))
  | float64 => exact key _ (congrArg Float.ofBits (Buf.get_repeatEach _ _ _ _))
  | float32 => exact key _ (congrArg Float32.ofBits (Buf.get_repeatEach _ _ _ _))
  | timestamp => exact key _ (congrArg (fun x : UInt64 => Timestamp.mk x.toInt64) (Buf.get_repeatEach _ _ _ _))
  | date => exact key _ (congrArg (fun x : UInt32 => Date.mk x.toInt32) (Buf.get_repeatEach _ _ _ _))
  | utf8 => exact key _ (StrBuf.load_take c.data _ _ h T j rfl)

end Column

namespace Cols

/-- Cada linha `r` vezes seguidas, uma coluna por tarefa se `T > 1`. -/
def repeatEach : {σ : Schema} → {n : Nat} → Cols σ n → (r : Nat) → n * r * 8 < USize.size → Nat → Cols σ (n * r)
  | [], _, .nil, _, _, _ => .nil
  | (_, t) :: _, _, .cons nm c rest, r, h, T =>
    if T ≤ 1 ∨ t = .utf8 then
      let c' := c.repeatEach r h T
      .cons nm c' (rest.repeatEach r h T)
    else
      let tk := Task.spawn fun _ => c.repeatEach r h 1
      let rest' := rest.repeatEach r h T
      .cons nm tk.get rest'

theorem row_repeatEach {σ : Schema} {n : Nat} (cs : Cols σ n) (r : Nat) (h) (T : Nat) (j : Fin (n * r)) :
    (cs.repeatEach r h T).row j = cs.row ⟨j.val / r, div_lt_of_mul j⟩ := by
  induction cs with
  | nil => rfl
  | cons nm c rest ih =>
    rw [repeatEach.eq_def]
    simp only
    split <;> (show (_, _) = _; rw [ih]; simp only [Task.spawn, Column.get_repeatEach]; rfl)

/-! ## O bloco inteiro `k` vezes -/

/-- `k` cópias de `cs`, coladas uma a uma. -/
def tileOnce {σ : Schema} {n : Nat} (cs : Cols σ n) (k : Nat) (h : k * n * 8 < USize.size) (par : Bool) : Cols σ (k * n) :=
  cat (List.replicate k ⟨n, cs⟩) (k * n) h par

theorem rows_tileOnce {σ : Schema} {n : Nat} (cs : Cols σ n) (k : Nat) (h) (par : Bool) :
    List.ofFn (cs.tileOnce k h par).row = (List.replicate k (List.ofFn cs.row)).flatten := by
  unfold tileOnce
  rw [rows_cat _ _ _ _ (by rw [List.map_replicate, List.sum_replicate_nat]; exact Nat.le_refl _), List.flatMap_replicate,
    List.take_of_length_le]
  simp [List.length_flatten]

theorem flatten_replicate_mul {β : Type} (l : List β) (a q : Nat) :
    (List.replicate a (List.replicate q l).flatten).flatten = (List.replicate (a * q) l).flatten := by
  induction a with
  | zero => simp
  | succ a ih => rw [List.replicate_succ, List.flatten_cons, ih, Nat.succ_mul, Nat.add_comm, ← List.replicate_append_replicate, List.flatten_append]

theorem getElem_flatten_replicate {β : Type} (l : List β) (k j : Nat) (h : j < (List.replicate k l).flatten.length) (h' : j % l.length < l.length) :
    (List.replicate k l).flatten[j] = l[j % l.length] := by
  induction k generalizing j with
  | zero => simp at h
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons]
    rw [List.getElem_append]
    split
    · rename_i hj; simp only [Nat.mod_eq_of_lt hj]
    · rename_i hj
      have e : (j - l.length) % l.length = j % l.length := (Nat.mod_eq_sub_mod (by omega)).symm
      rw [ih _ _ (by rw [e]; exact h')]
      simp only [e]

/-- O bloco inteiro `k` vezes, uma coluna por tarefa se `par`. -/
def tile {σ : Schema} {n : Nat} (cs : Cols σ n) (k : Nat) (h : k * n * 8 < USize.size) (par : Bool) : Cols σ (k * n) :=
  let q := 4096 / n + 1
  if hq : k ≤ q then cs.tileOnce k h par
  else
    have hb : q * n * 8 < USize.size := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 (Nat.mul_le_mul_right n (by omega))) h
    have hr : k % q * n * 8 < USize.size :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 8 (Nat.mul_le_mul_right n (Nat.mod_le k q))) h
    cat (List.replicate (k / q) ⟨q * n, cs.tileOnce q hb false⟩ ++ [⟨k % q * n, cs.tileOnce (k % q) hr false⟩]) (k * n) h par

theorem row_tile {σ : Schema} {n : Nat} (cs : Cols σ n) (k : Nat) (h) (par : Bool) (j : Fin (k * n)) (hj : j.val % n < n) :
    (cs.tile k h par).row j = cs.row ⟨j.val % n, hj⟩ := by
  have key : List.ofFn (cs.tile k h par).row = (List.replicate k (List.ofFn cs.row)).flatten := by
    unfold tile
    simp only
    split
    · exact rows_tileOnce ..
    · have hk : k / (4096 / n + 1) * (4096 / n + 1) + k % (4096 / n + 1) = k := by rw [Nat.mul_comm]; exact Nat.div_add_mod ..
      have hs : k / (4096 / n + 1) * ((4096 / n + 1) * n) + k % (4096 / n + 1) * n = k * n := by
        rw [← Nat.mul_assoc, ← Nat.add_mul, hk]
      rw [rows_cat _ _ _ _ (by simp only [List.map_append, List.map_replicate, List.sum_append, List.sum_replicate_nat, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil]; omega), List.flatMap_append, List.flatMap_replicate]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, rows_tileOnce]
      rw [flatten_replicate_mul, ← List.flatten_append, List.replicate_append_replicate, hk, List.take_of_length_le]
      simp [List.length_flatten]
  have hl : j.val < (List.replicate k (List.ofFn cs.row)).flatten.length := by rw [← key]; simp
  have a : (List.ofFn (cs.tile k h par).row)[j.val]'(by simp) = (cs.tile k h par).row j := by simp
  rw [← a]
  simp only [key]
  rw [getElem_flatten_replicate _ _ _ hl (by simpa using hj)]
  simp

end Cols
end Tabulean
