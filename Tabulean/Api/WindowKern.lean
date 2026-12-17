import Tabulean.Api.Partition
import Tabulean.Api.Take
import Tabulean.Compute.Shift

/-! # Janelas em buffers

As funções de janela sobre listas (`shiftList`, `cumGo`) e seus kernels. Um `WinKern f` calcula a coluna
inteira a partir da numeração das partições (`Parts`), sem montar a lista de nenhuma delas, e traz a
prova de que cada linha recebe o valor que `f` põe na posição dela:

* `WinKern.cumSum`: uma passada com a soma de cada partição num buffer (`Parts.scan`);
* `WinKern.over`: o kernel do `group_by` sobre os números das partições, e o agregado copiado para as
  linhas;
* `WinKern.shift`: a linha de origem de cada linha, achada por contagem e conferida. -/

namespace Tabulean

/-! ## As funções sobre listas -/

section Ops
variable {α : Type}

/-- Desloca `n` posições (negativo: para trás), completando com `none`. -/
def shiftList (n : Int) (xs : List (Option α)) : List (Option α) :=
  if 0 ≤ n then (List.replicate n.toNat none ++ xs).take xs.length
  else xs.drop (-n).toNat ++ List.replicate (min (-n).toNat xs.length) none

/-- **Especificação de `shift`**: a posição `i` recebe o valor da posição `i - n`, se existir. -/
theorem getElem?_shiftList (n : Int) (xs : List (Option α)) (i : Nat) (hi : i < xs.length) :
    (shiftList n xs)[i]? = some (if 0 ≤ (i : Int) - n then xs[((i : Int) - n).toNat]?.join else none) := by
  unfold shiftList
  split
  · rename_i hn
    rw [List.getElem?_take_of_lt hi, List.getElem?_append]
    simp only [List.length_replicate]
    by_cases h : i < n.toNat
    · rw [ite_eq_left h, ite_eq_right (by omega)]; simp [h]
    · rw [ite_eq_right h, ite_eq_left (by omega), show ((i : Int) - n).toNat = i - n.toNat by omega,
        List.getElem?_eq_getElem (by omega)]; rfl
  · rename_i hn
    rw [ite_eq_left (by omega), List.getElem?_append, show ((i : Int) - n).toNat = (-n).toNat + i by omega]
    simp only [List.length_drop, List.getElem?_drop]
    split
    · rw [List.getElem?_eq_getElem (by omega)]; rfl
    · rw [List.getElem?_eq_none (l := xs) (by omega), List.getElem?_replicate, ite_eq_left (by omega)]; rfl

/-- Soma acumulada a partir de `acc`; nulo fica nulo e não interrompe a soma. -/
def cumGo (add : α → α → α) : α → List (Option α) → Array (Option α) → Array (Option α)
  | _, [], out => out
  | acc, none :: xs, out => cumGo add acc xs (out.push none)
  | acc, some x :: xs, out => let a := add acc x; cumGo add a xs (out.push (some a))

theorem toList_cumGo (add : α → α → α) (acc : α) (xs : List (Option α)) (out : Array (Option α)) :
    (cumGo add acc xs out).toList = out.toList ++ (cumGo add acc xs #[]).toList := by
  induction xs generalizing acc out with
  | nil => simp [cumGo]
  | cons o xs ih =>
    cases o <;> (simp only [cumGo]; rw [ih, ih _ (#[].push _)]; simp)

/-- **Especificação de `cumSum`**: nulo onde a entrada é nula; nas outras posições, a soma, da
esquerda para a direita, dos valores não nulos até ali. -/
theorem getElem?_cumGo (add : α → α → α) (acc : α) (xs : List (Option α)) (i : Nat) :
    (cumGo add acc xs #[]).toList[i]? =
      xs[i]?.map (fun o => o.map fun _ => ((xs.take (i + 1)).filterMap id).foldl add acc) := by
  induction xs generalizing acc i with
  | nil => simp [cumGo]
  | cons o xs ih =>
    cases o <;> (simp only [cumGo]; rw [toList_cumGo]; cases i <;> simp [ih])

end Ops

/-! ## A partição de uma linha -/

namespace Parts
variable {n : Nat}

/-- Linhas da partição de `i`, em ordem. -/
def rows (p : Parts n) (i : Fin n) : List (Fin n) := (List.finRange n).filter (p.g · == p.g i)
/-- As que vêm antes de `i`. -/
def before (p : Parts n) (i : Fin n) : List (Fin n) := ((List.finRange n).take i.val).filter (p.g · == p.g i)

theorem rows_split (p : Parts n) (i : Fin n) : ∃ r, p.rows i = p.before i ++ i :: r := by
  refine ⟨((List.finRange n).drop (i.val + 1)).filter (p.g · == p.g i), ?_⟩
  have h : i.val < (List.finRange n).length := by simp
  unfold rows before
  conv => lhs; rw [← List.take_append_drop i.val (List.finRange n), List.drop_eq_getElem_cons h]
  rw [List.filter_append, List.filter_cons]; simp

theorem length_before_lt (p : Parts n) (i : Fin n) : (p.before i).length < (p.rows i).length := by
  obtain ⟨r, e⟩ := p.rows_split i; rw [e]; simp

theorem getElem?_rows (p : Parts n) (i : Fin n) : (p.rows i)[(p.before i).length]? = some i := by
  obtain ⟨r, e⟩ := p.rows_split i; rw [e]; simp

theorem take_rows (p : Parts n) (i : Fin n) : (p.rows i).take ((p.before i).length + 1) = p.before i ++ [i] := by
  obtain ⟨r, e⟩ := p.rows_split i; rw [e, List.take_append, List.take_of_length_le (by omega)]; simp

theorem rows_congr (p : Parts n) {i j : Fin n} (h : p.g i = p.g j) : p.rows i = p.rows j := by unfold rows; rw [h]

theorem length_rows_le (p : Parts n) (i : Fin n) : (p.rows i).length ≤ n := by
  have := List.length_filter_le (p.g · == p.g i) (List.finRange n); simpa [rows] using this

/-! ## Uma passada com estado por partição -/

section Scan
variable {α : Type} [Word α]

/-- O estado da partição `k` depois das primeiras `m` linhas. -/
def foldTo (p : Parts n) (step : α → Fin n → α) (init : α) (m k : Nat) : α :=
  (((List.finRange n).take m).filter (p.g · == k)).foldl step init

omit [Word α] in
theorem foldTo_succ (p : Parts n) (step : α → Fin n → α) (init : α) (i : Fin n) (k : Nat) :
    p.foldTo step init (i.val + 1) k = if p.g i = k then step (p.foldTo step init i.val k) i else p.foldTo step init i.val k := by
  unfold foldTo
  rw [List.take_add_one, List.getElem?_eq_getElem (by simp : i.val < (List.finRange n).length), List.filter_append, List.foldl_append]
  by_cases h : p.g i = k <;> simp [h]

theorem g_usize (p : Parts n) (i : Fin n) : ((p.gid.get i).toUSize).toNat = p.g i := by
  simp [g]

/-- Para cada linha, atualiza o estado da sua partição (em `st`) e o copia para `out`. -/
@[specialize] def scanGo (p : Parts n) (step : α → Fin n → α) (nU : USize) (hn : nU.toNat = n) (k : USize) (st out : ByteArray)
    (hs : st.size = p.ng * Word.width α) (hs' : st.size < USize.size)
    (ho : out.size = n * Word.width α) (ho' : out.size < USize.size) : Buf α p.ng × Buf α n :=
  if h : k < nU then
    have hk : k.toNat < n := hn ▸ USize.lt_iff_toNat_lt.mp h
    have hg : ((p.gid.get ⟨k.toNat, hk⟩).toUSize).toNat < p.ng := by rw [g_usize]; exact p.lt _
    let g := (p.gid.get ⟨k.toNat, hk⟩).toUSize
    let s := step (Word.uread st g ⟨Buf.idx_bound hs _ hg, hs'⟩) ⟨k.toNat, hk⟩
    scanGo p step nU hn (k + 1) (Word.uwrite st g s ⟨Buf.idx_bound hs _ hg, hs'⟩) (Word.uwrite out k s ⟨Buf.idx_bound ho _ hk, ho'⟩)
      (by rw [Word.uwrite_eq, Word.size_write]; exact hs) (by rw [Word.uwrite_eq, Word.size_write]; exact hs')
      (by rw [Word.uwrite_eq, Word.size_write]; exact ho) (by rw [Word.uwrite_eq, Word.size_write]; exact ho')
  else (⟨st, hs, hs'⟩, ⟨out, ho, ho'⟩)
termination_by n - k.toNat
decreasing_by rw [usize_toNat_succ k nU h]; omega

theorem scanGo_spec (p : Parts n) (step : α → Fin n → α) (init : α) (nU : USize) (hn : nU.toNat = n) (k : USize) (st out : ByteArray)
    (hs hs' ho ho') (hk : k.toNat ≤ n)
    (Hs : ∀ g < p.ng, Word.read st g = p.foldTo step init k.toNat g)
    (Ho : ∀ i : Fin n, i.val < k.toNat → Word.read out i.val = p.foldTo step init (i.val + 1) (p.g i)) :
    (∀ g, (p.scanGo step nU hn k st out hs hs' ho ho').1.get g = p.foldTo step init n g.val) ∧
    ∀ i, (p.scanGo step nU hn k st out hs hs' ho ho').2.get i = p.foldTo step init (i.val + 1) (p.g i) := by
  induction k, st, out, hs, hs', ho, ho' using scanGo.induct (p := p) (step := step) (hn := hn) with
  | case1 k st out hs hs' ho ho' h hk' hg g s ih =>
    rw [scanGo, dite_eq_left h]
    have e1 := usize_toNat_succ k nU h
    have eg : g.toNat = p.g ⟨k.toNat, hk'⟩ := p.g_usize _
    have es : s = p.foldTo step init (k.toNat + 1) (p.g ⟨k.toNat, hk'⟩) := by
      rw [p.foldTo_succ step init ⟨k.toNat, hk'⟩, ite_eq_left rfl]
      exact congrArg (step · _) ((Word.uread_eq ..).trans ((congrArg (Word.read st) eg).trans (Hs _ (p.lt _))))
    apply ih
    · omega
    · intro q hq
      rw [Word.uwrite_eq, e1, p.foldTo_succ step init ⟨k.toNat, hk'⟩]
      by_cases e : p.g ⟨k.toNat, hk'⟩ = q
      · subst e
        rw [ite_eq_left rfl, eg, Word.read_write_self _ _ _ (by rw [hs]; exact Nat.mul_le_mul_right _ hq) hs', es,
          p.foldTo_succ step init ⟨k.toNat, hk'⟩, ite_eq_left rfl]
      · rw [ite_eq_right e, Word.read_write_ne _ _ _ _ (by rw [eg]; exact e), Hs q hq]
    · intro i hi
      rw [Word.uwrite_eq]
      by_cases e : k.toNat = i.val
      · have ei : i = ⟨k.toNat, hk'⟩ := Fin.ext e.symm
        rw [← e, Word.read_write_self _ _ _ (by rw [ho]; exact Nat.mul_le_mul_right _ hk') ho', es, ei]
      · rw [Word.read_write_ne _ _ _ _ e, Ho i (by omega)]
  | case2 k st out hs hs' ho ho' h =>
    rw [scanGo, dite_eq_right h]
    have e : k.toNat = n := by
      have : ¬ k.toNat < nU.toNat := fun h' => h (USize.lt_iff_toNat_lt.mpr h')
      omega
    exact ⟨fun g => (Hs _ g.isLt).trans (congrArg (p.foldTo step init · g.val) e), fun i => Ho i (by omega)⟩

/-- Estado de cada partição no fim, e estado da partição de cada linha logo depois dela. -/
@[inline] def scan (p : Parts n) (step : α → Fin n → α) (init : α) (hw : Word.width α ≤ 8) (h : n * 8 < USize.size) :
    Buf α p.ng × Buf α n :=
  have h1 : p.ng * Word.width α < USize.size := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hw) p.small
  have h2 : n * Word.width α < USize.size := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hw) h
  let st : Buf α p.ng := Buf.ofFn p.ng (fun _ => init) h1
  p.scanGo step (USize.ofNat n) (toNat_ofNat_lt (by omega)) 0 st.bytes (ByteArray.replicate (n * Word.width α) 0)
    st.size_eq st.lt_usize (Buf.size_replicate _ _) (by rw [Buf.size_replicate]; exact h2)

theorem scan_spec (p : Parts n) (step : α → Fin n → α) (init : α) (hw : Word.width α ≤ 8) (h : n * 8 < USize.size) :
    (∀ g, (p.scan step init hw h).1.get g = p.foldTo step init n g.val) ∧
    ∀ i, (p.scan step init hw h).2.get i = p.foldTo step init (i.val + 1) (p.g i) := by
  unfold scan
  apply scanGo_spec p step init
  · simp
  · intro g hg
    have := Buf.get_ofFn (α := α) p.ng (fun _ => init) (Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hw) p.small) ⟨g, hg⟩
    rw [show ((0 : USize).toNat) = 0 by simp]
    exact this
  · intro i hi; simp at hi

theorem get_scan (p : Parts n) (step : α → Fin n → α) (init : α) (hw : Word.width α ≤ 8) (h : n * 8 < USize.size) (i : Fin n) :
    (p.scan step init hw h).2.get i = (p.before i ++ [i]).foldl step init := by
  rw [(p.scan_spec step init hw h).2 i, foldTo_succ, ite_eq_left rfl, List.foldl_append]; rfl

theorem get_scan_last (p : Parts n) (step : α → Fin n → α) (init : α) (hw : Word.width α ≤ 8) (h : n * 8 < USize.size) (i : Fin n) :
    (p.scan step init hw h).1.get ⟨p.g i, p.lt i⟩ = (p.rows i).foldl step init := by
  rw [(p.scan_spec step init hw h).1]
  unfold foldTo rows
  rw [List.take_of_length_le (by simp)]

end Scan
end Parts

/-! ## Kernels -/

/-- Calcula a janela `f` sobre uma coluna, dada a numeração das partições, com até `T` tarefas. `none`
quando não se aplica. -/
structure WinKern {t u : DType} (f : List (Option t.Val × Nat) → List (Option u.Val)) where
  /-- A coluna vem adiada porque `len` não precisa dela. -/
  run : {n : Nat} → (Unit → Column t n) → Parts n → n * 8 < USize.size → Nat → Option (Column u n)
  ok : ∀ {n : Nat} (c : Unit → Column t n) (p : Parts n) (h : n * 8 < USize.size) (T : Nat) (out : Column u n), run c p h T = some out →
    ∀ i, out.get i = ((f ((p.rows i).map fun r => ((c ()).get r, r.val)))[(p.before i).length]?).join
  /-- A janela sobre o frame todo, sem numeração. `none`: usa `run`. -/
  one : {n : Nat} → (Unit → Column t n) → n * 8 < USize.size → Nat → Option (Column u n) := fun _ _ _ => none
  oneOk : ∀ {n : Nat} (c : Unit → Column t n) (h : n * 8 < USize.size) (T : Nat) (out : Column u n), one c h T = some out →
    ∀ i, out.get i = ((f ((List.finRange n).map fun r => ((c ()).get r, r.val)))[i.val]?).join := by intro _ _ _ _ _ e; cases e

namespace WinKern

/-- Poucas linhas não pagam as tarefas. -/
def tasks (n T : Nat) : Nat := if n < GroupBy.minParRows then 1 else T

/-! ### Soma acumulada -/

/-- A soma acumulada sobre listas, como em `Expr.cumSum`. -/
abbrev cumF (t : DType) [NumT t] (vs : List (Option t.Val × Nat)) : List (Option t.Val) :=
  (cumGo NumT.add NumT.zero (vs.map (·.1)) #[]).toList

theorem cumF_at {t : DType} [NumT t] {n : Nat} (c : Column t n) (p : Parts n) (i : Fin n) :
    ((cumF t ((p.rows i).map fun r => (c.get r, r.val)))[(p.before i).length]?).join =
      (c.get i).map fun _ => ((p.before i ++ [i]).filterMap c.get).foldl NumT.add NumT.zero := by
  unfold cumF
  rw [getElem?_cumGo, List.map_map, List.getElem?_map, p.getElem?_rows, ← List.map_take, p.take_rows, List.filterMap_map]
  rfl

/-- O estado codificado segue a soma. -/
theorem foldl_code {α β : Type} {ι : Type} (dec : α → β) (add : β → β → β) (val : ι → Option β) (step : α → ι → α)
    (hst : ∀ s i, dec (step s i) = (val i).elim (dec s) (add (dec s))) (l : List ι) (s : α) :
    dec (l.foldl step s) = (l.filterMap val).foldl add (dec s) := by
  induction l generalizing s with
  | nil => rfl
  | cons x l ih =>
    rw [List.foldl_cons, ih, hst, List.filterMap_cons]
    cases val x <;> rfl

theorem cum_ok {t : DType} [NumT t] {α : Type} [Word α] {n : Nat} {c : Column t n} {p : Parts n} {h : n * 8 < USize.size}
    (dec : α → t.Val) (step : α → Fin n → α) (init : α) (hw : Word.width α ≤ 8)
    (hst : ∀ s i, dec (step s i) = (c.get i).elim (dec s) (NumT.add (dec s))) (h0 : dec init = NumT.zero)
    {out : Column t n} (hv : out.valid = c.valid) (hd : ∀ i, t.load out.data i = dec ((p.scan step init hw h).2.get i)) (i : Fin n) :
    out.get i = ((cumF t ((p.rows i).map fun r => (c.get r, r.val)))[(p.before i).length]?).join := by
  rw [cumF_at, Column.get_eq_validAt, hd, p.get_scan, foldl_code dec NumT.add c.get step hst, h0]
  have e : out.validAt i = c.validAt i := by unfold Column.validAt; rw [hv]
  rw [e, Column.get_eq_validAt]
  cases c.validAt i <;> rfl

@[inline] def addF (s x : UInt64) : UInt64 := (Float.ofBits s + Float.ofBits x).toBits

def cumF64 {n : Nat} (c : Column .float64 n) (p : Parts n) (h : n * 8 < USize.size) : Column .float64 n :=
  match c with
  | ⟨d, none⟩ => ⟨(p.scan (fun s i => addF s (Buf.get d i)) (Float.toBits 0) (Nat.le_refl 8) h).2, none⟩
  | ⟨d, some v⟩ => ⟨(p.scan (fun s i => if v.get i then addF s (Buf.get d i) else s) (Float.toBits 0) (Nat.le_refl 8) h).2, some v⟩

def cumI64 {n : Nat} (c : Column .int64 n) (p : Parts n) (h : n * 8 < USize.size) : Column .int64 n :=
  match c with
  | ⟨d, none⟩ => ⟨(p.scan (fun s i => s + Buf.get d i) (0 : UInt64) (Nat.le_refl 8) h).2, none⟩
  | ⟨d, some v⟩ => ⟨(p.scan (fun s i => if v.get i then s + Buf.get d i else s) (0 : UInt64) (Nat.le_refl 8) h).2, some v⟩

def cumI32 {n : Nat} (c : Column .int32 n) (p : Parts n) (h : n * 8 < USize.size) : Column .int32 n :=
  match c with
  | ⟨d, none⟩ => ⟨(p.scan (fun s i => s + Buf.get d i) (0 : UInt32) (by decide : 4 ≤ 8) h).2, none⟩
  | ⟨d, some v⟩ => ⟨(p.scan (fun s i => if v.get i then s + Buf.get d i else s) (0 : UInt32) (by decide : 4 ≤ 8) h).2, some v⟩

def cumU32 {n : Nat} (c : Column .uint32 n) (p : Parts n) (h : n * 8 < USize.size) : Column .uint32 n :=
  match c with
  | ⟨d, none⟩ => ⟨(p.scan (fun s i => s + Buf.get d i) (0 : UInt32) (by decide : 4 ≤ 8) h).2, none⟩
  | ⟨d, some v⟩ => ⟨(p.scan (fun s i => if v.get i then s + Buf.get d i else s) (0 : UInt32) (by decide : 4 ≤ 8) h).2, some v⟩

def cumU64 {n : Nat} (c : Column .uint64 n) (p : Parts n) (h : n * 8 < USize.size) : Column .uint64 n :=
  match c with
  | ⟨d, none⟩ => ⟨(p.scan (fun s i => s + Buf.get d i) (0 : UInt64) (Nat.le_refl 8) h).2, none⟩
  | ⟨d, some v⟩ => ⟨(p.scan (fun s i => if v.get i then s + Buf.get d i else s) (0 : UInt64) (Nat.le_refl 8) h).2, some v⟩

/-- O passo de `cum…` com máscara. -/
theorem step_mask {t : DType} {α : Type} {n : Nat} (d : t.Store n) (v : Bitmap n) (dec : α → t.Val) (add : t.Val → t.Val → t.Val)
    (f : α → Fin n → α) (hf : ∀ s i, dec (f s i) = add (dec s) (t.load d i)) (s : α) (i : Fin n) :
    dec (if v.get i then f s i else s) = ((Column.get ⟨d, some v⟩ i).elim (dec s) (add (dec s))) := by
  unfold Column.get; dsimp only
  cases v.get i
  · rfl
  · exact hf s i

/-- Kernel de `cumSum` para os tipos numéricos de armazenamento fixo. -/
def cumF64K : WinKern (cumF .float64) where
  run c p h _ := some (cumF64 (c ()) p h)
  ok c p h _ out e i := by
    cases e
    obtain ⟨d, v⟩ := c ()
    have hf : ∀ (s : UInt64) (i), Float.ofBits (addF s (Buf.get d i)) = Float.ofBits s + DType.load .float64 d i := fun s i => Float.ofBits_toBits _
    cases v with
    | none => exact cum_ok (c := ⟨d, none⟩) (out := cumF64 ⟨d, none⟩ p h) (p := p) (h := h) (t := .float64) Float.ofBits _ _ (Nat.le_refl 8) hf (Float.ofBits_toBits _) rfl (fun _ => rfl) i
    | some v =>
      exact cum_ok (c := ⟨d, some v⟩) (out := cumF64 ⟨d, some v⟩ p h) (p := p) (h := h) (t := .float64) Float.ofBits _ _ (Nat.le_refl 8)
        (step_mask (t := .float64) d v Float.ofBits (· + ·) _ hf) (Float.ofBits_toBits _) rfl (fun _ => rfl) i

def cumI64K : WinKern (cumF .int64) where
  run c p h _ := some (cumI64 (c ()) p h)
  ok c p h _ out e i := by
    cases e
    obtain ⟨d, v⟩ := c ()
    have hf : ∀ (s : UInt64) (i), (s + Buf.get d i).toInt64 = s.toInt64 + DType.load .int64 d i := fun s i => UInt64.toInt64_add ..
    cases v with
    | none => exact cum_ok (c := ⟨d, none⟩) (out := cumI64 ⟨d, none⟩ p h) (p := p) (h := h) (t := .int64) UInt64.toInt64 _ _ (Nat.le_refl 8) hf rfl rfl (fun _ => rfl) i
    | some v =>
      exact cum_ok (c := ⟨d, some v⟩) (out := cumI64 ⟨d, some v⟩ p h) (p := p) (h := h) (t := .int64) UInt64.toInt64 _ _ (Nat.le_refl 8)
        (step_mask (t := .int64) d v UInt64.toInt64 (· + ·) _ hf) rfl rfl (fun _ => rfl) i

def cumI32K : WinKern (cumF .int32) where
  run c p h _ := some (cumI32 (c ()) p h)
  ok c p h _ out e i := by
    cases e
    obtain ⟨d, v⟩ := c ()
    have hf : ∀ (s : UInt32) (i), (s + Buf.get d i).toInt32 = s.toInt32 + DType.load .int32 d i := fun s i => UInt32.toInt32_add ..
    cases v with
    | none => exact cum_ok (c := ⟨d, none⟩) (out := cumI32 ⟨d, none⟩ p h) (p := p) (h := h) (t := .int32) UInt32.toInt32 _ _ (by decide : 4 ≤ 8) hf rfl rfl (fun _ => rfl) i
    | some v =>
      exact cum_ok (c := ⟨d, some v⟩) (out := cumI32 ⟨d, some v⟩ p h) (p := p) (h := h) (t := .int32) UInt32.toInt32 _ _ (by decide : 4 ≤ 8)
        (step_mask (t := .int32) d v UInt32.toInt32 (· + ·) _ hf) rfl rfl (fun _ => rfl) i

def cumU32K : WinKern (cumF .uint32) where
  run c p h _ := some (cumU32 (c ()) p h)
  ok c p h _ out e i := by
    cases e
    obtain ⟨d, v⟩ := c ()
    have hf : ∀ (s : UInt32) (i), s + Buf.get d i = s + DType.load .uint32 d i := fun s i => rfl
    cases v with
    | none => exact cum_ok (c := ⟨d, none⟩) (out := cumU32 ⟨d, none⟩ p h) (p := p) (h := h) (t := .uint32) id _ _ (by decide : 4 ≤ 8) hf rfl rfl (fun _ => rfl) i
    | some v =>
      exact cum_ok (c := ⟨d, some v⟩) (out := cumU32 ⟨d, some v⟩ p h) (p := p) (h := h) (t := .uint32) id _ _ (by decide : 4 ≤ 8)
        (step_mask (t := .uint32) d v id (· + ·) _ hf) rfl rfl (fun _ => rfl) i

def cumU64K : WinKern (cumF .uint64) where
  run c p h _ := some (cumU64 (c ()) p h)
  ok c p h _ out e i := by
    cases e
    obtain ⟨d, v⟩ := c ()
    have hf : ∀ (s : UInt64) (i), s + Buf.get d i = s + DType.load .uint64 d i := fun s i => rfl
    cases v with
    | none => exact cum_ok (c := ⟨d, none⟩) (out := cumU64 ⟨d, none⟩ p h) (p := p) (h := h) (t := .uint64) id _ _ (Nat.le_refl 8) hf rfl rfl (fun _ => rfl) i
    | some v =>
      exact cum_ok (c := ⟨d, some v⟩) (out := cumU64 ⟨d, some v⟩ p h) (p := p) (h := h) (t := .uint64) id _ _ (Nat.le_refl 8)
        (step_mask (t := .uint64) d v id (· + ·) _ hf) rfl rfl (fun _ => rfl) i

/-! ### Agregado repetido na partição -/

/-- O agregado da partição em cada posição dela, como em `AggExpr.over`. -/
abbrev overF {t u : DType} (f : List (Option t.Val × Nat) → Option u.Val) (vs : List (Option t.Val × Nat)) : List (Option u.Val) :=
  let v := f vs; List.replicate vs.length v

/-- A numeração como coluna, sem cópia. -/
@[inline] def gidCol {n : Nat} (p : Parts n) : Column .int32 n := ⟨p.gid, none⟩

theorem grp_gidCol {n : Nat} (p : Parts n) (j : Nat) (h : j < (grp (gidCol p)).length) :
    (grp (gidCol p))[j].2 = (List.finRange n).filter (p.g · == p.g (grp (gidCol p))[j].1) := by
  have hk : ∀ i j, ((gidCol p).get i == (gidCol p).get j) = (p.g i == p.g j) := fun i j => by
    show ((p.gid.get i).toInt32 == (p.gid.get j).toInt32) = _
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    unfold Parts.g
    exact ⟨fun e => by rw [← UInt32.toUInt32_toInt32 (p.gid.get i), e, UInt32.toUInt32_toInt32],
      fun e => by rw [UInt32.toNat_inj.mp e]⟩
  have e := (groupList_grp (gidCol p) p.g hk).symm.trans (groupList_eq p.g (List.finRange n))
  have hm : (p.g (grp (gidCol p))[j].1, (grp (gidCol p))[j].2) ∈ (grp (gidCol p)).map fun q => (p.g q.1, q.2) :=
    List.mem_map.mpr ⟨_, List.getElem_mem h, rfl⟩
  rw [e] at hm
  obtain ⟨k, _, e⟩ := List.mem_map.mp hm
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp only at e1 e2
  rw [← e2, e1]

/-- A tabela do kernel para os números das partições, com o que ela diz de cada uma. -/
def overTab {t u : DType} {f : List (Option t.Val × Nat) → Option u.Val} (kr : Kern f) {n : Nat} (hn : KernelFits n)
    (c : Unit → Column t n) (p : Parts n) (T : Nat) :
    Option { g : GroupAgg n // (∃ op w, GroupOf (gidCol p) op w g) ∧ ∀ j (h : j < (grp (gidCol p)).length),
      kr.kind.Sees ((grp (gidCol p))[j].2.map fun r => ((c ()).get r, r.val)) (g.raw j 3) (g.raw j 4) } :=
  match hk : kr.kind with
  | .none =>
    match hg : (gidCol p).groupAggLen T with
    | none => none
    | some g => some ⟨g, ⟨_, _, groupAggLen_spec _ hn _ _ hg⟩, fun _ _ => trivial⟩
  | kd =>
    match hg : tabOf (gidCol p) kd.pass (c ()) T with
    | none => none
    | some g =>
      have G := tabOf_spec _ hn _ _ _ _ hg
      some ⟨g, ⟨_, _, G⟩, fun j hj => by
        have := KernIn.sees_of_serves kd.pass kd kd.serves_pass ((grp (gidCol p))[j].2.map fun r => ((c ()).get r, r.val))
        have hp : kd.pass.pair ((grp (gidCol p))[j].2.map fun r => ((c ()).get r, r.val)) = (g.raw j 3, g.raw j 4) := by
          rw [G.st _ hj, KernIn.pair, List.map_map]; rfl
        rwa [hp] at this⟩

def overRun {t u : DType} {f : List (Option t.Val × Nat) → Option u.Val} (kr : Kern f) {n : Nat} (c : Unit → Column t n) (p : Parts n)
    (h : n * 8 < USize.size) (T : Nat) : Option (Column u n) :=
  if hn : KernelFits n then
    let T := tasks n T
    match overTab kr hn c p T with
    | none => none
    | some r =>
      let g := r.1
      if g.ng == p.ng && allRows (n := p.ng) (fun j =>
          let r := (g.raw j.val 1).toNat
          if hr : r < n then p.g ⟨r, hr⟩ == j.val else false) 1 then
        let val (j : Nat) : Option u.Val := kr.out (g.raw j 2) (g.raw j 3) (g.raw j 4)
        let vs : Column u p.ng :=
          if allRows (n := p.ng) (fun j => (val j.val).isSome) 1 then Column.ofFnDense p.ng (fun j => (val j.val).getD default) p.small
          else Column.ofFn p.ng (fun j => val j.val) p.small
        some (vs.gather (fun i => ⟨p.g i, p.lt i⟩) h)
      else none
  else none

theorem overRun_ok {t u : DType} {f : List (Option t.Val × Nat) → Option u.Val} (kr : Kern f) {n : Nat} (c : Unit → Column t n) (p : Parts n)
    (h : n * 8 < USize.size) (T : Nat) (out : Column u n) (e : overRun kr c p h T = some out) (i : Fin n) :
    out.get i = ((overF f ((p.rows i).map fun r => ((c ()).get r, r.val)))[(p.before i).length]?).join := by
  have hr : ((overF f ((p.rows i).map fun r => ((c ()).get r, r.val)))[(p.before i).length]?).join = f ((p.rows i).map fun r => ((c ()).get r, r.val)) := by
    unfold overF
    rw [List.getElem?_replicate, ite_eq_left (by simpa using p.length_before_lt i)]; rfl
  rw [hr]
  unfold overRun at e
  split at e
  case isFalse => cases e
  rename_i hn
  simp only at e
  split at e
  · cases e
  rename_i r _
  obtain ⟨g, hG, hS⟩ := r
  split at e
  case isFalse => cases e
  rename_i hc
  cases e
  obtain ⟨hng, hall⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨_, _, G⟩ := hG
  have hj : p.g i < (grp (gidCol p)).length := by rw [← G.ng, beq_iff_eq.mp hng]; exact p.lt i
  have hfirst : p.g (grp (gidCol p))[p.g i].1 = p.g i := by
    have := allRows_spec _ _ hall ⟨p.g i, p.lt i⟩
    simp only [G.first _ hj] at this
    have e64 : (UInt64.ofNat (grp (gidCol p))[p.g i].1.val).toNat = (grp (gidCol p))[p.g i].1.val :=
      UInt64.toNat_ofNat_of_lt' (by have := (grp (gidCol p))[p.g i].1.isLt; have := hn.2; show _ < 2 ^ 64; omega)
    simp only [e64] at this
    rw [dite_eq_left (grp (gidCol p))[p.g i].1.isLt] at this
    exact beq_iff_eq.mp this
  have hrows : (grp (gidCol p))[p.g i].2 = p.rows i := by rw [grp_gidCol, hfirst]; rfl
  have hval : f ((p.rows i).map fun r => ((c ()).get r, r.val)) = kr.out (g.raw (p.g i) 2) (g.raw (p.g i) 3) (g.raw (p.g i) 4) := by
    rw [kr.ok _ (by have := p.length_rows_le i; have := hn.2; simp only [List.length_map]; omega) (g.raw (p.g i) 3) (g.raw (p.g i) 4)
      (by have := hS _ hj; rwa [hrows] at this), G.len _ hj, hrows, List.length_map]
  rw [Column.get_gather, hval]
  split
  · rename_i hs
    have := allRows_spec _ _ hs ⟨p.g i, p.lt i⟩
    rw [Column.get_ofFnDense, u.canon_id]
    simp only at this ⊢
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp this
    rw [hx]; rfl
  · rw [Column.get_ofFn, show u.canon = id from funext u.canon_id, Option.map_id]; rfl

def over {t u : DType} {f : List (Option t.Val × Nat) → Option u.Val} (kr : Kern f) : WinKern (overF f) where
  run := overRun kr
  ok c p h T out e i := overRun_ok kr c p h T out e i

/-! ### Deslocamento -/

/-- Posição de cada linha na sua partição, a partir de 1, e tamanho de cada partição. -/
@[inline] def counts {n : Nat} (p : Parts n) (h : n * 8 < USize.size) : Buf UInt32 p.ng × Buf UInt32 n :=
  p.scan (fun (s : UInt32) _ => s + 1) 0 (by decide : 4 ≤ 8) h

theorem foldl_count {n : Nat} (h32 : n < 2 ^ 32) (l : List (Fin n)) (hl : l.length ≤ n) :
    (l.foldl (fun (s : UInt32) _ => s + 1) 0).toNat = l.length := by
  have : ∀ (l : List (Fin n)) (s : UInt32), l.foldl (fun (s : UInt32) _ => s + 1) s = s + UInt32.ofNat l.length := by
    intro l
    induction l with
    | nil => intro s; simp
    | cons x l ih => intro s; rw [List.foldl_cons, ih, List.length_cons, UInt32.ofNat_add, UInt32.add_assoc, UInt32.add_comm 1]; rfl
  rw [this, UInt32.zero_add]
  exact UInt32.toNat_ofNat_of_lt' (by show _ < 2 ^ 32; omega)

theorem counts_pos {n : Nat} (p : Parts n) (h) (h32 : n < 2 ^ 32) (i : Fin n) : ((counts p h).2.get i).toNat = (p.before i).length + 1 := by
  unfold counts
  rw [p.get_scan, foldl_count h32] <;> have := p.length_before_lt i <;> have := p.length_rows_le i <;> simp <;> omega

theorem counts_size {n : Nat} (p : Parts n) (h) (h32 : n < 2 ^ 32) (i : Fin n) : ((counts p h).1.get ⟨p.g i, p.lt i⟩).toNat = (p.rows i).length := by
  unfold counts
  rw [p.get_scan_last, foldl_count h32 _ (p.length_rows_le i)]

/-- Para cada linha, a que está `k` antes na sua partição (`n` se não houver). As linhas são postas em ordem de partição
(contagem) num buffer de 4 bytes por linha, e as origens são lidas dele em `T` tarefas. Sem prova: `shiftOk` confere. -/
def shiftSrc {n : Nat} (p : Parts n) (size : Buf UInt32 p.ng) (pos : Buf UInt32 n) (k : Int) (h : n * 8 < USize.size) (T : Nat) :
    Buf UInt32 n := Id.run do
  let mut start := Raw.zeros32 p.ng
  let mut s : UInt32 := 0
  for hg : g in [0:p.ng] do
    start := Raw.wr32 start (USize.ofNat g) s
    s := s + size.get ⟨g, hg.2.1⟩
  let mut perm := Raw.zeros32 n
  for hi : i in [0:n] do
    let i : Fin n := ⟨i, hi.2.1⟩
    perm := Raw.wr32 perm (Raw.rd32 start (p.gid.get i).toUSize + pos.get i - 1).toUSize i.val.toUInt32
  let up := k.toNat
  let down := (-k).toNat
  let none := n.toUInt32
  return Buf.ofFnT n (fun i =>
    let q := (pos.get i).toNat + down
    if up < q && q - up ≤ (size.get ⟨p.g i, p.lt i⟩).toNat then
      Raw.rd32 perm (Raw.rd32 start (p.gid.get i).toUSize + (q - up - 1).toUInt32).toUSize
    else none) (by show n * 4 < _; omega) T

/-- A origem `s` da linha `i` está certa? -/
@[inline] def shiftOk {n : Nat} (p : Parts n) (size : Buf UInt32 p.ng) (pos : Buf UInt32 n) (up down : Nat) (i : Fin n) (s : Nat) : Bool :=
  if hs : s < n then p.g ⟨s, hs⟩ == p.g i && (pos.get ⟨s, hs⟩).toNat + up == (pos.get i).toNat + down
  else (pos.get i).toNat + down ≤ up || up + (size.get ⟨p.g i, p.lt i⟩).toNat < (pos.get i).toNat + down

/-- A coluna com a linha `ix j` na posição `j`, e nulo onde `ix j` não é linha. Texto é copiado em bytes. -/
@[inline] def takeBy {t : DType} {n : Nat} (c : Column t n) (ix : Fin n → Nat) (h : n * 8 < USize.size) (T : Nat) : Column t n :=
  if t = .utf8 then c.takeOpt (Array.ofFn ix) (by simp) h T
  else c.gatherOpt (fun j => let s := ix j; if hs : s < n then ⟨s, hs⟩ else j) (fun j => decide (ix j < n)) h

theorem get_takeBy {t : DType} {n : Nat} (c : Column t n) (ix : Fin n → Nat) (h) (T : Nat) (j : Fin n) :
    (takeBy c ix h T).get j = if hv : ix j < n then c.get ⟨ix j, hv⟩ else none := by
  unfold takeBy
  split
  · rw [Column.get_takeOpt]; simp only [Array.getElem_ofFn]
  · rw [Column.get_gatherOpt]
    by_cases hv : ix j < n
    · simp only [hv, decide_true, ite_true, dite_true]
    · simp only [hv, decide_false, Bool.false_eq_true, ite_false, dite_false]

theorem rows_one {n : Nat} {p : Parts n} (h1 : p.ng = 1) (i : Fin n) : p.rows i = List.finRange n ∧ (p.before i).length = i.val := by
  have e : ∀ j, p.g j = p.g i := fun j => by have := p.lt j; have := p.lt i; unfold Parts.g; omega
  unfold Parts.rows Parts.before
  rw [List.filter_eq_self.mpr fun x _ => by rw [e x]; simp, List.filter_eq_self.mpr fun x _ => by rw [e x]; simp]
  refine ⟨rfl, ?_⟩
  rw [List.length_take, List.length_finRange]; omega

def shiftRun {t : DType} (k : Int) {n : Nat} (c : Column t n) (p : Parts n) (h : n * 8 < USize.size) (T : Nat) : Option (Column t n) :=
  if p.ng = 1 then
    let up := k.toNat
    let down := (-k).toNat
    some (takeBy c (fun i => let q := i.val + down; if up ≤ q then q - up else n) h (tasks n T))
  else if n < 2 ^ 32 then
    let T := tasks n T
    let cs := counts p h
    let size := cs.1
    let pos := cs.2
    let src := shiftSrc p size pos k h T
    let up := k.toNat
    let down := (-k).toNat
    if allRows (n := n) (fun i => shiftOk p size pos up down i (src.get i).toNat) T then some (takeBy c (fun i => (src.get i).toNat) h T) else none
  else none

theorem shiftRun_ok {t : DType} (k : Int) {n : Nat} (c : Column t n) (p : Parts n) (h : n * 8 < USize.size) (T : Nat) (out : Column t n)
    (e : shiftRun k c p h T = some out) (i : Fin n) :
    out.get i = ((shiftList k (((p.rows i).map fun r => (c.get r, r.val)).map (·.1)))[(p.before i).length]?).join := by
  have hlt := p.length_before_lt i
  rw [List.map_map, getElem?_shiftList _ _ _ (by simpa using hlt)]
  unfold shiftRun at e
  split at e
  · rename_i h1
    cases e
    obtain ⟨r1, r2⟩ := rows_one h1 i
    rw [get_takeBy, r1, r2]
    by_cases hq : 0 ≤ (i.val : Int) - k
    · have e1 : ((i.val : Int) - k).toNat = i.val + (-k).toNat - k.toNat := by omega
      rw [ite_eq_left hq, e1, List.getElem?_map]
      simp only [show k.toNat ≤ i.val + (-k).toNat by omega, ite_true]
      by_cases hv : i.val + (-k).toNat - k.toNat < n
      · rw [dite_eq_left hv, List.getElem?_eq_getElem (by simpa using hv)]; simp
      · rw [dite_eq_right hv, List.getElem?_eq_none (by simpa using hv)]; rfl
    · rw [ite_eq_right hq, dite_eq_right (by rw [ite_eq_right (by omega)]; omega)]; rfl
  split at e
  case isFalse => cases e
  rename_i h32
  simp only at e
  split at e
  case isFalse => cases e
  rename_i hall
  cases e
  have H := allRows_spec _ _ hall i
  rw [get_takeBy]
  generalize ((shiftSrc p (counts p h).1 (counts p h).2 k h (tasks n T)).get i).toNat = s at H ⊢
  unfold shiftOk at H
  rw [counts_pos p h h32, counts_size p h h32] at H
  show _ = if 0 ≤ ((p.before i).length : Int) - k then _ else none
  by_cases hsn : s < n
  · rw [dite_eq_left hsn] at H ⊢
    rw [counts_pos p h h32] at H
    obtain ⟨hg, hp⟩ := Bool.and_eq_true_iff.mp H
    have hg := beq_iff_eq.mp hg
    have hp := beq_iff_eq.mp hp
    rw [ite_eq_left (by omega), List.getElem?_map, ← p.rows_congr hg,
      show (((p.before i).length : Int) - k).toNat = (p.before ⟨s, hsn⟩).length by omega, p.getElem?_rows]; rfl
  · rw [dite_eq_right hsn] at H ⊢
    simp only [Bool.or_eq_true, decide_eq_true_eq] at H
    split
    · rw [List.getElem?_eq_none (by rw [List.length_map]; omega)]; rfl
    · rfl

/-- O deslocamento do frame todo, por cópia de bytes. -/
theorem get_shiftOne {t : DType} (k : Int) {n : Nat} (c : Column t n) (h : n * 8 < USize.size) (i : Fin n) :
    (c.shiftWin k.toNat (-k).toNat 0 n h).get i = if 0 ≤ (i.val : Int) - k then (((List.finRange n).map c.get)[((i.val : Int) - k).toNat]?).join else none := by
  rw [Column.get_shiftWin]
  simp only [Nat.mul_zero, Nat.zero_add]
  by_cases hq : 0 ≤ (i.val : Int) - k
  · have e1 : ((i.val : Int) - k).toNat = i.val + (-k).toNat - k.toNat := by omega
    rw [ite_eq_left hq, e1, List.getElem?_map]
    by_cases hv : i.val + (-k).toNat - k.toNat < n
    · rw [dite_eq_left ⟨by omega, hv⟩, List.getElem?_eq_getElem (by simpa using hv)]; simp
    · rw [dite_eq_right (by omega), List.getElem?_eq_none (by simpa using hv)]; rfl
  · rw [ite_eq_right hq, dite_eq_right (by omega)]

def shift {t : DType} (k : Int) : WinKern (t := t) (u := t) (fun vs => shiftList k (vs.map (·.1))) where
  run c := shiftRun k (c ())
  ok c p h T out e i := shiftRun_ok k (c ()) p h T out e i
  one {n} c h _ := some ((c ()).shiftWin k.toNat (-k).toNat 0 n h)
  oneOk c h _ out e i := by
    cases e
    rw [List.map_map, getElem?_shiftList _ _ _ (by simp), get_shiftOne]; rfl

/-! ### Qualquer função, pelas listas -/

/-- As linhas de cada partição, em listas: percorre de trás para a frente. -/
def rowLists {n : Nat} (p : Parts n) : (k : Nat) → k ≤ n → Array (List (Fin n)) → Array (List (Fin n))
  | 0, _, gs => gs
  | k + 1, h, gs => rowLists p k (by omega) (gs.modify (p.g ⟨k, h⟩) (⟨k, h⟩ :: ·))

theorem rowLists_spec {n : Nat} (p : Parts n) (k : Nat) (h : k ≤ n) (gs : Array (List (Fin n)))
    (H : ∀ j < p.ng, gs[j]? = some (((List.finRange n).drop k).filter (p.g · == j))) :
    ∀ j < p.ng, (rowLists p k h gs)[j]? = some ((List.finRange n).filter (p.g · == j)) := by
  induction k generalizing gs with
  | zero => intro j hj; rw [rowLists, H j hj, List.drop_zero]
  | succ k ih =>
    apply ih
    intro j hj
    rw [Array.getElem?_modify, H j hj, List.drop_eq_getElem_cons (i := k) (by rw [List.length_finRange]; exact h), List.filter_cons]
    by_cases e : p.g ⟨k, h⟩ = j <;> simp [e]

/-- Calcula `f` uma vez por partição e distribui pelas posições. Serve a qualquer `f`. -/
def listsRun {t u : DType} (f : List (Option t.Val × Nat) → List (Option u.Val)) {n : Nat} (c : Column t n) (p : Parts n)
    (h : n * 8 < USize.size) : Option (Column u n) :=
  if n < 2 ^ 32 then
    let pos := (counts p h).2
    let res : Array (Array (Option u.Val)) :=
      (rowLists p n (Nat.le_refl _) (Array.replicate p.ng [])).map fun l => (f (l.map fun r => (c.get r, r.val))).toArray
    some (Column.ofFn n (fun i => match res[p.g i]? with | some a => (a[(pos.get i).toNat - 1]?).join | none => none) h)
  else none

def lists {t u : DType} (f : List (Option t.Val × Nat) → List (Option u.Val)) : WinKern f where
  run c p h _ := listsRun f (c ()) p h
  ok c p h T out e i := by
    unfold listsRun at e
    split at e
    case isFalse => cases e
    rename_i h32
    cases e
    have e := rowLists_spec p _ (Nat.le_refl _) (Array.replicate p.ng []) (by intro j hj; rw [List.drop_of_length_le (by simp)]; simp [hj]) (p.g i) (p.lt i)
    rw [Column.get_ofFn, show u.canon = id from funext u.canon_id, Option.map_id, counts_pos p h h32, Array.getElem?_map, e]
    simp [Parts.rows]

/-- Um kernel que pode recusar, com `lists` no lugar dele quando recusa. -/
def orLists {t u : DType} {f : List (Option t.Val × Nat) → List (Option u.Val)}
    (run : {n : Nat} → Column t n → Parts n → n * 8 < USize.size → Nat → Option (Column u n))
    (ok : ∀ {n : Nat} (c : Column t n) (p : Parts n) (h : n * 8 < USize.size) (T : Nat) (out : Column u n), run c p h T = some out →
      ∀ i, out.get i = ((f ((p.rows i).map fun r => (c.get r, r.val)))[(p.before i).length]?).join) : WinKern f where
  run c p h T := let c := c (); match run c p h T with
    | some out => some out
    | none => (lists f).run (fun _ => c) p h T
  ok c p h T out e i := by
    simp only at e
    split at e
    · rename_i hr; cases e; exact ok _ p h T _ hr i
    · exact (lists f).ok (fun _ => c ()) p h T out e i

end WinKern

/-- Tipos cuja soma acumulada tem kernel. Todo tipo numérico tem a instância; a de prioridade baixa diz
que não há kernel, e a soma segue pelas listas. -/
class CumT (t : DType) [NumT t] where
  kern : Option (WinKern (WinKern.cumF t))

instance (priority := low) {t : DType} [NumT t] : CumT t := ⟨none⟩
instance : CumT .float64 := ⟨some WinKern.cumF64K⟩
instance : CumT .int64 := ⟨some WinKern.cumI64K⟩
instance : CumT .int32 := ⟨some WinKern.cumI32K⟩
instance : CumT .uint32 := ⟨some WinKern.cumU32K⟩
instance : CumT .uint64 := ⟨some WinKern.cumU64K⟩

end Tabulean
