import Tabulean.Compute.ChainOne

/-! # Join em que o lado esquerdo é bem menor

A tabela do join (`Chain.build`) guarda o lado direito, e montá-la é um laço só. Quando o lado esquerdo é bem menor, quase todas as linhas
direitas não têm par, e guardá-las é trabalho perdido. Aqui um mapa de bits marca os hashes das linhas esquerdas, e só as direitas de hash
marcado entram na tabela. Achá-las é um passo em paralelo (`selIdxT`), e a ordem do resultado não muda: elas seguem em ordem.

Um bit marcado por engano só custa uma linha a mais na tabela. O contrário não acontece (`tem_marcas`): uma linha com par nunca fica fora.

`menor` escolhe o caminho, e `Covers` é o que ele garante: as linhas que restam têm os mesmos pares. -/

namespace Tabulean
open Raw

namespace Chain
variable {K : Type} {nl nr : Nat}

/-! ## O mapa de bits -/

/-- O bit de um hash na palavra dele. Os 6 bits usados não entram em `slot`. -/
@[inline] def bit (h : UInt64) : UInt64 := (1 : UInt64) <<< (mix h >>> 58)

/-- Marca o hash `h`. -/
@[inline] def marca (mask : USize) (a : ByteArray) (h : UInt64) : ByteArray :=
  let w := slot mask h
  let x := rd64 a w
  wr64 a w (x ||| bit h)

/-- O hash `h` está marcado? -/
@[inline] def tem (mask : USize) (a : ByteArray) (h : UInt64) : Bool := rd64 a (slot mask h) &&& bit h == bit h

/-- Palavras do mapa: ao menos 16 bits por linha, até 2^30 bits. -/
def palavras (n : Nat) : Nat := min (buckets (n / 4)) (2 ^ 24)

/-- O mapa dos hashes das linhas em que `valid` vale. -/
@[specialize] def marcas {n : Nat} (valid : Fin n → Bool) (hash : Fin n → UInt64) : ByteArray :=
  foldR (fun a i => if valid i then marca (USize.ofNat (palavras n - 1)) a (hash i) else a) 0 n (zeros64 (palavras n))

theorem or_tem (x b : UInt64) : (x ||| b) &&& b = b := by
  apply UInt64.eq_of_toBitVec_eq
  ext i
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, BitVec.getElem_and, BitVec.getElem_or]
  cases x.toBitVec[i] <;> cases b.toBitVec[i] <;> rfl

theorem or_mantem (x b c : UInt64) (h : x &&& c = c) : (x ||| b) &&& c = c := by
  have h := congrArg UInt64.toBitVec h
  apply UInt64.eq_of_toBitVec_eq
  ext i hi
  have h := congrArg (fun v : BitVec 64 => v[i]) h
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, BitVec.getElem_and, BitVec.getElem_or] at h ⊢
  revert h
  cases x.toBitVec[i] <;> cases b.toBitVec[i] <;> cases c.toBitVec[i] <;> simp

theorem palavras_pos (n : Nat) : 0 < palavras n := by have := buckets_pos (n / 4); unfold palavras; omega

theorem palavras_lt (n : Nat) : palavras n * 8 < USize.size := by have := USize.le_size; unfold palavras; omega

theorem slot_palavras (n : Nat) (h : UInt64) : (slot (USize.ofNat (palavras n - 1)) h).toNat * 8 + 8 ≤ palavras n * 8 := by
  have := palavras_lt n
  have := slot_lt (palavras n) (palavras_pos n) (by omega) h
  omega

/-- **Toda linha marcada é achada.** -/
theorem tem_marcas {n : Nat} (valid : Fin n → Bool) (hash : Fin n → UInt64) (i : Fin n) (hi : valid i = true) :
    tem (USize.ofNat (palavras n - 1)) (marcas valid hash) (hash i) = true := by
  have hp := palavras_lt n
  have key : ∀ (l : List (Fin n)) (a : ByteArray), a.size = palavras n * 8 →
      ∀ h, (tem (USize.ofNat (palavras n - 1)) a h = true ∨ ∃ j ∈ l, valid j = true ∧ hash j = h) →
        tem (USize.ofNat (palavras n - 1)) (l.foldl (fun a i => if valid i then marca (USize.ofNat (palavras n - 1)) a (hash i) else a) a) h = true := by
    intro l
    induction l with
    | nil =>
      intro a _ h hh
      rcases hh with hh | ⟨_, hj, _⟩
      · exact hh
      · cases hj
    | cons x l ih =>
      intro a ha h hh
      rw [List.foldl_cons]
      have hx := slot_palavras n (hash x)
      refine ih _ (by split <;> simp [marca, ha]) h ?_
      by_cases hv : valid x = true
      · rw [ite_eq_left hv]
        have velho : tem (USize.ofNat (palavras n - 1)) a h = true → tem (USize.ofNat (palavras n - 1)) (marca (USize.ofNat (palavras n - 1)) a (hash x)) h = true := by
          intro h1
          unfold tem marca at *
          rw [beq_iff_eq] at h1 ⊢
          by_cases e : slot (USize.ofNat (palavras n - 1)) (hash x) = slot (USize.ofNat (palavras n - 1)) h
          · rw [← e] at h1 ⊢
            rw [rd64_wr64_self _ _ _ (by omega) (by omega)]
            exact or_mantem _ _ _ h1
          · rw [rd64_wr64_ne _ _ _ _ (by omega) e]; exact h1
        rcases hh with hh | ⟨j, hj, hvj, e⟩
        · exact .inl (velho hh)
        · rcases List.mem_cons.mp hj with rfl | hj
          · refine .inl ?_
            rw [← e]
            unfold tem marca
            rw [beq_iff_eq, rd64_wr64_self _ _ _ (by omega) (by omega)]
            exact or_tem _ _
          · exact .inr ⟨j, hj, hvj, e⟩
      · rw [ite_eq_right hv]
        rcases hh with hh | ⟨j, hj, hvj, e⟩
        · exact .inl hh
        · rcases List.mem_cons.mp hj with rfl | hj
          · exact absurd hvj hv
          · exact .inr ⟨j, hj, hvj, e⟩
  unfold marcas
  rw [foldR_full]
  exact key _ _ (by simp) _ (.inr ⟨i, List.mem_finRange i, hi, rfl⟩)

/-! ## As linhas que restam -/

/-- As linhas `row j`, com `valid' j`, têm os mesmos pares que as direitas todas. -/
structure Covers (validL : Fin nl → Bool) (key : Fin nl → K) (validR : Fin nr → Bool) (same : K → Fin nr → Bool)
    {m : Nat} (row : Fin m → Fin nr) (valid' : Fin m → Bool) (todas : Bool) : Prop where
  eq : ∀ i, (matchesOf validL key valid' (fun k j => same k (row j)) i).map row = matchesOf validL key validR same i
  id : todas = true → nr ≤ m ∧ ∀ j, (row j).val = j.val

/-- Vale a pena filtrar a direita? Com menos linhas, montar a tabela toda custa pouco. -/
@[inline] def menor (nl nr : Nat) : Bool := decide (65536 ≤ nr) && decide (4 * nl ≤ nr)

/-- As linhas direitas válidas de hash marcado, em ordem. -/
@[inline] def restam (validL : Fin nl → Bool) (hashL : Fin nl → UInt64) (validR : Fin nr → Bool) (hashR : Fin nr → UInt64) (T : Nat) : Array (Fin nr) :=
  let mask := USize.ofNat (palavras nl - 1)
  let a := marcas validL hashL
  DataFrame.selIdxT nr (fun r => validR r && tem mask a (hashR r)) T

theorem restam_le (validL : Fin nl → Bool) (hashL : Fin nl → UInt64) (validR : Fin nr → Bool) (hashR : Fin nr → UInt64) (T : Nat) :
    (restam validL hashL validR hashR T).size ≤ nr := by
  simp only [restam, DataFrame.selIdxT_eq]; exact DataFrame.selIdx_size_le _ _

/-- `f` com as linhas direitas que vão para a tabela, e se são todas. Serve às provas: as funções abaixo escrevem os dois casos, para que o
compilador especialize cada um. -/
def withSide {γ : Type} (validL : Fin nl → Bool) (hashL : Fin nl → UInt64) (validR : Fin nr → Bool) (hashR : Fin nr → UInt64) (T : Nat)
    (f : (m : Nat) → m ≤ nr → (Fin m → Fin nr) → (Fin m → Bool) → Bool → γ) : γ :=
  if menor nl nr then
    f (restam validL hashL validR hashR T).size (restam_le ..) (fun j => (restam validL hashL validR hashR T)[j]) (fun _ => true) false
  else f nr (Nat.le_refl _) (fun r => r) validR true

theorem finRange_map_getElem {α : Type} (a : Array α) : (List.finRange a.size).map (fun j => a[j]) = a.toList := by
  apply List.ext_getElem <;> simp

theorem sel_filter (sel : Array (Fin nr)) (P validR q : Fin nr → Bool) (hs : sel.toList = (List.finRange nr).filter P)
    (h : ∀ r, q r = true → P r = validR r) :
    ((List.finRange sel.size).filter fun j => true && q sel[j]).map (fun j => sel[j]) = (List.finRange nr).filter fun r => validR r && q r := by
  have e := List.filter_map (f := fun j : Fin sel.size => sel[j]) (p := q) (l := List.finRange sel.size)
  rw [finRange_map_getElem, hs, List.filter_filter] at e
  simp only [Bool.true_and]
  refine Eq.trans ?_ (e.symm.trans ?_)
  · rfl
  · apply List.filter_congr
    intro r _
    cases hq : q r with
    | false => simp
    | true => rw [h r hq]; simp

/-- **O que `withSide` garante**, seja qual for o caminho. -/
theorem withSide_spec {γ : Type} (validL : Fin nl → Bool) (key : Fin nl → K) {hash : K → UInt64} {validR : Fin nr → Bool} {hashR : Fin nr → UInt64}
    {same : K → Fin nr → Bool} (S : Sides validR hashR hash same) (T : Nat) (f : (m : Nat) → m ≤ nr → (Fin m → Fin nr) → (Fin m → Bool) → Bool → γ) :
    ∃ m hm row valid' todas, Covers validL key validR same row valid' todas ∧ withSide validL (fun i => hash (key i)) validR hashR T f = f m hm row valid' todas := by
  unfold withSide
  split
  · refine ⟨_, restam_le .., _, _, _, ⟨fun i => ?_, fun h => by cases h⟩, rfl⟩
    · unfold matchesOf
      split
      · rename_i hv
        have ht := tem_marcas validL (fun i => hash (key i)) i hv
        refine sel_filter _ _ validR _ (by rw [restam, DataFrame.selIdxT_eq, DataFrame.selIdx, Array.toList_filter]; simp [Array.finRange, List.finRange]; rfl) fun r h => ?_
        rw [S.hash_eq _ _ h, ht, Bool.and_true]
      · rfl
  · exact ⟨_, Nat.le_refl _, _, _, _, ⟨fun i => by simp, fun _ => ⟨Nat.le_refl _, fun _ => rfl⟩⟩, rfl⟩

theorem Sides.row {validR : Fin nr → Bool} {hashR : Fin nr → UInt64} {hash : K → UInt64} {same : K → Fin nr → Bool} (S : Sides validR hashR hash same)
    {m : Nat} (hm : m ≤ nr) (row : Fin m → Fin nr) (valid' : Fin m → Bool) :
    Sides valid' (fun j => hashR (row j)) hash (fun k j => same k (row j)) :=
  ⟨Nat.lt_of_le_of_lt hm S.small, by have := S.bytes; omega, fun k j h => S.hash_eq k _ h⟩

/-! ## Os três usos -/

/-- `pairs` com as linhas direitas `row j`. -/
@[inline] def pairsAt {E : Type} (validL : Fin nl → Bool) (key : Fin nl → K) (hashR : Fin nr → UInt64) (hash : K → UInt64)
    (same : K → Fin nr → Bool) (inj : Fin nr → E) (miss : Option E) (hr : nr < USize.size) (hl : nl < USize.size) (T : Nat)
    (m : Nat) (hm : m ≤ nr) (row : Fin m → Fin nr) (valid' : Fin m → Bool) : Array (Fin nl) × Array E :=
  let R := build valid' (fun j => hashR (row j)) (buckets m) (Nat.lt_of_le_of_lt hm hr)
  pairs R validL key hash (fun k j => same k (row j)) (fun j => inj (row j)) miss (Nat.lt_of_le_of_lt hm hr) hl T

/-- `pairs` com a tabela do lado que compensa. -/
@[inline] def pairsS {E : Type} (validL : Fin nl → Bool) (key : Fin nl → K) (validR : Fin nr → Bool) (hashR : Fin nr → UInt64) (hash : K → UInt64)
    (same : K → Fin nr → Bool) (inj : Fin nr → E) (miss : Option E) (hr : nr < USize.size) (hl : nl < USize.size) (T : Nat) :
    Array (Fin nl) × Array E :=
  if menor nl nr then
    let sel := restam validL (fun i => hash (key i)) validR hashR T
    pairsAt validL key hashR hash same inj miss hr hl T sel.size (restam_le ..) (fun j => sel[j]) (fun _ => true)
  else pairsAt validL key hashR hash same inj miss hr hl T nr (Nat.le_refl _) (fun r => r) validR

theorem pairsS_spec {E : Type} {validR : Fin nr → Bool} {hashR : Fin nr → UInt64} {hash : K → UInt64} {same : K → Fin nr → Bool}
    (S : Sides validR hashR hash same) (validL : Fin nl → Bool) (key : Fin nl → K) (inj : Fin nr → E) (miss : Option E)
    (hr : nr < USize.size) (hl : nl < USize.size) (T : Nat) :
    Rep (pairsS validL key validR hashR hash same inj miss hr hl T)
      ((List.finRange nl).flatMap fun i =>
        let ms := matchesOf validL key validR same i
        if ms.isEmpty then miss.toList.map (fun e => (i, e)) else ms.map fun r => (i, inj r)) := by
  obtain ⟨m, hm, row, valid', _, C, e⟩ := withSide_spec validL key S T fun m hm row valid' _ =>
    pairsAt validL key hashR hash same inj miss hr hl T m hm row valid'
  rw [show pairsS validL key validR hashR hash same inj miss hr hl T = _ from e]
  have := pairs_spec (S.row hm row valid') validL key (fun j => inj (row j)) miss (buckets m) (buckets_pos _) (buckets_lt _) (Nat.lt_of_le_of_lt hm hr) hl T
  have e2 : ∀ i, (if (matchesOf validL key validR same i).isEmpty then miss.toList.map (fun e => (i, e)) else (matchesOf validL key validR same i).map fun r => (i, inj r)) =
      if (matchesOf validL key valid' (fun k j => same k (row j)) i).isEmpty then miss.toList.map (fun e => (i, e))
        else (matchesOf validL key valid' (fun k j => same k (row j)) i).map fun j => (i, inj (row j)) := fun i => by
    rw [← C.eq i, List.isEmpty_map, List.map_map]; rfl
  simp only [e2]
  exact this

/-- As linhas esquerdas em que `g i b` vale, com `b` dizendo se a linha `i` tem par entre as direitas `row j`. -/
@[inline] def selAt (validL : Fin nl → Bool) (key : Fin nl → K) (hashR : Fin nr → UInt64) (hash : K → UInt64)
    (same : K → Fin nr → Bool) (hr : nr < USize.size) (T : Nat) (g : Fin nl → Bool → Bool)
    (m : Nat) (hm : m ≤ nr) (row : Fin m → Fin nr) (valid' : Fin m → Bool) : Array (Fin nl) :=
  let R := build valid' (fun j => hashR (row j)) (buckets m) (Nat.lt_of_le_of_lt hm hr)
  let mU := USize.ofNat m
  DataFrame.selIdxT nl (fun i =>
    let k := key i
    g i (anyGo R (fun j => same k (row j)) mU (Nat.le_of_eq (toNat_ofNat_lt (Nat.lt_of_le_of_lt hm hr))) (R.start (validL i) (hash k)))) T

/-- As linhas esquerdas em que `g i b` vale, com `b` dizendo se a linha `i` tem par. -/
@[inline] def selS (validL : Fin nl → Bool) (key : Fin nl → K) (validR : Fin nr → Bool) (hashR : Fin nr → UInt64) (hash : K → UInt64)
    (same : K → Fin nr → Bool) (hr : nr < USize.size) (T : Nat) (g : Fin nl → Bool → Bool) : Array (Fin nl) :=
  if menor nl nr then
    let sel := restam validL (fun i => hash (key i)) validR hashR T
    selAt validL key hashR hash same hr T g sel.size (restam_le ..) (fun j => sel[j]) (fun _ => true)
  else selAt validL key hashR hash same hr T g nr (Nat.le_refl _) (fun r => r) validR

theorem selS_eq {validR : Fin nr → Bool} {hashR : Fin nr → UInt64} {hash : K → UInt64} {same : K → Fin nr → Bool}
    (S : Sides validR hashR hash same) (validL : Fin nl → Bool) (key : Fin nl → K) (hr : nr < USize.size) (T : Nat) (g : Fin nl → Bool → Bool) :
    selS validL key validR hashR hash same hr T g = DataFrame.selIdx nl fun i => g i (!(matchesOf validL key validR same i).isEmpty) := by
  obtain ⟨m, hm, row, valid', _, C, e⟩ := withSide_spec validL key S T fun m hm row valid' _ =>
    selAt validL key hashR hash same hr T g m hm row valid'
  rw [show selS validL key validR hashR hash same hr T g = _ from e]
  unfold selAt
  simp only [DataFrame.selIdxT_eq]
  congr 1; funext i
  have := anyGo_matches (S.row hm row valid') validL key (buckets m) (buckets_pos _) (buckets_lt _) (Nat.lt_of_le_of_lt hm hr) i
  simp only at this
  rw [this, ← C.eq i, List.isEmpty_map]

/-- `look?` nas linhas `row j`. -/
@[inline] def lookRow (validL : Fin nl → Bool) (key : Fin nl → K) (hashR : Fin nr → UInt64) (hash : K → UInt64) (same : K → Fin nr → Bool)
    (hr : nr < USize.size) (hl : nl * 8 < USize.size) (T : Nat) (m : Nat) (hm : m ≤ nr) (row : Fin m → Fin nr) (valid' : Fin m → Bool) (todas : Bool) :
    Option (Buf UInt32 nl) :=
  let R := build valid' (fun j => hashR (row j)) (buckets m) (Nat.lt_of_le_of_lt hm hr)
  match look? R validL key hash (fun k j => same k (row j)) (Nat.lt_of_le_of_lt hm hr) hl T with
  | none => none
  | some b => if todas then some b else
    -- os códigos são posições entre as linhas que restaram
    some (Buf.ofFnT nl (fun i =>
      let v := (b.get i - 1).toNat
      if h : v < m then UInt32.ofNat (row ⟨v, h⟩).val + 1 else 0) (by show nl * 4 < _; omega) T)

/-- `look?` com a tabela do lado que compensa. -/
@[inline] def lookS? (validL : Fin nl → Bool) (key : Fin nl → K) (validR : Fin nr → Bool) (hashR : Fin nr → UInt64) (hash : K → UInt64)
    (same : K → Fin nr → Bool) (hr : nr < USize.size) (hl : nl * 8 < USize.size) (T : Nat) : Option (Buf UInt32 nl) :=
  if menor nl nr then
    let sel := restam validL (fun i => hash (key i)) validR hashR T
    lookRow validL key hashR hash same hr hl T sel.size (restam_le ..) (fun j => sel[j]) (fun _ => true) false
  else lookRow validL key hashR hash same hr hl T nr (Nat.le_refl _) (fun r => r) validR true

theorem lookS?_spec {validR : Fin nr → Bool} {hashR : Fin nr → UInt64} {hash : K → UInt64} {same : K → Fin nr → Bool}
    (S : Sides validR hashR hash same) (hr32 : nr < 2 ^ 32 - 1) (validL : Fin nl → Bool) (key : Fin nl → K) (hr : nr < USize.size)
    (hl : nl * 8 < USize.size) (T : Nat) {b : Buf UInt32 nl} (h : lookS? validL key validR hashR hash same hr hl T = some b) (i : Fin nl) :
    matchesOf validL key validR same i = rowsOf nr (b.get i) := by
  obtain ⟨m, hm, row, valid', todas, C, e⟩ := withSide_spec validL key S T (lookRow validL key hashR hash same hr hl T)
  rw [show lookS? validL key validR hashR hash same hr hl T = _ from e] at h
  unfold lookRow at h
  simp only at h
  split at h
  · cases h
  rename_i b' hb'
  have L := look?_spec (S.row hm row valid') (by omega) validL key (buckets m) (buckets_pos _) (buckets_lt _) (Nat.lt_of_le_of_lt hm hr) hl T hb' i
  rw [← C.eq i, L]
  split at h
  · rename_i ht
    cases h
    obtain ⟨hle, hid⟩ := C.id ht
    by_cases hv : (b.get i - 1).toNat < m
    · rw [rowsOf_of_lt hv, rowsOf_of_lt (Nat.lt_of_lt_of_le hv hm)]
      exact congrArg (fun x => [x]) (Fin.ext (hid _))
    · rw [rowsOf_of_ge hv, rowsOf_of_ge (fun h => hv (Nat.lt_of_lt_of_le h hle))]; rfl
  · cases h
    rw [Buf.get_ofFnT]
    by_cases hv : (b'.get i - 1).toNat < m
    · rw [dite_eq_left hv, (code_eq hr32 _).2.2, rowsOf_of_lt hv]; rfl
    · rw [dite_eq_right hv, rowsOf_zero hr32, rowsOf_of_ge hv]; rfl

end Chain
end Tabulean
