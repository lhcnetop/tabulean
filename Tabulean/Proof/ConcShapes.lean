import Tabulean.Proof.ConcGraph
import Tabulean.Compute.Join
import Tabulean.Compute.Lanes
import Tabulean.Proof.ParquetColumn

/-! # As formas paralelas da biblioteca

Cada forma vira um grafo de tarefas (`ConcGraph`), e o teorema diz que, com qualquer escalonador, não há corrida e o
resultado é o da função da biblioteca, que por sua vez é o de uma thread (`parCombine_eq`, `lanes_get`).

* `parCombine_yields`: `parCombine`, bloco a bloco.
* `forkJoin_yields`: `Task.spawn` de `n` tarefas e junção em ordem.
* `eachCol_yields` e `gatherT_yields`: uma tarefa por coluna, com a thread principal fazendo algumas ela mesma.
* `twoPhase_yields`: duas levas, a segunda com o que a thread principal juntou da primeira.
* `lanes_yields`: `T` filas, em que o bloco `b` espera o bloco `b - T`.
* `pages_yields`: a leitura de Parquet, com dicionário, página, fragmento e coluna.

A ponte entre o programa e o grafo é a leitura do código: para as provas do Lean, `Task.spawn f` e `f ()` são o mesmo
valor, então nenhum teorema distingue um programa que cria tarefas de um que não cria. O que o teorema garante é que o
grafo, com a mesma divisão de trabalho, as mesmas esperas e a mesma ordem de junção, chega ao valor da função. -/

set_option linter.deprecated false

namespace Tabulean.Conc

/-- Resultados da thread principal (`none`) e das `n` tarefas que ela cria. -/
abbrev Side {n : Nat} (W : Fin n → Type) (M : Type) : Option (Fin n) → Type
  | none => M
  | some t => W t

/-- O resultado `a` da thread principal e os resultados `f` das tarefas. -/
def side {n : Nat} {W : Fin n → Type} {M : Type} (a : M) (f : (t : Fin n) → W t) : (i : Option (Fin n)) → Side W M i
  | none => a
  | some t => f t

theorem ofFn_eq_map {A : Type} {n : Nat} (f : Fin n → A) : List.ofFn f = (List.finRange n).map f :=
  List.ext_getElem (by simp) (by simp)

section fork
variable {n : Nat} {I M : Type} {W : Fin n → Type}

/-- Um trecho da thread principal: calcula, ou espera a tarefa `t` e usa o resultado. -/
inductive Main (I : Type) (W : Fin n → Type) (M : Type) : Type
  | work (g : I → M → M)
  | use (t : Fin n) (g : W t → M → M)

def Main.act : Main I W M → Act I (Side W M) none
  | work g => .work g
  | use t g => .use (some t) fun _ => g

def Main.app (x : I) (f : (t : Fin n) → W t) (a : M) : Main I W M → M
  | work g => g x a
  | use t g => g (f t) a

/-- A thread principal cria `n` tarefas. A tarefa `t` monta o resultado pelos trechos `ta t`, só com a entrada; a
principal faz os trechos `ma`, que podem esperar as tarefas em qualquer ordem. -/
def fork (ti : (t : Fin n) → W t) (ta : (t : Fin n) → List (I → W t → W t)) (mi : M) (ma : List (Main I W M)) :
    Graph (Option (Fin n)) I (Side W M) where
  init := fun | none => mi | some t => ti t
  acts := fun | none => ma.map Main.act | some t => (ta t).map fun g => .work g

theorem fork_spec (ti : (t : Fin n) → W t) (ta : (t : Fin n) → List (I → W t → W t)) (mi : M) (ma : List (Main I W M)) (x : I)
    (f : (t : Fin n) → W t) (hf : ∀ t, (ta t).foldl (fun a g => g x a) (ti t) = f t) :
    (fork ti ta mi ma).Yields x (side (ma.foldl (Main.app x f) mi) f) := by
  have uses : ∀ t j, ¬ (fork ti ta mi ma).Uses (some t) j := by
    rintro t j ⟨g, h⟩
    obtain ⟨_, _, h⟩ := List.mem_map.mp h
    cases h
  refine Graph.spec_rank _ ?_ (none :: (List.finRange n).map some) (by rintro (_ | t) <;> simp) (fun | none => 1 | some _ => 0) ?_
  · intro i
    cases i with
    | none =>
      refine Eq.trans ?_ (List.foldl_map (f := Main.act) (l := ma) (init := mi)).symm
      show ma.foldl _ mi = _
      congr 1
      funext a s; cases s <;> rfl
    | some t =>
      exact (hf t).symm.trans (List.foldl_map (f := fun g => Act.work (V := Side W M) (i := some t) g)
        (g := Act.app x (side (ma.foldl (Main.app x f) mi) f)) (l := ta t) (init := ti t)).symm
  · rintro (_ | t) j h
    · obtain ⟨g, h⟩ := h
      obtain ⟨s, _, h⟩ := List.mem_map.mp h
      cases s <;> cases h
      exact Nat.zero_lt_one
    · exact (uses t j h).elim

end fork

/-! ## `parCombine` -/

/-- Os índices `lo, …, hi-1` que sejam `< n`. -/
def span (n lo hi : Nat) : List (Fin n) := foldR (fun l b => l ++ [b]) lo hi []

theorem foldl_span {β : Type} {n : Nat} (f : β → Fin n → β) (lo hi : Nat) (acc : β) : (span n lo hi).foldl f acc = foldR f lo hi acc := by
  have key : ∀ l, (foldR (fun l b => l ++ [b]) lo hi l).foldl f acc = foldR f lo hi (l.foldl f acc) := by
    intro l
    induction h : hi - lo generalizing lo l with
    | zero => rw [foldR_stop_of_ge _ _ _ _ (by omega), foldR_stop_of_ge _ _ _ _ (by omega)]
    | succ k ih =>
      by_cases hn : lo < n
      · rw [foldR_step _ lo hi l (by omega) hn, foldR_step _ lo hi _ (by omega) hn, ih (lo + 1) _ (by omega)]; simp
      · rw [foldR_stop _ lo hi l (by omega), foldR_stop _ lo hi _ (by omega)]
  exact key []

section parCombine
variable {β γ : Type}

/-- `parCombine` como grafo. A entrada é a closure `r`. A tarefa `t` calcula os blocos do seu intervalo, um por vez, e põe
cada um no seu array; a thread principal espera as tarefas em ordem e combina os arrays. -/
def combineGraph (nb : Nat) (comb : γ → β → γ) (init : γ) (T : Nat) : Graph (Option (Fin T)) (Fin nb → β) (Side (fun _ => Array β) γ) :=
  fork (fun _ => #[]) (fun t => (span nb (cut nb T t.val) (cut nb T (t.val + 1))).map fun b r a => a.push (r b)) init
    ((List.finRange T).map fun t => .use t fun rs acc => rs.foldl comb acc)

/-- **`parCombine` com `T ≥ 2` tarefas, em qualquer escalonador**: não há corrida, a tarefa `t` termina com os seus blocos,
e a thread principal termina com `parCombine nb r comb init T`, que é também a combinação com uma thread. (Com `T ≤ 1`
a função não cria tarefas.) -/
theorem parCombine_yields (nb : Nat) (r : Fin nb → β) (comb : γ → β → γ) (init : γ) (T : Nat) (hT : ¬ T ≤ 1) :
    (combineGraph nb comb init T).Yields r
      (side (parCombine nb r comb init T) fun t => collect r (cut nb T t.val) (cut nb T (t.val + 1))) ∧
    parCombine nb r comb init T = parCombine nb r comb init 1 := by
  refine ⟨?_, by rw [parCombine_eq, parCombine_eq]⟩
  have h := fork_spec (I := Fin nb → β) (fun _ : Fin T => (#[] : Array β))
    (fun t => (span nb (cut nb T t.val) (cut nb T (t.val + 1))).map fun b r a => a.push (r b)) init
    ((List.finRange T).map fun t => .use t fun rs acc => rs.foldl comb acc) r
    (fun t => collect r (cut nb T t.val) (cut nb T (t.val + 1)))
    (fun t => by rw [List.foldl_map]; exact foldl_span (fun (a : Array β) b => a.push (r b)) _ _ _)
  have e : parCombine nb r comb init T = ((List.finRange T).map fun t => Main.use (I := Fin nb → β) (W := fun _ : Fin T => Array β) t
      fun rs acc => rs.foldl comb acc).foldl (Main.app r fun t => collect r (cut nb T t.val) (cut nb T (t.val + 1))) init := by
    unfold parCombine
    rw [if_neg hT, List.foldl_map, ← foldR_full]
    simp only [Array.getElem_ofFn]; rfl
  rw [← e] at h
  exact h

end parCombine

/-! ## `Task.spawn` de `n` tarefas -/

/-- `n` tarefas, uma conta cada, e a junção em ordem. Antes de terminar, o resultado de uma tarefa é `none`. -/
def forkJoin {I β γ : Type} (n : Nat) (f : I → Fin n → β) (join : γ → β → γ) (init : γ) :
    Graph (Option (Fin n)) I (Side (fun _ => Option β) γ) :=
  fork (fun _ => none) (fun t => [fun x _ => some (f x t)]) init
    ((List.finRange n).map fun t => .use t fun o acc => o.elim acc (join acc))

/-- **Criar `n` tarefas e juntar em ordem, em qualquer escalonador**: não há corrida, e a thread principal termina com o
valor do programa escrito com `Task.spawn`, que é o da conta sem tarefas. -/
theorem forkJoin_yields {I β γ : Type} (n : Nat) (f : I → Fin n → β) (join : γ → β → γ) (init : γ) (x : I) :
    (forkJoin n f join init).Yields x
      (side ((Array.ofFn fun t => Task.spawn fun _ => f x t).foldl (fun acc tk => join acc tk.get) init) fun t => some (f x t)) ∧
    (Array.ofFn fun t => Task.spawn fun _ => f x t).foldl (fun acc tk => join acc tk.get) init =
      (List.finRange n).foldl (fun acc t => join acc (f x t)) init := by
  have e : (Array.ofFn fun t => Task.spawn fun _ => f x t).foldl (fun acc tk => join acc tk.get) init =
      (List.finRange n).foldl (fun acc t => join acc (f x t)) init := by
    rw [← Array.foldl_toList, Array.toList_ofFn, ofFn_eq_map, List.foldl_map]; rfl
  refine ⟨?_, e⟩
  rw [e]
  have h := fork_spec (I := I) (fun _ : Fin n => (none : Option β)) (fun t => [fun x _ => some (f x t)]) init
    ((List.finRange n).map fun t => .use t fun o acc => o.elim acc (join acc)) x (fun t => some (f x t)) (fun _ => rfl)
  rw [List.foldl_map] at h
  exact h

/-! ## Uma tarefa por coluna

`Cols.gatherT`, `takeFn`, `takeEach`, `takeOpt`, `repeatEach` e `Cols.cat` criam a tarefa da 1ª coluna, seguem para as outras, e
só esperam a 1ª no fim. Em algumas, a thread principal faz ela mesma certas colunas (`own`), como as de texto. -/

section cols
variable {n : Nat} {I : Type} {W : Fin n → Type}

/-- O que a thread principal faz com a coluna `t`: calcula, se for dela, ou espera a tarefa. -/
def colAct (own : Fin n → Bool) (f : I → (t : Fin n) → W t) (t : Fin n) : Main I (fun t => Option (W t)) ((t : Fin n) → Option (W t)) :=
  if own t then .work fun x s => upd s t (some (f x t)) else .use t fun o s => upd s t o

/-- A coluna `t` é `f x t`, feita pela thread principal se `own t`, e por uma tarefa se não. `ord` é a ordem em que a principal
faz as suas e espera as outras. -/
def eachCol (own : Fin n → Bool) (f : I → (t : Fin n) → W t) (ord : List (Fin n)) :
    Graph (Option (Fin n)) I (Side (fun t => Option (W t)) ((t : Fin n) → Option (W t))) :=
  fork (fun _ => none) (fun t => if own t then [] else [fun x _ => some (f x t)]) (fun _ => none)
    (ord.map (colAct own f))

/-- **Uma tarefa por coluna, em qualquer escalonador**: não há corrida, e a thread principal termina com a coluna `f x t` em
cada posição `t`, qualquer que seja a ordem em que ela espera. -/
theorem eachCol_yields (own : Fin n → Bool) (f : I → (t : Fin n) → W t) (ord : List (Fin n)) (all : ∀ t, t ∈ ord) (x : I) :
    (eachCol own f ord).Yields x (side (fun t => some (f x t)) fun t => if own t then none else some (f x t)) := by
  have h := fork_spec (I := I) (W := fun t => Option (W t)) (M := (t : Fin n) → Option (W t)) (fun _ => none)
    (fun t => if own t then [] else [fun x _ => some (f x t)]) (fun _ => none)
    (ord.map (colAct own f)) x
    (fun t => if own t then none else some (f x t)) (fun t => by split <;> rfl)
  -- cada passo da principal põe `f x t` na posição `t`
  have key : ∀ (l : List (Fin n)) (s : (t : Fin n) → Option (W t)) t, (t ∈ l ∨ s t = some (f x t)) →
      (l.foldl (fun s t => Main.app x (fun t => if own t then none else some (f x t)) s (colAct own f t)) s) t = some (f x t) := by
    intro l
    induction l with
    | nil => intro s t h; exact h.elim (fun h => by cases h) id
    | cons a l ih =>
      intro s t h
      refine ih _ t ?_
      have ha : Main.app (I := I) (W := fun t => Option (W t)) x (fun t => if own t then none else some (f x t)) s
          (colAct own f a) = upd s a (some (f x a)) := by
        unfold colAct
        split
        · rfl
        · rename_i h; show upd s a (if own a then none else some (f x a)) = _; rw [if_neg h]
      simp only [ha]
      by_cases hta : t = a
      · subst hta; exact .inr (upd_same ..)
      · rw [upd_ne _ _ hta]
        exact h.elim (fun h => .inl ((List.mem_cons.mp h).resolve_left hta)) .inr
  rw [List.foldl_map, show ord.foldl _ _ = fun t => some (f x t) from funext fun t => key ord _ t (.inl (all t))] at h
  exact h

/-- A coluna `i`. -/
def colAt : {σ : Schema} → {n : Nat} → Cols σ n → (i : Fin σ.length) → Column (σ.get i).2 n
  | _ :: _, _, .cons _ c _, ⟨0, _⟩ => c
  | _ :: _, _, .cons _ _ rest, ⟨i + 1, h⟩ => colAt rest ⟨i, Nat.lt_of_succ_lt_succ h⟩

theorem colAt_gather {σ : Schema} {n m : Nat} (cs : Cols σ n) (idx : Fin m → Fin n) (h) (i : Fin σ.length) :
    colAt (cs.gather idx h) i = (colAt cs i).gather idx h := by
  induction cs with
  | nil => exact i.elim0
  | cons nm c rest ih =>
    obtain ⟨i, hi⟩ := i
    cases i with
    | zero => rfl
    | succ i => exact ih idx ⟨i, Nat.lt_of_succ_lt_succ hi⟩

/-- **`Cols.gatherT`, em qualquer escalonador**: a entrada são as colunas, a principal espera da última para a primeira, e
termina com as colunas de `gatherT`, que são as de `gather`, sem tarefas. -/
theorem gatherT_yields {σ : Schema} {n m : Nat} (cs : Cols σ n) (idx : Fin m → Fin n) (h : m * 8 < USize.size) (T : Nat) :
    (eachCol (fun _ => false) (fun (cs : Cols σ n) i => (colAt cs i).gather idx h) (List.finRange σ.length).reverse).Yields cs
      (side (fun i => some (colAt (cs.gatherT idx h T) i)) fun i => some ((colAt cs i).gather idx h)) ∧
    cs.gatherT idx h T = cs.gather idx h := by
  refine ⟨?_, Cols.gatherT_eq cs idx h T⟩
  simp only [Cols.gatherT_eq, colAt_gather]
  exact eachCol_yields (fun _ => false) (fun (cs : Cols σ n) i => (colAt cs i).gather idx h) _ (by simp) cs

/-- As colunas dos dois lados de um join, com e sem tarefas. -/
theorem joinOfPairs_eq {σ τ : Schema} (l : DataFrame σ) (r : DataFrame τ) (li ri : ByteArray) (T : Nat) :
    l.joinOfPairs r li ri T = l.joinOfPairs r li ri 1 := by
  unfold DataFrame.joinOfPairs
  simp only [Cols.gatherT_eq, Nat.le_refl, if_true]
  split
  · split <;> rfl
  · rfl

end cols

/-! ## Filas -/

/-- `lanes` como grafo, e quem junta os blocos em ordem: a tarefa do bloco `b` espera a do bloco `b - T`. -/
def lanesGraph {β γ : Type} (nb T : Nat) (join : γ → β → γ) (init : γ) :
    Graph (Option (Fin nb)) (Fin nb → β) (Side (fun _ => Option β) γ) where
  init := fun | none => init | some _ => none
  acts := fun
    | none => (List.finRange nb).map fun b => .use (some b) fun _ o acc => o.elim acc (join acc)
    | some b => (if 0 < T ∧ T ≤ b.val then [.use (some ⟨b.val - T, by omega⟩) fun _ _ a => a] else []) ++ [.work fun r _ => some (r b)]

/-- **`lanes` em qualquer escalonador**: não há corrida, o bloco `b` é `r b`, e quem percorre a lista em ordem termina com
o mesmo valor que a lista `List.ofFn r`, sem tarefas. -/
theorem lanes_yields {β γ : Type} (nb T : Nat) (r : Fin nb → β) (join : γ → β → γ) (init : γ) :
    (lanesGraph nb T join init).Yields r (side ((lanes nb T r).foldl (fun acc tk => join acc tk.get) init) fun b => some (r b)) ∧
    (lanes nb T r).foldl (fun acc tk => join acc tk.get) init = (List.ofFn r).foldl join init := by
  have e : (lanes nb T r).foldl (fun acc tk => join acc tk.get) init = (List.ofFn r).foldl join init := by
    rw [← lanes_get nb T r, List.foldl_map]
  refine ⟨?_, e⟩
  rw [e]
  -- uma tarefa só espera tarefas de blocos anteriores
  have uses : ∀ (b : Fin nb) j, (lanesGraph nb T join init (β := β)).Uses (some b) j → ∃ c : Fin nb, j = some c ∧ c.val < b.val := by
    rintro b j ⟨g, h⟩
    rcases List.mem_append.mp h with h | h
    · split at h
      · rename_i hT
        cases List.mem_singleton.mp h
        exact ⟨_, rfl, by show b.val - T < b.val; omega⟩
      · cases h
    · cases List.mem_singleton.mp h
  refine Graph.spec_rank _ ?_ (none :: (List.finRange nb).map some) (by rintro (_ | t) <;> simp) (fun | none => nb | some b => b.val) ?_
  · intro i
    cases i with
    | none =>
      refine Eq.trans ?_ (List.foldl_map (l := List.finRange nb) (init := init)).symm
      show (List.ofFn r).foldl join init = _
      rw [ofFn_eq_map, List.foldl_map]; rfl
    | some b =>
      show some (r b) = List.foldl _ _ ((if _ then _ else _) ++ _)
      split <;> rfl
  · rintro (_ | b) j h
    · obtain ⟨g, h⟩ := h
      obtain ⟨c, _, h⟩ := List.mem_map.mp h
      cases h; exact c.isLt
    · obtain ⟨c, rfl, hc⟩ := uses b j h; exact hc

/-! ## Duas levas de tarefas

Em `GroupIdx.build` e `Radix.sortPairs`, a thread principal cria tarefas, junta os resultados, e cria outras que usam o que
ela juntou. O primeiro trecho dela (até criar a segunda leva) é a tarefa `mid`. -/

inductive Two (n k : Nat) : Type
  | fst (t : Fin n) | mid | snd (t : Fin k) | main
deriving DecidableEq

abbrev Two.Val {n k : Nat} (α μ β γ : Type) : Two n k → Type
  | fst _ => Option α
  | mid => μ
  | snd _ => Option β
  | main => γ

section two
variable {I α μ β γ : Type} (n k : Nat) (f : I → Fin n → α) (join1 : μ → α → μ) (init1 : μ) (mk : I → μ → μ) (g : I → μ → Fin k → β)
  (join2 : γ → β → γ) (init2 : γ)

/-- `f` são as tarefas da 1ª leva; `join1` as junta, e `mk` prepara a 2ª, `g`, que `join2` junta. -/
def twoPhase : Graph (Two n k) I (Two.Val α μ β γ) where
  init := fun | .fst _ => none | .mid => init1 | .snd _ => none | .main => init2
  acts := fun
    | .fst t => [.work fun x _ => some (f x t)]
    | .mid => ((List.finRange n).map fun t => .use (.fst t) fun _ o m => o.elim m (join1 m)) ++ [.work mk]
    | .snd t => [.use .mid fun x m _ => some (g x m t)]
    | .main => (List.finRange k).map fun t => .use (.snd t) fun _ o c => o.elim c (join2 c)

/-- O trecho do meio, escrito com `Task.spawn`. -/
def midOf (x : I) : μ := mk x ((Array.ofFn fun t => Task.spawn fun _ => f x t).foldl (fun m tk => join1 m tk.get) init1)

/-- **Duas levas de tarefas, em qualquer escalonador**: não há corrida, e a thread principal termina com o valor do programa
escrito com `Task.spawn`. -/
theorem twoPhase_yields (x : I) : (twoPhase n k f join1 init1 mk g join2 init2).Yields x (fun
      | .fst t => some (f x t)
      | .mid => midOf n f join1 init1 mk x
      | .snd t => some (g x (midOf n f join1 init1 mk x) t)
      | .main => (Array.ofFn fun t => Task.spawn fun _ => g x (midOf n f join1 init1 mk x) t).foldl (fun c tk => join2 c tk.get) init2) := by
  refine Graph.spec_rank _ ?_ ([.mid, .main] ++ ((List.finRange n).map .fst ++ (List.finRange k).map .snd)) (by rintro (t | _ | t | _) <;> simp)
    (fun | .fst _ => 0 | .mid => 1 | .snd _ => 2 | .main => 3) ?_
  · rintro (t | _ | t | _)
    · rfl
    · show mk x _ = List.foldl _ _ (_ ++ _)
      rw [(forkJoin_yields n f join1 init1 x).2, List.foldl_append, List.foldl_map]; rfl
    · rfl
    · refine (forkJoin_yields k (fun (_ : Unit) => g x (midOf n f join1 init1 mk x)) join2 init2 ()).2.trans ?_
      show _ = List.foldl _ _ (List.map _ _)
      rw [List.foldl_map]; rfl
  · rintro (t | _ | t | _) j ⟨_, h⟩
    · cases List.mem_singleton.mp h
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨_, _, h⟩ := List.mem_map.mp h; cases h; exact Nat.zero_lt_one
      · cases List.mem_singleton.mp h
    · cases List.mem_singleton.mp h; exact Nat.lt_succ_self 1
    · obtain ⟨_, _, h⟩ := List.mem_map.mp h; cases h; exact Nat.lt_succ_self 2

end two

/-! ## Leitura de Parquet

`columnTask` cria uma tarefa por dicionário e uma por página; no texto, o fragmento de uma página espera as duas
(`Task.bind` e `Task.map`), e a tarefa da coluna espera os fragmentos (`Task.mapList`). Nos outros tipos, a tarefa da
coluna espera as páginas e os dicionários e decodifica tudo em ordem. `buildCols` espera as colunas em ordem. -/

/-- `D` dicionários, `P` páginas (com um fragmento cada) e `C` colunas, de todos os row groups. -/
inductive Rd (D P C : Nat) : Type
  | dict (d : Fin D) | page (p : Fin P) | frag (p : Fin P) | col (c : Fin C) | main
deriving DecidableEq

abbrev Rd.Val {D P C : Nat} (δ π φ κ γ : Type) : Rd D P C → Type
  | dict _ => Option δ
  | page _ => Option π
  | frag _ => Option (δ ⊕ φ)
  | col _ => List φ × List (δ × π) × Option δ × Option κ
  | main => γ

section pages
variable {I δ π φ κ γ : Type} (D P C : Nat) (dict : I → Fin D → δ) (page : I → Fin P → π)
  (dictOf : Fin P → Fin D)  -- o dicionário do row group da página
  (frag : I → Fin P → δ → π → φ) (pagesOf : Fin C → List (Fin P)) (text : Fin C → Bool)
  (finText : I → Fin C → List φ → κ) (finFixed : I → Fin C → List (δ × π) → κ) (join : γ → κ → γ) (init : γ)

/-- Todas as tarefas da leitura. O estado da tarefa de uma coluna é o que ela já juntou: os fragmentos, ou os pares de
dicionário e página descomprimida. -/
def readGraph : Graph (Rd D P C) I (Rd.Val δ π φ κ γ) where
  init := fun | .dict _ => none | .page _ => none | .frag _ => none | .col _ => ([], [], none, none) | .main => init
  acts := fun
    | .dict d => [.work fun x _ => some (dict x d)]
    | .page p => [.work fun x _ => some (page x p)]
    | .frag p => [.use (.dict (dictOf p)) fun _ d _ => d.map .inl,
        .use (.page p) fun x b a => match a, b with | some (.inl d), some b => some (.inr (frag x p d b)) | _, _ => none]
    | .col c =>
      (if text c then (pagesOf c).map fun p => .use (.frag p) fun _ r a => match r with | some (.inr r) => (a.1 ++ [r], a.2) | _ => a
      else (pagesOf c).flatMap fun p => [.use (.dict (dictOf p)) fun _ d a => (a.1, a.2.1, d, a.2.2.2),
        .use (.page p) fun _ b a => match a.2.2.1, b with | some d, some b => (a.1, a.2.1 ++ [(d, b)], a.2.2) | _, _ => a]) ++
      [.work fun x a => (a.1, a.2.1, a.2.2.1, some (if text c then finText x c a.1 else finFixed x c a.2.1))]
    | .main => (List.finRange C).map fun c => .use (.col c) fun _ a s => a.2.2.2.elim s (join s)

/-- A tarefa do dicionário `d`. -/
def dictT (x : I) (d : Fin D) : Task δ := Task.spawn fun _ => dict x d

/-- A tarefa do fragmento da página `p`, com as mesmas chamadas de `fragTask`. -/
def fragT (x : I) (p : Fin P) : Task φ :=
  (dictT D dict x (dictOf p)).bind (sync := true) fun d => (Task.spawn fun _ => page x p).map fun b => frag x p d b

/-- A tarefa da coluna `c`, com as mesmas chamadas de `columnTask`. -/
def colT (x : I) (c : Fin C) : Task κ :=
  Task.mapList (fun _ => if text c then finText x c ((pagesOf c).map fun p => (fragT D P dict page dictOf frag x p).get)
      else finFixed x c ((pagesOf c).map fun p => ((dictT D dict x (dictOf p)).get, (Task.spawn fun _ => page x p).get)))
    (if text c then (pagesOf c).map fun p => (fragT D P dict page dictOf frag x p).map (sync := true) fun _ => ()
     else ((pagesOf c).map fun p => (Task.spawn fun _ => page x p).map fun _ => ()) ++ ((pagesOf c).map fun p => (dictT D dict x (dictOf p)).map fun _ => ()))

/-- **A leitura, em qualquer escalonador**: não há corrida, cada coluna termina com o valor da sua `Task`, e a thread
principal junta as colunas em ordem. -/
theorem pages_yields (x : I) : ∃ v : (i : Rd D P C) → Rd.Val δ π φ κ γ i,
    (readGraph D P C dict page dictOf frag pagesOf text finText finFixed join init).Yields x v ∧
    (∀ c, (v (.col c)).2.2.2 = some (colT D P C dict page dictOf frag pagesOf text finText finFixed x c).get) ∧
    v .main = (List.finRange C).foldl (fun s c => join s (colT D P C dict page dictOf frag pagesOf text finText finFixed x c).get) init := by
  -- valores das tarefas
  let vf (p : Fin P) : φ := frag x p (dict x (dictOf p)) (page x p)
  let prs (c : Fin C) : List (δ × π) := (pagesOf c).map fun p => (dict x (dictOf p), page x p)
  let vc (c : Fin C) : κ := if text c then finText x c ((pagesOf c).map vf) else finFixed x c (prs c)
  have hc : ∀ c, (colT D P C dict page dictOf frag pagesOf text finText finFixed x c).get = vc c := fun c =>
    Parquet.mapList_get _ _ (fun _ => rfl) _
  let last (l : List (Fin P)) (d : Option δ) : Option δ := l.foldl (fun _ p => some (dict x (dictOf p))) d
  let v : (i : Rd D P C) → Rd.Val δ π φ κ γ i := fun
    | .dict d => some (dict x d)
    | .page p => some (page x p)
    | .frag p => some (.inr (vf p))
    | .col c => if text c then ((pagesOf c).map vf, [], none, some (vc c)) else ([], prs c, last (pagesOf c) none, some (vc c))
    | .main => (List.finRange C).foldl (fun s c => join s (vc c)) init
  have h4 : ∀ c, (v (.col c)).2.2.2 = some (vc c) := by intro c; show (ite _ _ _ : _ × _ × _ × _).2.2.2 = _; split <;> rfl
  refine ⟨v, ?_, fun c => by rw [hc]; exact h4 c, by simp only [hc]; rfl⟩
  refine Graph.spec_rank _ ?_ ([.main] ++ ((List.finRange D).map .dict ++ ((List.finRange P).map .page ++ ((List.finRange P).map .frag ++
    (List.finRange C).map .col)))) (by rintro (d | p | p | c | _) <;> simp)
    (fun | .dict _ => 0 | .page _ => 0 | .frag _ => 1 | .col _ => 2 | .main => 3) ?_
  · rintro (d | p | p | c | _)
    · rfl
    · rfl
    · rfl
    · show (ite _ _ _ : _ × _ × _ × _) = List.foldl _ _ ((ite _ _ _) ++ _)
      rw [List.foldl_append]
      split
      · rename_i ht
        have key : ∀ (l : List (Fin P)) (a : List φ) r,
            (l.map fun p => Act.use (I := I) (V := Rd.Val δ π φ κ γ) (i := .col c) (Rd.frag p) fun _ r a => match r with | some (.inr r) => (a.1 ++ [r], a.2) | _ => a).foldl
              (Act.app x v) (a, r) = (a ++ l.map vf, r) := by
          intro l
          induction l with
          | nil => intro a r; simp
          | cons p l ih => intro a r; exact (ih (a ++ [vf p]) r).trans (by simp)
        refine Eq.trans ?_ (congrArg (fun a => List.foldl (Act.app x v) a _) (key (pagesOf c) [] ([], none, none))).symm
        simp only [vc, if_pos ht]; rfl
      · rename_i ht
        have key : ∀ (l : List (Fin P)) a (b : List (δ × π)) d e,
            (l.flatMap fun p => [Act.use (I := I) (V := Rd.Val δ π φ κ γ) (i := .col c) (.dict (dictOf p)) fun _ d a => (a.1, a.2.1, d, a.2.2.2),
              .use (.page p) fun _ b a => match a.2.2.1, b with | some d, some b => (a.1, a.2.1 ++ [(d, b)], a.2.2) | _, _ => a]).foldl
              (Act.app x v) (a, b, d, e) = (a, b ++ l.map (fun p => (dict x (dictOf p), page x p)), last l d, e) := by
          intro l
          induction l with
          | nil => intro a b d e; simp [last]
          | cons p l ih =>
            intro a b d e
            exact (ih a (b ++ [(dict x (dictOf p), page x p)]) (some (dict x (dictOf p))) e).trans (by simp [last])
        refine Eq.trans ?_ (congrArg (fun a => List.foldl (Act.app x v) a _) (key (pagesOf c) [] [] none none)).symm
        simp only [vc, if_neg ht]; rfl
    · show _ = List.foldl _ _ (List.map _ _)
      rw [List.foldl_map]
      show List.foldl _ _ _ = _
      congr 1
      funext s c
      show _ = (v (.col c)).2.2.2.elim s (join s)
      rw [h4]; rfl
  · rintro (d | p | p | c | _) j ⟨_, h⟩
    · cases List.mem_singleton.mp h
    · cases List.mem_singleton.mp h
    · rcases List.mem_cons.mp h with h | h
      · cases h; exact Nat.zero_lt_one
      · cases List.mem_singleton.mp h; exact Nat.zero_lt_one
    · rcases List.mem_append.mp h with h | h
      · split at h
        · obtain ⟨_, _, h⟩ := List.mem_map.mp h; cases h; exact Nat.lt_succ_self 1
        · obtain ⟨_, _, h⟩ := List.mem_flatMap.mp h
          rcases List.mem_cons.mp h with h | h
          · cases h; exact Nat.zero_lt_two
          · cases List.mem_singleton.mp h; exact Nat.zero_lt_two
      · cases List.mem_singleton.mp h
    · obtain ⟨_, _, h⟩ := List.mem_map.mp h; cases h; exact Nat.lt_succ_self 2

end pages

end Tabulean.Conc
