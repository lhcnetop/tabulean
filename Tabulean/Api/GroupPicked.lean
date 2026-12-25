import Tabulean.Api.AggPicked

/-! # `group_by` das linhas que um filtro escolheu

`Picked.groupAgg` agrupa e agrega depois de um filtro sem copiar os valores. Só as chaves das linhas escolhidas são copiadas, e as de
texto curto viram antes inteiros (`Cols.short`). Cada agregação lê a coluna original, por um índice de 4 bytes por linha escolhida
(`selAt`). Há dois caminhos, os mesmos de `GroupBy.agg`:

- com várias chaves ou várias somas, as linhas são numeradas pelas chaves copiadas (`partsOf`, `PartBase.tabAt`);
- com uma chave só e poucas somas, o kernel agrupa e soma na mesma passada (`GroupSel.tabDirect`).

Nos dois, só entram grupos que existem depois do filtro, na ordem da 1ª ocorrência entre as linhas escolhidas. A soma de `float64` é a da
tabela filtrada, bit a bit: os blocos são os das posições entre as linhas escolhidas.

Copiam-se antes as linhas, só nas colunas usadas (`narrowGroup`), se alguma agregação não é do kernel (`median`, `first`, `n_unique`…),
se passam poucas linhas (`few`) ou se uma chave única tem grupos demais. A escolha só muda o tempo.

**Especificação:** `Picked.toRows_groupAgg`. -/

namespace Tabulean
open GAgg

/-! ## A definição, em listas -/

/-- As linhas de `group_by(key).agg(as)`: uma por grupo, na ordem da 1ª ocorrência. Cada linha leva a posição dela,
de que a soma de `float64` em blocos depende. -/
def groupRows {σ κ α ρ : Schema} (key : Row σ → Row κ) (as : Aggs σ α) (A : SAppend κ α ρ) (rows : List (Row σ)) : List (Row ρ) :=
  (groupList (key ·.1) rows.zipIdx).map fun g => A.row g.1 (as.eval g.2)

/-- Agrupar linhas transformadas, com chaves e agregações que veem os mesmos valores. -/
theorem groupRows_map {σ σ' κ α ρ : Schema} (g : Row σ → Row σ') (key : Row σ → Row κ) (key' : Row σ' → Row κ) (as : Aggs σ α)
    (as' : Aggs σ' α) (A : SAppend κ α ρ) (hk : ∀ r, key' (g r) = key r)
    (ha : ∀ rs : List (Row σ × Nat), as'.eval (rs.map fun r => (g r.1, r.2)) = as.eval rs) (rows : List (Row σ)) :
    groupRows key' as' A (rows.map g) = groupRows key as A rows := by
  unfold groupRows
  rw [show (rows.map g).zipIdx = rows.zipIdx.map fun r => (g r.1, r.2) from List.zipIdx_map .., groupList_map_val, List.map_map]
  simp only [hk]
  apply List.map_congr_left; intro e _
  exact congrArg (A.row e.1) (ha e.2)

/-! ## `group_by` por expressões -/

/-- `group_by` por expressões. -/
def DataFrame.groupByE {σ κ : Schema} (df : DataFrame σ) (ks : Exprs σ κ) : GroupBy σ κ :=
  ⟨df, ks.evalRow, ks.evalColsT df 16, fun i => ks.row_evalColsT df 16 i⟩

/-- `agg` com o `SAppend` explícito. Assim o compilador gera uma cópia especializada do kernel, como na chamada direta; a genérica
leva até 50% mais tempo quando há muitos grupos. -/
def GroupBy.aggBy {σ κ α ρ : Schema} (g : GroupBy σ κ) (as : Aggs σ α) (A : SAppend κ α ρ) : DataFrame ρ := g.agg as

theorem DataFrame.toRows_groupByE {σ κ α ρ : Schema} (df : DataFrame σ) (ks : Exprs σ κ) (as : Aggs σ α) [A : SAppend κ α ρ] :
    ((df.groupByE ks).agg as).toRows = groupRows ks.evalRow as A df.toRows := by
  rw [GroupBy.toRows_agg, show Row.canon (σ := ρ) = id from funext Row.canon_id, List.map_id]; rfl

/-- As linhas de saída pelos grupos de uma coluna `c` que separa as linhas como a chave. -/
theorem groupRows_grp {σ κ α ρ : Schema} {t : DType} {m : Nat} (key : Row σ → Row κ) (as : Aggs σ α) (A : SAppend κ α ρ) (r : Fin m → Row σ)
    (c : Column t m) (hc : ∀ i j, (c.get i == c.get j) = (key (r i) == key (r j))) :
    groupRows key as A (List.ofFn r) = (grp c).map fun p => A.row (key (r p.1)) (as.eval (p.2.map fun k => (r k, k.val))) := by
  have e : (List.ofFn r).zipIdx = (List.finRange m).map fun k => (r k, k.val) := by
    apply List.ext_getElem <;> simp
  unfold groupRows
  rw [e, groupList_map_val, groupList_grp c (fun k => key (r k)) hc, List.map_map, List.map_map]
  rfl

/-! ## As chaves -/

/-- As chaves com os textos curtos trocados por inteiros, que se copiam e se numeram mais rápido. Duas linhas continuam iguais ou diferentes. -/
def Cols.short {n : Nat} (h : n * 8 < USize.size) (T : Nat) : {κ : Schema} → (cs : Cols κ n) →
    (τ : Schema) × { ds : Cols τ n // ∀ i j, (ds.row i == ds.row j) = (cs.row i == cs.row j) }
  | [], .nil => ⟨[], .nil, fun _ _ => rfl⟩
  | (_, .utf8) :: _, .cons nm c rest =>
    let ⟨τ, ds, hd⟩ := rest.short h T
    match c.shortKey? h T with
    | some ⟨u, _, k, hk⟩ => ⟨(nm, u) :: τ, .cons nm k ds, fun i j => by
        show (k.get i == k.get j && (ds.row i == ds.row j)) = (c.get i == c.get j && (rest.row i == rest.row j))
        rw [hk, hd]⟩
    | none => ⟨(nm, .utf8) :: τ, .cons nm c ds, fun i j => by
        show (c.get i == c.get j && (ds.row i == ds.row j)) = (c.get i == c.get j && (rest.row i == rest.row j))
        rw [hd]⟩
  | (_, t) :: _, .cons nm c rest =>
    let ⟨τ, ds, hd⟩ := rest.short h T
    ⟨(nm, t) :: τ, .cons nm c ds, fun i j => by
      show (c.get i == c.get j && (ds.row i == ds.row j)) = (c.get i == c.get j && (rest.row i == rest.row j))
      rw [hd]⟩

/-! ## As agregações, pelas colunas originais -/

namespace GroupSel
variable {σ : Schema} {k : DType} (df : DataFrame σ) {m : Nat} (h0 : 0 < df.nrows) (b : Buf UInt32 m) {c : Column k m}

/-- Linhas do grupo `j`, com as posições entre as escolhidas. -/
def rowsAt (c : Column k m) (j : Nat) (h : j < (grp c).length) : List (Row σ × Nat) :=
  (grp c)[j].2.map fun i => (df.row (selAt h0 b i), i.val)

/-- Uma passada do kernel, com a coluna do frame que ela leu (se foi uma). -/
structure Tb (c : Column k m) where
  g : GroupAgg m
  src : Option (Src σ)
  ok : ∀ s, src = some s → GroupOf c s.kd.op (fun i => ((df.cols.getIdx s.ix).get (selAt h0 b i)).map s.kd.enc) g

/-- Os grupos já achados: uma tabela qualquer do kernel e, se as linhas foram numeradas, os números. -/
structure Base (c : Column k m) where
  g : GroupAgg m
  ok : ∃ op w, GroupOf c op w g
  part : Option (PartBase c)

theorem Base.ng (B : Base c) : B.g.ng = (grp c).length := by obtain ⟨_, _, G⟩ := B.ok; exact G.ng

/-- A passada do kernel que agrupa e soma ao mesmo tempo, sem numerar antes, com os valores lidos nas linhas escolhidas de `v`. Só as somas de
64 bits: cada tipo de valor a mais é um laço por tipo de chave. -/
def tabDirect (c : Column k m) : {t : DType} → KernIn t → Column t df.nrows → Nat → Option (GroupAgg m)
  | _, .sumF, v, T => match v.valid with
    | none => c.groupAggWith .sumF (fun _ => true) (fun i => Buf.get v.data (selAt h0 b i)) T
    | some w => c.groupAggWith .sumF (fun i => w.get (selAt h0 b i)) (fun i => Buf.get v.data (selAt h0 b i)) T
  | _, .sum64, v, T => match v.valid with
    | none => c.groupAggWith .sumI (fun _ => true) (fun i => Buf.get v.data (selAt h0 b i)) T
    | some w => c.groupAggWith .sumI (fun i => w.get (selAt h0 b i)) (fun i => Buf.get v.data (selAt h0 b i)) T
  | _, _, _, _ => none

theorem tabDirect_spec (c : Column k m) (hn : KernelFits m) {t : DType} (kd : KernIn t) (v : Column t df.nrows) (T : Nat) (g : GroupAgg m)
    (e : tabDirect df h0 b c kd v T = some g) : GroupOf c kd.op (fun i => (v.get (selAt h0 b i)).map kd.enc) g := by
  cases kd with
  | sumF =>
    have G : GroupOf c .sumF (fun i => if v.validAt (selAt h0 b i) then some (Buf.get v.data (selAt h0 b i)) else none) g := by
      dsimp only [tabDirect] at e
      split at e
      · rename_i hv
        exact groupAggWith_of c hn _ _ _ _ (fun i => by rw [Column.validAt, hv]) T g e
      · rename_i w hv
        exact groupAggWith_of c hn _ _ _ _ (fun i => by rw [Column.validAt, hv]) T g e
    refine G.congr fun i p j => ?_
    rw [Column.get_eq_validAt]
    cases v.validAt (selAt h0 b i) with
    | false => rfl
    | true =>
      show Op.add .sumF p _ = Op.add .sumF p (Float.toBits (Float.ofBits (Buf.get v.data (selAt h0 b i))))
      simp [Op.add, Op.addS, Op.addC, Float.ofBits_toBits]
  | sum64 =>
    have G : GroupOf c .sumI (fun i => if v.validAt (selAt h0 b i) then some (Buf.get v.data (selAt h0 b i)) else none) g := by
      dsimp only [tabDirect] at e
      split at e
      · rename_i hv
        exact groupAggWith_of c hn _ _ _ _ (fun i => by rw [Column.validAt, hv]) T g e
      · rename_i w hv
        exact groupAggWith_of c hn _ _ _ _ (fun i => by rw [Column.validAt, hv]) T g e
    refine G.congr fun i p j => ?_
    rw [Column.get_eq_validAt]
    cases v.validAt (selAt h0 b i) <;> rfl
  | _ => cases e

/-- A tabela de uma coluna do frame: não é `inline`, para `selAt` ficar embutido num laço só. -/
def tab (B : Option (PartBase c)) (hn : KernelFits m) {t : DType} (kd : KernIn t) (v : Column t df.nrows) (h : m * 8 < USize.size) (T : Nat) :
    Option { g : GroupAgg m // GroupOf c kd.op (fun i => (v.get (selAt h0 b i)).map kd.enc) g } :=
  match B with
  | some B => match hg : B.tabAt hn (selAt h0 b) kd v h T with
    | none => none
    | some g => some ⟨g, B.tabAt_spec hn (selAt h0 b) kd v h T g hg⟩
  | none => match hg : tabDirect df h0 b c kd v T with
    | none => none
    | some g => some ⟨g, tabDirect_spec df h0 b c hn kd v T g hg⟩

/-- Tabela já feita para a mesma coluna e que serve para `kd`. -/
def find {t : DType} (ix : Idx σ t) (kd : KernIn t) : (tabs : List (Tb df h0 b c)) →
    Option { g : GroupAgg m //
      ∃ kd' : KernIn t, kd'.serves kd = true ∧ GroupOf c kd'.op (fun i => ((df.cols.getIdx ix).get (selAt h0 b i)).map kd'.enc) g }
  | [] => none
  | a :: tabs =>
    match hs : a.src with
    | some ⟨t', ix', kd'⟩ =>
      if h : ix'.toNat = ix.toNat then
        have e : (⟨t', ix'⟩ : Σ t, Idx σ t) = ⟨t, ix⟩ := Idx.eq_of_toNat ix' ix h
        have et : t' = t := congrArg Sigma.fst e
        if hk : (et ▸ kd').serves kd = true then
          some ⟨a.g, by cases e; exact ⟨kd', hk, a.ok _ hs⟩⟩
        else find ix kd tabs
      else find ix kd tabs
    | none => find ix kd tabs

variable {df h0 b}

theorem len_rowsAt_lt (hn : KernelFits m) (j : Nat) (h : j < (grp c).length) : (rowsAt df h0 b c j h).length < 2 ^ 31 := by
  have := grp_size_le c _ (List.getElem_mem h)
  have := hn.2
  simp only [rowsAt, List.length_map]; omega

/-- O resultado de um grupo sai das palavras da tabela. -/
theorem out_eq (hn : KernelFits m) {u : DType} (a : AggExpr σ u) (kr : Kern a.f) (kd : KernIn a.t) (hs : kd.serves kr.kind = true)
    {g : GroupAgg m} (G : GroupOf c kd.op (fun i => (a.e.eval (df.row (selAt h0 b i))).map kd.enc) g) (j : Nat) (h : j < (grp c).length) :
    kr.out (g.raw j 2) (g.raw j 3) (g.raw j 4) = a.eval (rowsAt df h0 b c j h) := by
  have S := KernIn.sees_of_serves kd kr.kind hs ((rowsAt df h0 b c j h).map fun r => (a.e.eval r.1, r.2))
  have hp : kd.pair ((rowsAt df h0 b c j h).map fun r => (a.e.eval r.1, r.2)) = (g.raw j 3, g.raw j 4) := by
    rw [G.st j h, KernIn.pair]
    unfold rowsAt
    rw [List.map_map, List.map_map]; rfl
  rw [hp] at S
  show _ = a.f _
  rw [kr.ok _ (by simpa using len_rowsAt_lt hn j h) _ _ S, G.len j h]
  simp [rowsAt]

/-- A coluna do resultado, uma linha por grupo. -/
abbrev Out (df : DataFrame σ) (h0 : 0 < df.nrows) (b : Buf UInt32 m) (B : Base c) {u : DType} (a : AggExpr σ u) : Type :=
  { v : Column u B.g.ng // ∀ j (h : j < (grp c).length), v.get ⟨j, B.ng ▸ h⟩ = a.eval (rowsAt df h0 b c j h) }

/-- A coluna, pela tabela `g`. -/
def read (B : Base c) (hn : KernelFits m) (T : Nat) {u : DType} (a : AggExpr σ u) (kr : Kern a.f) (g : GroupAgg m)
    (h : ∃ kd : KernIn a.t, kd.serves kr.kind = true ∧ GroupOf c kd.op (fun i => (a.e.eval (df.row (selAt h0 b i))).map kd.enc) g) :
    Out df h0 b B a :=
  ⟨wordsCol ⟨kr.out, kr.piece, kr.piece_eq, some g, true⟩ g B.g.ng B.g.small T, fun j hj => by
    obtain ⟨kd, S, G⟩ := h
    rw [get_wordsCol]; exact out_eq hn a kr kd S G j hj⟩

/-- Uma agregação do kernel. Quem só precisa do número de linhas lê a tabela de `B`. -/
def one (B : Base c) (hn : KernelFits m) (h : m * 8 < USize.size) (T : Nat) {u : DType} (a : AggExpr σ u) (tabs : List (Tb df h0 b c)) : Option (List (Tb df h0 b c) × Out df h0 b B a) :=
  match a.kern with
  | none => none
  | some kr =>
    match hk : kr.kind with
    | .none => some (tabs, ⟨wordsCol ⟨kr.out, kr.piece, kr.piece_eq, none, false⟩ B.g B.g.ng B.g.small T, fun j hj => by
        obtain ⟨_, _, G⟩ := B.ok
        rw [get_wordsCol]
        show kr.out (B.g.raw j 2) 0 0 = a.f _
        rw [kr.ok _ (by simpa using len_rowsAt_lt hn j hj) 0 0 (by rw [hk]; exact trivial), G.len j hj]
        simp [rowsAt]⟩)
    | _ =>
      match he : a.e with
      | .col ix =>
        have hc : ∀ i, (df.cols.getIdx ix).get i = a.e.eval (df.row i) := fun i => by rw [he]; exact congrFun (evalCol_get df (.col ix)) i
        match find df h0 b ix kr.kind tabs with
        | some ⟨g, G⟩ => some (tabs, read B hn T a kr g (by simpa only [hc] using G))
        | none =>
          match tab df h0 b B.part hn kr.kind.pass (df.cols.getIdx ix) h T with
          | none => none
          | some ⟨g, G⟩ =>
            some (⟨g, some ⟨_, ix, kr.kind.pass⟩, fun s hs => by cases hs; exact G⟩ :: tabs,
              read B hn T a kr g ⟨_, kr.kind.serves_pass, by simpa only [hc] using G⟩)
      | _ =>
        match tab df h0 b B.part hn kr.kind.pass (a.e.evalColT df T) h T with
        | none => none
        | some ⟨g, G⟩ => some (tabs, read B hn T a kr g ⟨_, kr.kind.serves_pass, by
            simpa only [Expr.get_evalColT, evalCol_get] using G⟩)

/-- Todas as agregações. `none` se alguma não é do kernel. -/
def all (B : Base c) (hn : KernelFits m) (h : m * 8 < USize.size) (T : Nat) :
    {α : Schema} → (as : Aggs σ α) → List (Tb df h0 b c) →
    Option { cs : Cols α B.g.ng // ∀ j (h : j < (grp c).length), cs.row ⟨j, B.ng ▸ h⟩ = as.eval (rowsAt df h0 b c j h) }
  | [], .nil, _ => some ⟨.nil, fun _ _ => rfl⟩
  | _ :: _, .cons nm a rest, tabs =>
    match one B hn h T a tabs with
    | none => none
    | some (tabs, v) =>
      match all B hn h T rest tabs with
      | none => none
      | some cs => some ⟨.cons nm v.1 cs.1, fun j hj => Prod.ext (v.2 j hj) (cs.2 j hj)⟩

/-- A primeira soma de uma coluna, por uma passada que também acha os grupos. -/
def seed (c : Column k m) (hn : KernelFits m) (h : m * 8 < USize.size) (T : Nat) : {α : Schema} → Aggs σ α →
    Option { a : Tb df h0 b c // ∃ op w, GroupOf c op w a.g }
  | [], .nil => none
  | _ :: _, .cons _ a rest =>
    match a.kern, a.e with
    | some kr, .col ix => match kr.kind with
      | .none => seed c hn h T rest
      | _ => match tab df h0 b none hn kr.kind.pass (df.cols.getIdx ix) h T with
        | none => none
        | some ⟨g, G⟩ => some ⟨⟨g, some ⟨_, ix, kr.kind.pass⟩, fun s hs => by cases hs; exact G⟩, _, _, G⟩
    | _, _ => seed c hn h T rest

end GroupSel

namespace Picked
variable {σ κ α ρ : Schema}

/-- O resultado de `group_by` e `agg` sobre as linhas `b` de `df`. -/
abbrev GroupOut (df : DataFrame σ) (h0 : 0 < df.nrows) {m : Nat} (b : Buf UInt32 m) (ks : Exprs σ κ) (as : Aggs σ α) (A : SAppend κ α ρ) : Type :=
  { d : DataFrame ρ // d.toRows = groupRows ks.evalRow as A (List.ofFn fun i => df.row (selAt h0 b i)) }

/-- Com os grupos achados: as agregações, e as chaves copiadas da primeira linha de cada grupo. -/
def groupEnd (df : DataFrame σ) (h0 : 0 < df.nrows) {m : Nat} (b : Buf UInt32 m) (h : m * 8 < USize.size) (hn : KernelFits m) (h32 : df.nrows < 2 ^ 32)
    (ks : Exprs σ κ) (keys : Cols κ df.nrows) (hk : ∀ i, keys.row i = ks.evalRow (df.row i)) (as : Aggs σ α) (A : SAppend κ α ρ) (T : Nat)
    {t : DType} (c : Column t m) (hc : ∀ i j, (c.get i == c.get j) = (keys.row (selAt h0 b i) == keys.row (selAt h0 b j)))
    (B : GroupSel.Base c) (tabs : List (GroupSel.Tb df h0 b c)) : Option (GroupOut df h0 b ks as A) :=
  match GroupSel.all B hn h T as tabs with
  | none => none
  | some cs =>
    have hfst : ∀ j (hj : j < (grp c).length), (B.g.raw j 1).toNat = (grp c)[j].1.val := fun j hj => by
      obtain ⟨_, _, G⟩ := B.ok
      rw [G.first j hj, UInt64.toNat_ofNat_of_lt' (by show _ < 2 ^ 64; have := hn.2; have := (grp c)[j].1.isLt; omega)]
    have hf : ∀ x : Fin B.g.ng, (B.g.raw x.val 1).toNat < m := fun x => by
      rw [hfst x.val (B.ng ▸ x.isLt)]; exact Fin.isLt _
    some ⟨{ nrows := B.g.ng, small := B.g.small
            cols := A.cols (keys.pickT (fun x => selAt h0 b ⟨_, hf x⟩) B.g.small h32 T) cs.1 }, by
      rw [groupRows_grp ks.evalRow as A _ c (fun i j => by rw [hc, hk, hk])]
      show List.ofFn (fun j => (A.cols _ _).row j) = _
      apply List.ext_getElem
      · simp [B.ng]
      · intro j h1 h2
        have hj : j < (grp c).length := by simpa using h2
        have e : (⟨_, hf ⟨j, B.ng ▸ hj⟩⟩ : Fin m) = (grp c)[j].1 := Fin.ext (hfst j hj)
        simp only [List.getElem_ofFn, A.row_cols, Cols.row_pickT, List.getElem_map]
        rw [cs.2 j hj, e, hk]; rfl⟩

/-- `group_by` e `agg` das linhas `b` de `df`. `none` se é melhor copiar as linhas: alguma agregação não é do kernel, a única chave tem
grupos demais ou as agregações pedem contas, ou a numeração falhou. -/
def groupKern (df : DataFrame σ) (h0 : 0 < df.nrows) {m : Nat} (b : Buf UInt32 m) (h : m * 8 < USize.size) (ks : Exprs σ κ) (as : Aggs σ α)
    (A : SAppend κ α ρ) (T : Nat) : Option (GroupOut df h0 b ks as A) :=
  if hn : KernelFits m ∧ df.nrows < 2 ^ 32 then
    let keys := ks.evalColsT df T
    have hk : ∀ i, keys.row i = ks.evalRow (df.row i) := fun i => ks.row_evalColsT df T i
    let numbered : {τ : Schema} → (codes : Cols τ df.nrows) → (∀ i j, (codes.row i == codes.row j) = (keys.row i == keys.row j)) →
        Option (GroupOut df h0 b ks as A) := fun codes hcodes =>
      let codes' := codes.takeFn (selAt h0 b) h T
      match hp : partsOf codes' h T with
      | none => none
      | some p =>
        let c : Column .int32 m := ⟨p.gid, none⟩
        have hg : ∀ i j, (p.g i == p.g j) = (c.get i == c.get j) := fun i j => by
          show ((p.gid.get i).toNat == (p.gid.get j).toNat) = ((p.gid.get i).toInt32 == (p.gid.get j).toInt32)
          rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
          exact ⟨fun e => by rw [UInt32.toNat_inj.mp e], fun e => by simpa using congrArg (fun x : Int32 => x.toUInt32.toNat) e⟩
        match PartBase.of c p hg h T with
        | none => none
        | some B =>
          groupEnd df h0 b h hn.1 hn.2 ks keys hk as A T c (fun i j => by rw [← hg, partsOf_spec hp, Cols.row_takeFn, Cols.row_takeFn, hcodes])
            ⟨_, ⟨_, _, B.build_of hn.1 .count true (fun _ => true) (fun _ => 0) h T (fun _ => some 0) (fun _ => rfl) (fun _ _ => rfl)⟩, some B⟩ []
    match keys.short df.small T with
    | ⟨[_], .cons nm c rest, hcodes⟩ =>
      if 20000 ≤ chavesNaAmostra c df.small then none
      else if numeraAntes c df.small as.passadas then (if m * 3 < df.nrows then none else numbered (.cons nm c rest) hcodes)
      else if as.plain then
        let c' := c.takeFn (selAt h0 b) h T
        match GroupSel.seed (df := df) (h0 := h0) (b := b) c' hn.1 h T as with
        | none => none
        | some a => groupEnd df h0 b h hn.1 hn.2 ks keys hk as A T c' (fun i j => by
            rw [← hcodes, Column.get_takeFn, Column.get_takeFn]
            cases rest; exact (Bool.and_true _).symm) ⟨a.1.g, a.2, none⟩ [a.1]
      else none
    | ⟨_, codes, hcodes⟩ => numbered codes hcodes
  else none

/-- `group_by` e `agg` depois de copiar as linhas escolhidas, só nas colunas usadas. -/
def narrowGroup (v : Picked σ) (ks : Exprs σ κ) (as : Aggs σ α) (A : SAppend κ α ρ) : DataFrame ρ :=
  let s := Sub.of (ks.uses ++ as.uses).contains σ
  match ks.lower s.2.find, as.lower s.2.find with
  | some ks', some as' => ((v.over (s.2.exprs id)).force.groupByE ks').aggBy as' A
  | _, _ => (v.force.groupByE ks).aggBy as A

theorem toRows_narrowGroup (v : Picked σ) (ks : Exprs σ κ) (as : Aggs σ α) (A : SAppend κ α ρ) :
    (v.narrowGroup ks as A).toRows = groupRows ks.evalRow as A v.toRows := by
  unfold narrowGroup
  simp only
  split
  · rename_i ks' as' hk ha
    refine (DataFrame.toRows_groupByE _ ks' as').trans ?_
    rw [toRows_force, toRows_over, funext (Sub.evalRow_cols _)]
    exact groupRows_map _ _ _ as as' A
      (fun r => Exprs.evalRow_lower _ _ r (fun e e' he => Sub.eval_find _ e e' he r) ks ks' hk)
      (fun rs => as.eval_lower _ _ (fun e e' he q => Sub.eval_find _ e e' he q) as' ha rs) _
  · exact (DataFrame.toRows_groupByE _ ks as).trans (by rw [toRows_force])

/-- Passam poucas linhas para valer a pena ler a origem pelos índices? Uma chave só, sem numerar, compensa a partir de um décimo delas; numerar, a
partir de um terço, e um texto teria de virar inteiro na tabela toda. Só escolhe o caminho: o resultado é o mesmo. -/
def few (κ : Schema) {n : Nat} (s : Sel n) : Bool :=
  match κ with
  | [(_, .utf8)] => s.under 3
  | [_] => s.under 10
  | _ => s.under 3

/-- `group_by` e `agg` das linhas escolhidas: agrupa pelos índices delas na tabela de origem, sem copiar os valores, ou, quando não vale a pena,
copia antes só as colunas usadas. -/
def groupAgg (v : Picked σ) (ks : Exprs σ κ) (as : Aggs σ α) (A : SAppend κ α ρ) : DataFrame ρ :=
  match v with
  | ⟨df, .all⟩ => (df.groupByE ks).aggBy as A
  | ⟨df, .mask m⟩ =>
    let direct : Option (DataFrame ρ) := if h0 : 0 < df.nrows ∧ (as.kernel && !few κ (.mask m)) = true then
        match selBits? m 16 with
        | some ⟨r, b⟩ => if h : r * 8 < USize.size then (groupKern df h0.1 b h ks as A 16).map (·.1) else none
        | none => none
      else none
    match direct with
    | some d => d
    | none => narrowGroup ⟨df, .mask m⟩ ks as A

/-- **Agrupar com os bits do filtro = filtrar e depois agrupar.** Os grupos, a ordem deles e as somas de `float64` são iguais, bit a bit. -/
theorem toRows_groupAgg (v : Picked σ) (ks : Exprs σ κ) (as : Aggs σ α) (A : SAppend κ α ρ) :
    (v.groupAgg ks as A).toRows = groupRows ks.evalRow as A v.toRows := by
  obtain ⟨df, _ | m⟩ := v
  · refine (DataFrame.toRows_groupByE df ks as).trans ?_
    rw [df.toRows_eq_map]; rfl
  · unfold groupAgg
    simp only
    split
    · rename_i d hd
      split at hd
      · rename_i h0
        split at hd
        · rename_i r b hb
          split at hd
          · obtain ⟨d', _, rfl⟩ := Option.map_eq_some_iff.mp hd
            rw [d'.2]
            congr 1
            rw [show (fun i => df.row (selAt h0.1 b i)) = df.row ∘ selAt h0.1 b from rfl, ← List.map_ofFn, selBits?_spec h0.1 hb]
            simp [toRows, Sel.rows, DataFrame.selIdx, Array.finRange, List.finRange]
          · cases hd
        · cases hd
      · cases hd
    · exact toRows_narrowGroup ⟨df, .mask m⟩ ks as A

end Picked
end Tabulean
