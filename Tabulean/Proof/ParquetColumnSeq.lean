import Tabulean.Proof.ParquetGroups

/-! # A leitura de uma coluna, sem as tarefas

`scanChunk_shift`: varrer um chunk dá as mesmas páginas, onde quer que o row group comece. `columnTask_eq`: o resultado da
tarefa de uma coluna é o de percorrer os chunks em ordem, numa thread só. -/

namespace Tabulean.Parquet
open Tabulean.IO Tabulean.Thrift
open IO.K IO.Snappy

/-- `y` é `x` visto por `g`, e o resultado cumpre `I`. -/
abbrev Sim {β γ : Type} (g : β → γ) (I : β → Prop) (x : Except String β) (y : Except String γ) : Prop :=
  match x with
  | .error e => y = .error e
  | .ok c => y = .ok (g c) ∧ I c

def mapStep {β γ : Type} (g : β → γ) : ForInStep β → ForInStep γ
  | .yield c => .yield (g c)
  | .done c => .done (g c)

theorem forIn_sim {α β γ : Type} (g : β → γ) (I : β → Prop) {f : α → β → Except String (ForInStep β)} {f' : α → γ → Except String (ForInStep γ)}
    (h : ∀ a b, I b → Sim (mapStep g) (fun s => I s.value) (f a b) (f' a (g b))) :
    ∀ (l : List α) (b : β), I b → Sim g I (forIn l b f) (forIn l (g b) f') := by
  intro l
  induction l with
  | nil => intro b hb; exact ⟨rfl, hb⟩
  | cons a l ih =>
    intro b hb
    have := h a b hb
    rw [List.forIn_cons, List.forIn_cons]
    cases hf : f a b with
    | error e => rw [hf] at this; rw [show f' a (g b) = .error e from this]; exact rfl
    | ok s =>
      rw [hf] at this
      obtain ⟨t1, t2⟩ := this
      rw [t1]
      cases s with
      | yield c => exact ih c t2
      | done c => exact ⟨rfl, t2⟩

/-- O estado da varredura: posição, linha, dicionário e páginas. -/
abbrev Scan := Nat × Nat × Option DictPage × Array Page

def Scan.shift (B : Nat) (b : Scan) : Scan := (b.1, B + b.2.1, b.2.2.1, b.2.2.2.map (Page.shift B))

/-- As páginas da varredura são seguidas, da linha 0 à atual. -/
def Scan.Rows (b : Scan) : Prop := RowsFrom 0 b.2.2.2.toList b.2.1

theorem scan_sim (B start : Nat) (L : List Nat) (f f' : Nat → Scan → Except String (ForInStep Scan))
    (h : ∀ a b, b.Rows → Sim (mapStep (Scan.shift B)) (fun s => s.value.Rows) (f a b) (f' a (b.shift B))) :
    Sim (Scan.shift B) Scan.Rows (forIn L ((start, 0, none, #[]) : Scan) f) (forIn L ((start, B, none, #[]) : Scan) f') := by
  have := forIn_sim (f := f) (f' := f') (Scan.shift B) Scan.Rows h L (start, 0, none, #[]) (.nil 0)
  have e : Scan.shift B (start, 0, none, #[]) = (start, B, none, #[]) := by simp [Scan.shift]
  rwa [e] at this

theorem Sim.bind {β γ δ ε : Type} {g : β → γ} {I : β → Prop} {g' : δ → ε} {I' : δ → Prop} {x : Except String β} {y : Except String γ}
    (h : Sim g I x y) {K : β → Except String δ} {K' : γ → Except String ε} (hK : ∀ c, I c → Sim g' I' (K c) (K' (g c))) :
    Sim g' I' (x >>= K) (y >>= K') := by
  cases x with
  | error e => rw [show y = .error e from h]; exact rfl
  | ok c => rw [show y = .ok (g c) from h.1]; exact hK c h.2

/-- O chunk com as linhas contadas a partir de `B`. -/
def Chunk.shift (B : Nat) (ch : Chunk) : Chunk := { ch with pages := ch.pages.map (Page.shift B) }

/-- A varredura de um chunk não depende da linha em que o row group começa: as páginas são as mesmas, com as linhas deslocadas. -/
theorem scanChunk_shift (bs : ByteArray) (cm : ColMeta) (B rows : Nat) :
    Sim (Chunk.shift B) (fun ch => RowsFrom 0 ch.pages.toList rows) (scanChunk bs cm 0 rows) (scanChunk bs cm B rows) := by
  unfold scanChunk
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  obtain ⟨start, hst⟩ : ∃ start, start = (match cm.dictPageOffset with
    | some d => if (decide (d > 0) && decide (d < cm.dataPageOffset)) = true then d else cm.dataPageOffset
    | none => cm.dataPageOffset) := ⟨_, rfl⟩
  cases hd : cm.dictPageOffset
  case' some d => by_cases h0 : (decide (d > 0) && decide (d < cm.dataPageOffset)) = true
  all_goals
    rw [hd] at hst
    first
      | simp only [h0, ↓reduceIte] at hst ⊢
      | simp only [h0, Bool.false_eq_true, ↓reduceIte] at hst ⊢
      | dsimp only at hst ⊢
    rw [← hst]
    clear hst
    by_cases c : start + cm.totalCompressed > bs.size
    · rw [ite_eq_left c, ite_eq_left c]; rfl
    rw [ite_eq_right c, ite_eq_right c]
    refine Sim.bind (scan_sim B start _ _ _ ?_) ?_
    · rintro a ⟨pos, row, dict, pages⟩ hR
      dsimp only [Scan.Rows, Scan.shift] at hR ⊢
      by_cases c1 : row ≥ rows ∨ pos ≥ start + cm.totalCompressed
      · split <;> rename_i h1
        · split <;> rename_i h2
          · exact ⟨rfl, hR⟩
          · refine absurd (Bool.or_eq_true _ _ ▸ ?_) h2
            exact c1.imp (fun h => decide_eq_true (Nat.add_le_add_left h B)) (fun h => decide_eq_true h)
        · exfalso; simp only [Bool.or_eq_true, decide_eq_true_eq] at h1; omega
      split <;> rename_i h1
      · exfalso; simp only [Bool.or_eq_true, decide_eq_true_eq] at h1; omega
      split <;> rename_i h2
      · rw [Bool.or_eq_true] at h2
        exact absurd (h2.imp (fun h => Nat.le_of_add_le_add_left (of_decide_eq_true h)) (fun h => of_decide_eq_true h)) c1
      cases readStruct bs pos with
      | error e => rfl
      | ok x =>
      obtain ⟨ph, body⟩ := x
      simp only [bind, Except.bind]
      by_cases c2 : body + (ph.getNat 3).getD 0 > start + cm.totalCompressed
      · rw [ite_eq_left c2, ite_eq_left c2]; rfl
      rw [ite_eq_right c2, ite_eq_right c2]
      have push : ∀ p : Page, p.row = row → RowsFrom 0 (pages.push p).toList (row + p.nv) ∧
          (pages.push p).map (Page.shift B) = (pages.map (Page.shift B)).push { p with row := B + row } := by
        intro p hp
        refine ⟨by rw [Array.toList_push]; exact hR.snoc p hp, ?_⟩
        rw [Array.map_push]; subst hp; rfl
      split
      · exact ⟨rfl, hR⟩
      · cases ph.field 5 with
        | none => rfl
        | some dh =>
          have := push
            { v2 := false, body := body, csize := (ph.getNat 3).getD 0, usize := (ph.getNat 2).getD 0, nv := (dh.getNat 1).getD 0
              enc := pageEnc cm.physType ((dh.getNat 2).getD 0), dl := 0, rl := 0, compressed := true, row := row } rfl
          refine ⟨?_, this.1⟩
          dsimp only [pure, Except.pure, mapStep, Scan.shift]; rw [this.2, Nat.add_assoc]
      · cases ph.field 8 with
        | none => rfl
        | some dh =>
          dsimp only
          split
          · rfl
          · have := push
              { v2 := true, body := body, csize := (ph.getNat 3).getD 0, usize := (ph.getNat 2).getD 0, nv := (dh.getNat 1).getD 0
                enc := pageEnc cm.physType ((dh.getNat 4).getD 0), dl := (dh.getNat 5).getD 0, rl := (dh.getNat 6).getD 0
                compressed := ((dh.field 7).bind Val.bool?).getD true, row := row } rfl
            refine ⟨?_, this.1⟩
            dsimp only [pure, Except.pure, mapStep, Scan.shift]; rw [this.2, Nat.add_assoc]
      · exact ⟨rfl, hR⟩
    · rintro ⟨pos, row, dict, pages⟩ hR
      dsimp only [Scan.Rows, Scan.shift] at hR ⊢
      change Sim _ _ _ (if (B + row != B + rows) = true then _ else _)
      by_cases h1 : row = rows
      · subst h1
        rw [ite_eq_right (by simp), ite_eq_right (by simp)]
        exact ⟨rfl, hR⟩
      · rw [ite_eq_left (by simp; omega), ite_eq_left (by simp; omega)]
        show Except.error _ = Except.error _
        congr 3
        show _ ++ toString (B + row - B) = _
        rw [Nat.add_sub_cancel_left]; rfl

/-! ## Os chunks de uma coluna -/

/-- As páginas da coluna `nm` no row group `rg`, com as linhas contadas a partir do começo dele. -/
def chunkOf (bs : ByteArray) (nm : String) (rg : Nat × Array ColMeta) : Except String Chunk :=
  match rg.2.find? (·.name == nm) with
  | none => .error s!"coluna '{nm}' ausente num row group"
  | some cm => scanChunk bs cm 0 rg.1

/-- O dicionário de um chunk. -/
def dictOf (t : DType) (bs : ByteArray) (ch : Chunk) : Except String (Option Dict) :=
  match ch.dict with
  | none => .ok none
  | some dp => (decodeDict t bs ch.codec dp).map some

/-- Os chunks dos row groups `rgs`, cada um com a linha em que começa. -/
def chunksFrom (bs : ByteArray) (nm : String) : List (Nat × Array ColMeta) → Nat → Except String (List (Nat × Chunk))
  | [], _ => .ok []
  | rg :: rgs, B => do
    let ch ← chunkOf bs nm rg
    let rest ← chunksFrom bs nm rgs (B + rg.1)
    pure ((B, ch) :: rest)

/-- Largura fixa e bool: decodifica os chunks em ordem no estado `st`. -/
def runChunks (t : DType) (opt : Bool) (bs : ByteArray) : List (Nat × Chunk) → ColState → Except String ColState
  | [], st => .ok st
  | (B, ch) :: cs, st => do
    runChunks t opt bs cs (← runPages t opt (dictOf t bs ch) (pageBuf opt bs ch.codec) B ch.pages.toList st)

/-- Texto: os fragmentos das páginas `ps`. -/
def fragPages (opt : Bool) (d : Except String (Option Dict)) (buf : Page → Except String PageBuf) : List Page → Except String (List Frag)
  | [] => .ok []
  | p :: ps => do
    let d' ← d
    let pb ← buf p
    let f ← decodeStrPage opt d' p pb
    let fs ← fragPages opt d buf ps
    pure (f :: fs)

def fragChunks (t : DType) (opt : Bool) (bs : ByteArray) : List (Nat × Chunk) → Except String (List Frag)
  | [] => .ok []
  | (_, ch) :: cs => do
    let fs ← fragPages opt (dictOf t bs ch) (pageBuf opt bs ch.codec) ch.pages.toList
    let rest ← fragChunks t opt bs cs
    pure (fs ++ rest)

/-- O estado inicial de uma coluna de `n` linhas. -/
def emptyState (t : DType) (opt : Bool) (n : Nat) : ColState :=
  { vals := ByteArray.replicate (if t == .bool then (n + 7) / 8 else n * width t) 0
    valid := if opt then ByteArray.replicate ((n + 7) / 8) 0 else .empty, nulls := 0 }

/-- A coluna inteira, numa thread só. -/
def finishCol (t : DType) (opt : Bool) (bs : ByteArray) (n : Nat) (cs : List (Nat × Chunk)) : Except String ColBufs :=
  if t == .utf8 then do assembleStr n (← fragChunks t opt bs cs)
  else do
    let st ← runChunks t opt bs cs (emptyState t opt n)
    pure { vals := st.vals, offs := .empty, valid := if st.nulls == 0 then none else some st.valid }

/-! ## As tarefas fazem isso -/

/-- A tarefa do dicionário de um chunk. -/
def dictTask (t : DType) (bs : ByteArray) (par : Bool) (ch : Chunk) : Task (Except String (Option Dict)) :=
  match ch.dict with
  | none => Task.pure (.ok none)
  | some dp => spawnIf par fun _ => (decodeDict t bs ch.codec dp).map some

theorem dictTask_get (t : DType) (bs : ByteArray) (par : Bool) (ch : Chunk) : (dictTask t bs par ch).get = dictOf t bs ch := by
  unfold dictTask dictOf
  cases ch.dict with
  | none => rfl
  | some dp => exact spawnIf_get ..

def jobOf (t : DType) (opt : Bool) (bs : ByteArray) (par : Bool) (ch : Chunk) (B : Nat) (p : Page) : Job :=
  (dictTask t bs par ch, p.shift B, spawnIf (par && ch.codec != 0) fun _ => pageBuf opt bs ch.codec (p.shift B))

def jobsOf (t : DType) (opt : Bool) (bs : ByteArray) (par : Bool) (cs : List (Nat × Chunk)) : List Job :=
  cs.flatMap fun x => x.2.pages.toList.map (jobOf t opt bs par x.2 x.1)

theorem forIn_jobs {t : DType} {opt : Bool} {bs : ByteArray} {par : Bool} : ∀ (cs : List (Nat × Chunk)) (st : ColState),
    forIn (jobsOf t opt bs par cs) st (fun j st => do
      let d ← j.1.get
      let pb ← j.2.2.get
      let st ← decodeInto t opt d j.2.1 pb j.2.1.row st
      pure (ForInStep.yield st) : Job → ColState → Except String (ForInStep ColState)) = runChunks t opt bs cs st := by
  intro cs
  induction cs with
  | nil => intro st; rfl
  | cons x cs ih =>
    obtain ⟨B, ch⟩ := x
    have pages : ∀ (ps : List Page) (st : ColState),
        forIn (ps.map (jobOf t opt bs par ch B) ++ jobsOf t opt bs par cs) st (fun j st => do
          let d ← j.1.get
          let pb ← j.2.2.get
          let st ← decodeInto t opt d j.2.1 pb j.2.1.row st
          pure (ForInStep.yield st) : Job → ColState → Except String (ForInStep ColState)) =
        (runPages t opt (dictOf t bs ch) (pageBuf opt bs ch.codec) B ps st >>= runChunks t opt bs cs) := by
      intro ps
      induction ps with
      | nil => intro st; exact ih st
      | cons p ps ihp =>
        intro st
        rw [List.map_cons, List.cons_append, List.forIn_cons]
        unfold runPages
        have e1 : (jobOf t opt bs par ch B p).1.get = dictOf t bs ch := dictTask_get ..
        have e2 : (jobOf t opt bs par ch B p).2.2.get = pageBuf opt bs ch.codec p := spawnIf_get ..
        have e3 : ∀ d pb st, decodeInto t opt d (jobOf t opt bs par ch B p).2.1 pb (jobOf t opt bs par ch B p).2.1.row st =
            decodeInto t opt d p pb (B + p.row) st := fun _ _ _ => by rw [decodeInto_eq, decodeInto_eq]; rfl
        simp only [e1, e2, e3]
        cases hd : dictOf t bs ch with
        | error e => rfl
        | ok d =>
        cases pageBuf opt bs ch.codec p with
        | error e => rfl
        | ok pb =>
        dsimp only [bind, Except.bind]
        cases decodeInto t opt d p pb (B + p.row) st with
        | error e => rfl
        | ok st' => rw [hd] at ihp; exact ihp st'
    intro st
    show forIn (ch.pages.toList.map (jobOf t opt bs par ch B) ++ jobsOf t opt bs par cs) st _ = _
    exact pages _ st

theorem decodeStrPage_shift (opt : Bool) (d : Option Dict) (p : Page) (B : Nat) (pb : PageBuf) :
    decodeStrPage opt d (p.shift B) pb = decodeStrPage opt d p pb := by
  have key : ∀ (f : Frag) (h1 : decodeStrRaw opt d (p.shift B) pb = .ok f) (h2 : decodeStrRaw opt d p pb = .ok f), pageFacts h1 = pageFacts h2 := by
    intro f h1 h2
    unfold pageFacts
    cases d <;> rfl
  cases hr : decodeStrRaw opt d p pb with
  | error e =>
    have hr' : decodeStrRaw opt d (p.shift B) pb = .error e := hr
    unfold decodeStrPage
    split <;> rename_i h1 <;> rw [hr'] at h1 <;> cases h1
    split <;> rename_i h2 <;> rw [hr] at h2 <;> cases h2
    rfl
  | ok f =>
    have hr' : decodeStrRaw opt d (p.shift B) pb = .ok f := hr
    unfold decodeStrPage
    split <;> rename_i h1 <;> rw [hr'] at h1 <;> cases h1
    split <;> rename_i h2 <;> rw [hr] at h2 <;> cases h2
    rw [key]

theorem forIn_frags {t : DType} {opt : Bool} {bs : ByteArray} {par : Bool} : ∀ (cs : List (Nat × Chunk)) (fs : Array Frag),
    forIn (jobsOf t opt bs par cs) fs (fun j fs => do
      let d ← j.1.get
      let pb ← j.2.2.get
      let f ← decodeStrPage opt d j.2.1 pb
      pure (ForInStep.yield (fs.push f)) : Job → Array Frag → Except String (ForInStep (Array Frag))) =
      (fragChunks t opt bs cs).map (fs ++ ·.toArray) := by
  intro cs
  induction cs with
  | nil => intro fs; show Except.ok fs = Except.ok _; simp
  | cons x cs ih =>
    obtain ⟨B, ch⟩ := x
    have pages : ∀ (ps : List Page) (fs : Array Frag),
        forIn (ps.map (jobOf t opt bs par ch B) ++ jobsOf t opt bs par cs) fs (fun j fs => do
          let d ← j.1.get
          let pb ← j.2.2.get
          let f ← decodeStrPage opt d j.2.1 pb
          pure (ForInStep.yield (fs.push f)) : Job → Array Frag → Except String (ForInStep (Array Frag))) = (do
        let gs ← fragPages opt (dictOf t bs ch) (pageBuf opt bs ch.codec) ps
        let rest ← fragChunks t opt bs cs
        pure (fs ++ (gs ++ rest).toArray)) := by
      intro ps
      induction ps with
      | nil =>
        intro fs; refine (ih fs).trans ?_
        show _ = (fragChunks t opt bs cs >>= _)
        cases fragChunks t opt bs cs <;> rfl
      | cons p ps ihp =>
        intro fs
        rw [List.map_cons, List.cons_append, List.forIn_cons]
        unfold fragPages
        have e1 : (jobOf t opt bs par ch B p).1.get = dictOf t bs ch := dictTask_get ..
        have e2 : (jobOf t opt bs par ch B p).2.2.get = pageBuf opt bs ch.codec p := spawnIf_get ..
        have e3 : ∀ d pb, decodeStrPage opt d (jobOf t opt bs par ch B p).2.1 pb = decodeStrPage opt d p pb := fun _ _ => decodeStrPage_shift ..
        simp only [e1, e2, e3]
        cases hd : dictOf t bs ch with
        | error e => rfl
        | ok d =>
        cases pageBuf opt bs ch.codec p with
        | error e => rfl
        | ok pb =>
        dsimp only [bind, Except.bind]
        cases decodeStrPage opt d p pb with
        | error e => rfl
        | ok f =>
          rw [hd] at ihp
          refine (ihp (fs.push f)).trans ?_
          dsimp only [bind, Except.bind, pure, Except.pure]
          cases fragPages opt _ (pageBuf opt bs ch.codec) ps with
          | error e => rfl
          | ok gs =>
            dsimp only
            cases fragChunks t opt bs cs with
            | error e => rfl
            | ok rest => dsimp only; congr 1; simp
    intro fs
    show forIn (ch.pages.toList.map (jobOf t opt bs par ch B) ++ jobsOf t opt bs par cs) fs _ = _
    refine (pages _ fs).trans ?_
    show _ = (do
      let gs ← fragPages opt (dictOf t bs ch) (pageBuf opt bs ch.codec) ch.pages.toList
      let rest ← fragChunks t opt bs cs
      pure (gs ++ rest) : Except String (List Frag)).map _
    cases fragPages opt (dictOf t bs ch) (pageBuf opt bs ch.codec) ch.pages.toList with
    | error e => rfl
    | ok gs => cases fragChunks t opt bs cs <;> rfl

/-- As `Task`s de texto dão, cada uma, o fragmento que o laço em sequência daria. -/
theorem fragTask_get (par opt : Bool) (j : Job) : (fragTask par opt j).get = (do
    let d ← j.1.get
    let pb ← j.2.2.get
    decodeStrPage opt d j.2.1 pb) := by
  unfold fragTask
  cases par <;> rfl

theorem forIn_fragTasks (par opt : Bool) (js : List Job) : ∀ fs : Array Frag,
    forIn (js.map (fragTask par opt)) fs (fun ft fs => do
      let f ← ft.get
      pure (ForInStep.yield (fs.push f)) : Task (Except String Frag) → Array Frag → Except String (ForInStep (Array Frag))) =
    forIn js fs (fun j fs => do
      let d ← j.1.get
      let pb ← j.2.2.get
      let f ← decodeStrPage opt d j.2.1 pb
      pure (ForInStep.yield (fs.push f)) : Job → Array Frag → Except String (ForInStep (Array Frag))) := by
  induction js with
  | nil => intro fs; rfl
  | cons j js ih =>
    intro fs
    rw [List.map_cons, List.forIn_cons, List.forIn_cons, fragTask_get]
    simp only [ih, bind_assoc]

/-- **A tarefa de uma coluna:** dá erro se algum chunk não puder ser varrido; senão, o resultado é percorrer os chunks em ordem. -/
theorem columnTask_eq {bs : ByteArray} {fm : FileMeta} {nm : String} {t : DType} {leaf : Leaf} (hc : checkColumn fm nm t = .ok leaf)
    (rgs : Array (Nat × Array ColMeta)) (n : Nat) (par : Bool) :
    match chunksFrom bs nm rgs.toList 0 with
    | .error e => columnTask bs fm rgs n par nm t = .error e
    | .ok cs => ∃ tk, columnTask bs fm rgs n par nm t = .ok tk ∧ tk.get = finishCol t (leaf.rep == 1) bs n cs := by
  have loop : ∀ (F : Nat × Array ColMeta → Array Job × Nat → Except String (ForInStep (Array Job × Nat))),
      (∀ rg jobs B, F rg (jobs, B) = (match chunkOf bs nm rg with
        | .error e => .error e
        | .ok ch => .ok (.yield (jobs ++ (ch.pages.toList.map (jobOf t (leaf.rep == 1) bs par ch B)).toArray, B + rg.1)))) →
      ∀ (l : List (Nat × Array ColMeta)) (jobs : Array Job) (B : Nat), match chunksFrom bs nm l B with
        | .error e => forIn l (jobs, B) F = .error e
        | .ok cs => ∃ B', forIn l (jobs, B) F = .ok (jobs ++ (jobsOf t (leaf.rep == 1) bs par cs).toArray, B') := by
    intro F hF l
    induction l with
    | nil => intro jobs B; exact ⟨B, by show Except.ok _ = _; simp [jobsOf]⟩
    | cons rg l ih =>
      intro jobs B
      rw [List.forIn_cons, hF]
      unfold chunksFrom
      cases chunkOf bs nm rg with
      | error e => rfl
      | ok ch =>
        have := ih (jobs ++ (ch.pages.toList.map (jobOf t (leaf.rep == 1) bs par ch B)).toArray) (B + rg.1)
        dsimp only [bind, Except.bind] at this ⊢
        cases hl : chunksFrom bs nm l (B + rg.1) with
        | error e => rw [hl] at this; exact this
        | ok cs =>
          rw [hl] at this
          obtain ⟨B', h⟩ := this
          refine ⟨B', h.trans ?_⟩
          simp [jobsOf]
  have shift : ∀ (rg : Nat × Array ColMeta) (cm : ColMeta) (B : Nat), rg.2.find? (·.name == nm) = some cm →
      Sim (Chunk.shift B) (fun _ => True) (chunkOf bs nm rg) (scanChunk bs cm B rg.1) := by
    intro rg cm B h
    have := scanChunk_shift bs cm B rg.1
    unfold chunkOf; rw [h]; dsimp only
    cases hs : scanChunk bs cm 0 rg.1 with
    | error e => rw [hs] at this; exact this
    | ok ch => rw [hs] at this; exact ⟨this.1, trivial⟩
  unfold columnTask
  rw [hc]
  simp only [← Array.forIn_toList]
  have L := fun F hF => loop F hF rgs.toList #[] 0
  have fin : ∀ (x : Except String (Array Job × Nat)) (K : Array Job × Nat → Except String (Task (Except String ColBufs))),
      (match chunksFrom bs nm rgs.toList 0 with
        | .error e => x = .error e
        | .ok cs => ∃ B', x = .ok (#[] ++ (jobsOf t (leaf.rep == 1) bs par cs).toArray, B')) →
      (∀ cs B', ∃ tk, K (#[] ++ (jobsOf t (leaf.rep == 1) bs par cs).toArray, B') = .ok tk ∧ tk.get = finishCol t (leaf.rep == 1) bs n cs) →
      (match chunksFrom bs nm rgs.toList 0 with
        | .error e => (x >>= K) = .error e
        | .ok cs => ∃ tk, (x >>= K) = .ok tk ∧ tk.get = finishCol t (leaf.rep == 1) bs n cs) := by
    intro x K h hK
    cases hcs : chunksFrom bs nm rgs.toList 0 with
    | error e => rw [hcs] at h; rw [show x = .error e from h]; rfl
    | ok cs => rw [hcs] at h; obtain ⟨B', h⟩ := h; rw [h]; exact hK cs B'
  refine fin _ _ (L _ ?_) ?_
  · rintro rg jobs B
    obtain ⟨rows, cms⟩ := rg
    dsimp only
    cases hf : cms.find? (·.name == nm) with
    | none => unfold chunkOf; rw [hf]; rfl
    | some cm =>
      have hs := shift (rows, cms) cm B hf
      dsimp only at hs ⊢
      cases hco : chunkOf bs nm (rows, cms) with
      | error e => rw [hco] at hs; rw [show scanChunk bs cm B rows = .error e from hs]; rfl
      | ok ch =>
        rw [hco] at hs; rw [show scanChunk bs cm B rows = .ok (ch.shift B) from hs.1]
        have ok_bind : ∀ {α β : Type} (x : α) (g : α → Except String β), (Except.ok x >>= g) = g x := fun _ _ => rfl
        simp only [ok_bind]
        rw [List.forIn_pure_yield_eq_foldl]
        refine congrArg (fun x : Array Job => Except.ok (ForInStep.yield (x, B + rows)))
          ((foldl_push_map (ch.shift B).pages (fun pg : Page => ((dictTask t bs par (ch.shift B), pg,
            spawnIf (par && (ch.shift B).codec != 0) fun _ => pageBuf (leaf.rep == 1) bs (ch.shift B).codec pg) : Job)) jobs).trans ?_)
        congr 1
        apply Array.ext'; simp [Chunk.shift, jobOf, dictTask]
  · intro cs B'
    refine ⟨_, rfl, ?_⟩
    have key : ∀ (f : List Unit → Except String ColBufs) (ts : List (Task Unit)),
        (∀ us, f us = finishCol t (leaf.rep == 1) bs n cs) →
        (if par = true then Task.mapList f ts else Task.pure (f [])).get = finishCol t (leaf.rep == 1) bs n cs := by
      intro f ts h
      split
      · exact mapList_get _ _ h _
      · exact h []
    refine key _ _ fun _ => ?_
    unfold finishCol
    dsimp only
    have ej : ∀ l : List Job, (#[] ++ l.toArray).toList = l := by simp
    rw [ej]
    by_cases hu : (t == .utf8) = true
    · simp only [ite_eq_left hu, Array.toList_map, ej]
      rw [forIn_fragTasks, forIn_frags cs #[]]
      cases fragChunks t (leaf.rep == 1) bs cs with
      | error e => rfl
      | ok fs => show assembleStr n (#[] ++ fs.toArray).toList = assembleStr n fs; simp
    · rw [ite_eq_right hu, ite_eq_right hu]
      have := forIn_jobs (t := t) (opt := leaf.rep == 1) (bs := bs) (par := par) cs (emptyState t (leaf.rep == 1) n)
      rw [← this]
      rfl

end Tabulean.Parquet
