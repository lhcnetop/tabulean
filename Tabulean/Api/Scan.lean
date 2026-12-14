import Tabulean.Api.Lazy
import Tabulean.Parquet

/-! # `scanParquet`: plano lazy sobre um arquivo (`pl.scan_parquet`)

```lean
let df ← (scanParquet Taxi "taxi.parquet"
  |>.filter (col "fare_amount" >. 30.0)
  |>.select sel![col "PULocationID", total := col "fare_amount" + col "tip_amount"]
  |>.head 10).collectIO
```

`scanParquet σ path` não toca no disco. O schema `σ` é conferido contra o arquivo na execução
(`parquet_schema%` o lê na compilação).

**Semântica**: ler o arquivo inteiro e depois aplicar o plano (`ScanPlan.denote`). Como ler pode
falhar, a denotação é relativa ao conteúdo dos arquivos (`Files`) e devolve `Except`.

**Interface para a leitura física** (frente Parquet): escrever um `exec` que lê só as colunas e
os row groups necessários e provar `ScanPlan.Implements exec`. A execução de referência,
`ScanPlan.runWith`, lê tudo. As reescritas de `Plan` já valem aqui (`ScanPlan.denote_optimize`),
e o filtro empurrado até a origem aparece como `.filter (.scan arquivo) e`. -/

namespace Tabulean

/-- Arquivo Parquet de schema `σ`, ainda não lido. -/
structure ParquetFile (σ : Schema) where
  path : System.FilePath

instance : ExplainSrc ParquetFile := ⟨fun {σ} f => s!"PARQUET SCAN {f.path}; {σ.map (·.1)}"⟩

/-- Plano lógico sobre um arquivo Parquet. -/
abbrev ScanPlan : Schema → Type := PlanOf ParquetFile

/-- `pl.scan_parquet(path)`: começa um plano lazy; nada é lido até `collectIO`. -/
def scanParquet (σ : Schema) (path : System.FilePath) : ScanPlan σ := .scan ⟨path⟩

/-- Conteúdo dos arquivos no momento da leitura. -/
abbrev Files := System.FilePath → Except String ByteArray

namespace PlanOf
variable {S S' : Schema → Type}

/-- Troca a origem do plano, por uma função que pode falhar. -/
def mapSrc (f : {σ : Schema} → S σ → Except String (S' σ)) : {σ : Schema} → PlanOf S σ → Except String (PlanOf S' σ)
  | _, .scan src => (f src).map .scan
  | _, .filter p e => (mapSrc f p).map (.filter · e)
  | _, .select p es => (mapSrc f p).map (.select · es)
  | _, .withCols p es U => (mapSrc f p).map (.withCols · es U)
  | _, .sort p ks => (mapSrc f p).map (.sort · ks)
  | _, .slice p o n => (mapSrc f p).map (.slice · o n)

theorem mapSrc_pushFilter (f : {σ : Schema} → S σ → Except String (S' σ)) {σ : Schema} (p : PlanOf S σ)
    (e : Expr σ .bool) : (pushFilter p e).mapSrc f = (p.mapSrc f).map (pushFilter · e) := by
  induction p with
  | scan src => simp only [pushFilter, mapSrc]; cases f src <;> rfl
  | filter p a ih => simp only [pushFilter, mapSrc, ih]; cases mapSrc f p <;> rfl
  | sort p ks _ => simp only [pushFilter, mapSrc]; cases mapSrc f p <;> rfl
  | slice p o n _ => simp only [pushFilter, mapSrc]; cases mapSrc f p <;> rfl
  | select p es ih =>
    simp only [pushFilter]
    split
    · rename_i e' he
      simp only [mapSrc, ih]; cases mapSrc f p <;> simp [Except.map, pushFilter, he]
    · rename_i he
      simp only [mapSrc]; cases mapSrc f p <;> simp [Except.map, pushFilter, he]
  | withCols p es U ih =>
    simp only [pushFilter]
    split
    · rename_i e' he
      simp only [mapSrc, ih]; cases mapSrc f p <;> simp [Except.map, pushFilter, he]
    · rename_i he
      simp only [mapSrc]; cases mapSrc f p <;> simp [Except.map, pushFilter, he]

/-- Otimizar antes ou depois de ler dá no mesmo: o otimizador não olha a origem. -/
theorem mapSrc_optimize (f : {σ : Schema} → S σ → Except String (S' σ)) {σ : Schema} (p : PlanOf S σ) :
    (optimize p).mapSrc f = (p.mapSrc f).map optimize := by
  induction p with
  | scan src => simp only [optimize, mapSrc]; cases f src <;> rfl
  | filter p e ih => simp only [optimize, mapSrc_pushFilter, ih, mapSrc]; cases mapSrc f p <;> rfl
  | select p es ih | withCols p es U ih | sort p ks ih | slice p o n ih =>
    simp only [optimize, mapSrc, ih]; cases mapSrc f p <;> rfl

/-- O arquivo de origem do plano. -/
def path : {σ : Schema} → PlanOf ParquetFile σ → System.FilePath
  | _, .scan src => src.path
  | _, .filter p _ | _, .select p _ | _, .withCols p _ _ | _, .sort p _ | _, .slice p _ _ => p.path

end PlanOf

namespace ScanPlan
variable {σ : Schema}

/-- Lê o arquivo inteiro e devolve o mesmo plano sobre os dados na memória. -/
def load (files : Files) (p : ScanPlan σ) : Except String (Plan σ) :=
  p.mapSrc fun {τ} src => do Parquet.readBytes τ (← files src.path)

/-- **Denotação**: ler tudo e depois aplicar o plano. Erro se o arquivo não puder ser lido. -/
def denote (files : Files) (p : ScanPlan σ) : Except String (List (Row σ)) :=
  (load files p).map PlanOf.denote

/-- Execução de referência: lê tudo e roda o plano na memória. -/
def runWith (files : Files) (p : ScanPlan σ) (opt : Bool := true) : Except String (DataFrame σ) :=
  (load files p).map (PlanOf.run · opt)

/-- A execução de referência dá as linhas da denotação, e falha só quando ela falha. -/
theorem toRows_runWith (files : Files) (p : ScanPlan σ) (opt : Bool) :
    (runWith files p opt).map DataFrame.toRows = denote files p := by
  unfold runWith denote
  cases load files p with
  | error _ => rfl
  | ok q => exact congrArg Except.ok (PlanOf.toRows_run q opt)

/-- **O otimizador preserva a semântica**, com a origem ainda no disco. -/
theorem denote_optimize (files : Files) (p : ScanPlan σ) : denote files (PlanOf.optimize p) = denote files p := by
  unfold denote load
  rw [PlanOf.mapSrc_optimize]
  cases PlanOf.mapSrc _ p with
  | error _ => rfl
  | ok q => exact congrArg Except.ok (PlanOf.denote_optimize q)

/-- **Contrato da leitura física**: sempre que ler tudo funciona, `exec` também funciona e dá as
mesmas linhas, na mesma ordem. Quando ler tudo falha, `exec` é livre: pode responder sem notar
o defeito, se ele estiver numa parte que não precisou ler. -/
def Implements (exec : {σ : Schema} → Files → ScanPlan σ → Except String (DataFrame σ)) : Prop :=
  ∀ {σ : Schema} (files : Files) (p : ScanPlan σ) (rows : List (Row σ)),
    denote files p = .ok rows → ∃ df, exec files p = .ok df ∧ df.toRows = rows

/-- A execução de referência cumpre o contrato. -/
theorem runWith_implements (opt : Bool) : Implements fun files p => runWith files p opt := by
  intro σ files p rows h
  rw [← toRows_runWith files p opt] at h
  cases hr : runWith files p opt with
  | error _ => rw [hr] at h; cases h
  | ok df => rw [hr] at h; exact ⟨df, hr, Except.ok.inj h⟩

/-- Quem cumpre o contrato pode otimizar o plano antes. -/
theorem Implements.optimize {exec : {σ : Schema} → Files → ScanPlan σ → Except String (DataFrame σ)}
    (h : Implements exec) : Implements fun files p => exec files (PlanOf.optimize p) :=
  fun files p rows hp => h files _ rows ((denote_optimize files p).trans hp)

end ScanPlan

/-- `collect()` de um plano sobre arquivo. Lê o arquivo inteiro (execução de referência). -/
def PlanOf.collectIO {σ : Schema} (p : PlanOf ParquetFile σ) (opt : Bool := true) : IO (DataFrame σ) := do
  let bs ← IO.FS.readBinFile p.path
  match ScanPlan.runWith (fun _ => .ok bs) p opt with
  | .ok df => pure df
  | .error e => throw (IO.userError s!"{p.path}: {e}")

end Tabulean
