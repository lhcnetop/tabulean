import Tabulean
import Tabulean.Dyn
import Lean

/-! # Contratos congelados, por nível

uso, na raiz do repositório e depois de `lake build`: `lake env lean scripts/Contratos.lean`

Os arquivos `contratos/*.md` dizem o que a biblioteca promete, um nível por arquivo. São gerados do código compilado a partir dos modelos
de `contratos/fonte/`. Este script gera tudo de novo e falha (código de saída 1) se:
1. algum texto diferir do que está em `contratos/`: um enunciado, uma estrutura, uma definição de que um enunciado depende, uma instância de
   uma classe que ele usa;
2. a **forma compilada** de uma dessas definições mudar sem o texto mudar (`contratos/impressoes.txt`);
3. um contrato depender de um axioma além de `propext`, `Classical.choice` e `Quot.sound`;
4. uma operação pública não tiver contrato, nem definição mostrada, nem linha em `contratos/fonte/sem-contrato.txt`; ou se uma linha de lá
   sobrar.

Para atualizar depois de mudar um contrato de propósito: `CONTRATOS_ATUALIZA=1 lake env lean scripts/Contratos.lean`. A regra 4 não se
resolve assim: a linha em `sem-contrato.txt` é escrita à mão, com o motivo.

## Modelos

Um modelo é Markdown. Linhas que começam com `@`:
- `@modulos M …`: as definições de apoio destes módulos (e dos que começam por `M.`) pertencem a este nível;
- `@def D …`: mostra a estrutura ou a definição. Para uma operação, quer dizer que a definição, congelada, é o contrato;
- `@contrato Op … := T …`: mostra a assinatura das operações e os teoremas. O corpo das operações fica de fora: o teorema é o que vale;
- `@fronteira D …`: só a assinatura de uma definição de que os enunciados dependem. O corpo não é congelado; o texto em volta diz por quê;
- `@teorema T …`: um teorema que não é de uma operação só;
- `@tipos`: a tabela por tipo de coluna;
- `@apoio`: as outras definições de que os enunciados dependem;
- `@semcontrato`: as operações sem contrato, com os motivos;
- `@indice`: a tabela dos arquivos.
Os nomes são relativos a `Tabulean`; os de módulo são completos.

`CONTRATOS_PORQUE="D …"` mostra por que caminho cada `D` chegou a um arquivo: do enunciado, no fim da linha, até ele. -/

open Lean Meta Elab Command

namespace Contratos

def permitidos : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def pasta : System.FilePath := "contratos"
def fonte : System.FilePath := pasta / "fonte"

/-- Versões rápidas que trazem a prova de que dão o mesmo que a definição. O significado não depende delas: ficam fora do que é congelado. -/
def rapidas : List Name :=
  [``Tabulean.Kern1, ``Tabulean.Kern2, ``Tabulean.KernOpt, ``Tabulean.Kern, ``Tabulean.Direct, ``Tabulean.PerGroup, ``Tabulean.WinKern]

/-- Campos de uma estrutura que são algoritmos, cada um com um campo de prova que diz o que ele dá. Também ficam de fora do que é congelado numa
instância; a estrutura os mostra. -/
def camposRapidos : List (Name × List Name) := [(``Tabulean.JoinOn, [`inner, `left, `one?, `idx])]

/-- Tipos que o usuário manipula. -/
def tiposPublicos : List Name :=
  [``Tabulean.DataFrame, ``Tabulean.GroupBy, ``Tabulean.Expr, ``Tabulean.StrExpr, ``Tabulean.DtExpr, ``Tabulean.DateExpr, ``Tabulean.InstantExpr,
   ``Tabulean.TimeExpr, ``Tabulean.DurationExpr, ``Tabulean.DurationDtExpr, ``Tabulean.InstantDuration, ``Tabulean.InstantDurationDt,
   ``Tabulean.AggExpr, ``Tabulean.WinExpr, ``Tabulean.PlanOf, ``Tabulean.PlanOf.Grouped, ``Tabulean.Plan, ``Tabulean.ScanPlan, ``Tabulean.Checked,
   ``Tabulean.Rule, ``Tabulean.Contract, ``Tabulean.DataFrame.SortKey, ``Tabulean.DataFrame.TopKey]

/-- Espaços de nomes em que toda função é pública, além dos de `tiposPublicos`: os valores que entram em literais. -/
def espacosPublicos : List Name :=
  tiposPublicos ++ [``Tabulean.Timestamp, ``Tabulean.TimestampMs, ``Tabulean.TimestampNs, ``Tabulean.Date, ``Tabulean.Time, ``Tabulean.Decimal]

/-- Módulos em que também são públicas as funções de `Column`. -/
def modulosColuna : List Name := [`Tabulean.Column, `Tabulean.Ops]
/-- Uma função de `Parquet` é pública se fala de um frame ou de um arquivo, ou se está em `moduloEsquema`; as outras são o miolo do formato. -/
def tiposParquet : List Name := [``Tabulean.DataFrame, ``System.FilePath]
def moduloEsquema : Name := `Tabulean.IO.ParquetSchemaOf

/-! ## O que é cada constante -/

def daLib (n : Name) : Bool := (`Tabulean).isPrefixOf (privateToUserName n)

/-- O tipo do resultado, sem os argumentos nem o `Option`. -/
partial def cabeca : Expr → Option Name
  | .forallE _ _ b _ => cabeca b
  | .mdata _ e => cabeca e
  | e => match e.getAppFn with
    | .const ``Option _ => e.getAppArgs[0]?.bind cabeca
    | .const n _ => some n
    | _ => none

def ehRapida (env : Environment) (c : Name) : Bool :=
  !rapidas.contains c && match env.find? c with
    | some i => ((cabeca i.type).map rapidas.contains).getD false
    | none => false

def ehTeorema (env : Environment) (c : Name) : Bool := env.find? c matches some (.thmInfo _)

/-- O que o usuário lê no lugar de `c`: a estrutura, para um campo ou construtor; o tipo, para os recursores dele. -/
partial def dono (env : Environment) (c : Name) : Name :=
  match env.find? c with
  | some (.ctorInfo i) => i.induct
  | some (.recInfo i) => i.getMajorInduct
  | _ =>
    if let some p := env.getProjectionFnInfo? c then (env.find? p.ctorName).elim c fun | .ctorInfo i => i.induct | _ => c
    else if (isAuxRecursor env c || isNoConfusion env c) && env.contains c.getPrefix then c.getPrefix
    else match c with
      | .str p s => if (s == "ctorIdx" || s == "toCtorIdx" || s == "noConfusionType" || s == "ctorElim" || s == "ctorElimType") then p else c
      | _ => c

/-- Peça que o compilador cria e ninguém escreve (`match_1`, `_proof_2`, …): entra na conta de quem a usa. -/
def ehPeca (env : Environment) (c : Name) : Bool := daLib c && ((privateToUserName c).isInternalDetail || isMatcherCore env c)

/-! ## Impressão digital e dependências da forma compilada -/

structure Mem where
  exprs : Std.HashMap Expr UInt64 := {}
  pecas : Std.HashMap Name (UInt64 × NameSet) := {}
  /-- Dependências do que está sendo percorrido. -/
  deps : NameSet := {}

abbrev M := StateT Mem CoreM

def une (a b : NameSet) : NameSet := b.foldl (init := a) fun s n => s.insert n

mutual
/-- Percorre `e`: devolve a impressão digital e junta as dependências. Provas e versões rápidas contam como um sinal fixo. -/
partial def anda (e : Expr) : M UInt64 := do
  if let some h := (← get).exprs[e]? then return h
  let env ← getEnv
  let h ← match e with
    | .mdata _ e => anda e
    | .bvar i => pure (mixHash 11 (hash i))
    | .sort l => pure (mixHash 13 (hash (toString l)))
    | .lit l => pure (mixHash 17 (match l with | .natVal n => hash (toString n) | .strVal s => hash s))
    | .proj s i e => do usa s; return mixHash (mixHash 19 (hash (toString s))) (mixHash (hash i) (← anda e))
    | .lam _ t b _ => do pure (mixHash 23 (mixHash (← anda t) (← anda b)))
    | .forallE _ t b _ => do pure (mixHash 29 (mixHash (← anda t) (← anda b)))
    | .letE _ t v b _ => do pure (mixHash 31 (mixHash (← anda t) (mixHash (← anda v) (← anda b))))
    | .const c _ => constante c
    | .app f a =>
      if let .const c _ := e.getAppFn then
        if let some (.ctorInfo i) := env.find? c then
          if let some (_, fora) := camposRapidos.find? (·.1 == i.induct) then
            usa i.induct
            let campos := getStructureFields env i.induct
            let mut h := mixHash 47 (hash (toString c))
            for a in e.getAppArgs, k in [0:e.getAppNumArgs] do
              unless i.numParams ≤ k && fora.contains (campos.getD (k - i.numParams) .anonymous) do h := mixHash h (← anda a)
            return h
        if ehTeorema env c then pure 3 else if ehRapida env c then pure 5 else pure (mixHash 37 (mixHash (← anda f) (← anda a)))
      else pure (mixHash 37 (mixHash (← anda f) (← anda a)))
    | .fvar _ | .mvar _ => pure 0
  modify fun s => { s with exprs := s.exprs.insert e h }
  return h

partial def usa (c : Name) : M Unit := do
  let env ← getEnv
  if daLib c then modify fun s => { s with deps := s.deps.insert (dono env c) }

partial def constante (c : Name) : M UInt64 := do
  let env ← getEnv
  if ehTeorema env c then return 3
  if ehRapida env c then return 5
  unless ehPeca env c && dono env c == c do
    usa c
    return mixHash 41 (hash (toString (privateToUserName c)))
  if let some (h, ds) := (← get).pecas[c]? then
    modify fun s => { s with deps := une s.deps ds }
    return h
  modify fun s => { s with pecas := s.pecas.insert c (43, {}) }
  let (h, ds) ← conteudo c false
  modify fun s => { s with pecas := s.pecas.insert c (h, ds), deps := une s.deps ds }
  return h

/-- Impressão e dependências de uma constante, isoladas do que está em curso. A memória de expressões recomeça: ela não guarda dependências. -/
partial def conteudo (c : Name) (soTipo : Bool) : M (UInt64 × NameSet) := do
  let fora ← get
  set { fora with exprs := {}, deps := {} }
  let env ← getEnv
  let some i := env.find? c | throwError "{c} não existe"
  let mut h ← anda i.type
  unless soTipo do
    match i with
    | .defnInfo d => h := mixHash h (← anda d.value)
    | .opaqueInfo d => h := mixHash h (← anda d.value)
    | .inductInfo d => for k in d.ctors do h := mixHash h (mixHash (hash (toString k)) (← anda (env.find? k).get!.type))
    | _ => pure ()
  let s ← get
  set { s with exprs := fora.exprs, deps := fora.deps }
  return (h, s.deps.erase c)
end

/-! ## Texto de uma declaração -/

def largura : Nat := 110

def noNivel {α : Type} (x : MetaM α) : MetaM α :=
  withTheReader Core.Context (fun c => { c with currNamespace := `Tabulean, openDecls := [.simple `Tabulean []] }) x

def curto (c : Name) : Name := (privateToUserName c).replacePrefix `Tabulean .anonymous

def assinatura (c : Name) : MetaM String := noNivel do
  let s := (← PrettyPrinter.ppSignature c).fmt.pretty largura
  return if s.startsWith "Tabulean." then (s.drop 9).toString else s

structure Fontes where
  arqs : Std.HashMap Name (String × FileMap) := {}

abbrev F := StateRefT Fontes MetaM

def arquivoDe (m : Name) : System.FilePath := (m.components.foldl (fun (p : System.FilePath) c => p / c.toString) ".").addExtension "lean"

def fonteDe (m : Name) : F FileMap := do
  if let some (_, f) := (← get).arqs[m]? then return f
  let s := (← IO.FS.readFile (arquivoDe m)).replace "\r\n" "\n"
  let f := FileMap.ofString s
  modify fun x => { arqs := x.arqs.insert m (s, f) }
  return f

def moduloDe (env : Environment) (c : Name) : Name := ((env.getModuleIdxFor? c).map fun i => env.header.moduleNames[i.toNat]!).getD .anonymous

/-- Os `by …` mais de fora. -/
partial def provas (s : Syntax) (acc : Array (String.Pos.Raw × String.Pos.Raw) := #[]) : Array (String.Pos.Raw × String.Pos.Raw) :=
  if s.isOfKind ``Parser.Term.byTactic then match s.getPos?, s.getTailPos? with
    | some a, some b => acc.push (a, b)
    | _, _ => acc
  else s.getArgs.foldl (fun acc x => provas x acc) acc

partial def acha (k : SyntaxNodeKind) (s : Syntax) : Option Syntax :=
  if s.isOfKind k then some s else s.getArgs.findSome? (acha k)

def sub (s : String) (a b : String.Pos.Raw) : String := String.Pos.Raw.extract s a b

/-- `src` entre `a` e `b`, trocando cada trecho de `cortes` pelo seu texto. -/
def recorta (src : String) (a b : String.Pos.Raw) (cortes : Array (String.Pos.Raw × String.Pos.Raw × String)) : String := Id.run do
  let mut out := ""
  let mut p := a
  for (x, y, t) in cortes.qsort (fun u v => u.1.byteIdx < v.1.byteIdx) do
    if x.byteIdx < p.byteIdx || y.byteIdx > b.byteIdx then continue
    out := out ++ sub src p x ++ t
    p := y
  return out ++ sub src p b

/-- Campos de uma instância que são provas ou versões rápidas. -/
def camposFora (c : Name) : MetaM (List Name) := do
  let env ← getEnv
  let some s := cabeca (env.find? c).get!.type | return []
  unless isStructure env s do return []
  let rapidos := ((camposRapidos.find? (·.1 == s)).map (·.2)).getD []
  (getStructureFields env s).toList.filterM fun f => do
    if rapidos.contains f then return true
    let some p := (getFieldInfo? env s f).map (·.projFn) | return false
    if ehRapida env p then return true
    forallTelescope (← getConstInfo p).type fun _ t => isProp t

def limpa (s : String) : String :=
  "\n".intercalate (((s.splitOn "\n").map fun l => l.trimAsciiEnd.toString).filter fun l => !l.isEmpty)

/-- O texto da declaração: a assinatura completa, do código compilado, e o corpo como foi escrito, sem provas nem versões rápidas. Vazio, se
não há o que mostrar além do tipo a que ela pertence: uma peça de um construtor, uma instância de `deriving`. -/
def declaracao (c : Name) : F String := do
  let env ← getEnv
  let some r ← findDeclarationRanges? c | return s!"{← assinatura c}"
  let fm ← fonteDe (moduloDe env c)
  let a := fm.ofPosition r.range.pos
  let b := fm.ofPosition r.range.endPos
  let src := sub fm.source a b
  let info := (env.find? c).get!
  match Parser.runParserCategory env `command src with
  | .error _ =>
    -- não é uma declaração: um construtor, a classe de um `deriving`, ou um comando que cria instâncias
    if (env.find? c.getPrefix) matches some (.inductInfo _) && !(← isInstance c) || !(src.any fun x => x == ' ') then return ""
    return s!"{if (← isInstance c) then "instance" else "def"} {← assinatura c}\n  -- criada por `{((limpa src).splitOn "\n").headD ""}`"
  | .ok stx =>
    let some d := stx.getArgs[1]? | return limpa src
    let fim := src.rawEndPos
    if info matches .inductInfo _ then
      let ini := (d.getPos?).getD 0
      return limpa (sub src ini fim)
    let palavra := if (← isInstance c) then "instance" else if d.isOfKind ``Parser.Command.abbrev then "abbrev" else "def"
    -- `declVal`: `:= …`, `| … => …` ou `where …`
    let ks := [``Parser.Command.declValSimple, ``Parser.Command.declValEqns, ``Parser.Command.whereStructInst]
    let some v := ks.findSome? fun k => acha k d | return limpa src
    let ini := (v.getPos?).getD 0
    let mut cortes := (provas v).map fun (x, y) => (x, y, "‹prova›")
    let mut fora : List String := []
    if let some t := acha ``Parser.Termination.suffix v then
      if let (some x, some y) := (t.getPos?, t.getTailPos?) then cortes := cortes.push (x, y, "")
    if let some fs := acha ``Parser.Term.structInstFields v then
      let ruins ← camposFora c
      for f in fs.getArgs.flatMap (fun x => if x.isOfKind ``Parser.Term.structInstField then #[x] else x.getArgs) do
        unless f.isOfKind ``Parser.Term.structInstField do continue
        let nm := (acha identKind f).elim .anonymous (·.getId)
        if ruins.contains nm then
          if let (some x, some y) := (f.getPos?, f.getTailPos?) then
            cortes := (cortes.filter fun k => k.1.byteIdx < x.byteIdx || k.1.byteIdx ≥ y.byteIdx).push (x, y, "")
            fora := fora ++ [toString nm]
    let corpo := limpa (recorta src ini fim cortes)
    let nota := if fora.isEmpty then "" else s!"\n  -- de fora, provas e versões rápidas: {", ".intercalate fora}"
    let sep := if corpo.startsWith "|" then "\n  " else " "
    return s!"{palavra} {← assinatura c}{sep}{corpo}{nota}"

def doc (c : Name) : CoreM String := do
  let some d ← findDocString? (← getEnv) c | return ""
  return limpa d.trimAscii.toString ++ "\n\n"

/-! ## Axiomas -/

/-- Todos os axiomas de que `c` depende; cada constante é visitada uma vez. -/
partial def axiomasDe (env : Environment) (c : Name) : StateM (Std.HashMap Name (Array Name)) (Array Name) := do
  if let some r := (← get)[c]? then return r
  modify (·.insert c #[])
  let some info := env.find? c | return #[]
  let mut deps := info.type.getUsedConstants
  if let .inductInfo i := info then deps := deps ++ i.ctors
  if let some e := info.value? (allowOpaque := true) then deps := deps ++ e.getUsedConstants
  let mut r := if info matches .axiomInfo _ then #[c] else #[]
  for d in deps do
    for a in ← axiomasDe env d do
      unless r.contains a do r := r.push a
  modify (·.insert c r)
  return r

/-! ## Operações públicas -/

def ehFuncao (c : Name) : MetaM Bool := do
  let env ← getEnv
  if c.isInternalDetail || isPrivateName c then return false
  let some i := env.find? c | return false
  unless i matches .defnInfo _ | .opaqueInfo _ do return false
  if env.isProjectionFn c || isAuxRecursor env c || isNoConfusion env c || isMatcherCore env c || dono env c != c then return false
  -- sem lugar no código, é o compilador quem cria; tática não é operação
  return (← findDeclarationRanges? c).isSome && !(c.getString!.startsWith "tactic")

/-- Uma função de um espaço público; uma função de `Tabulean`, ou uma instância, que recebe ou devolve um tipo público; uma função de coluna
nos módulos que as definem; uma função de Parquet que fala de um frame ou de um arquivo. Fica de fora o motor, `Tabulean.Dyn`, que tem o seu arquivo. -/
def ehOperacao (m c : Name) : MetaM Bool := do
  if (`Tabulean.Dyn).isPrefixOf m then return false
  unless ← ehFuncao c do return false
  let env ← getEnv
  let p := c.getPrefix
  let inst ← isInstance c
  if !inst then
    if espacosPublicos.contains p then return true
    if p == ``Tabulean.Column && modulosColuna.contains m then return true
    if p == `Tabulean.Parquet then return m == moduloEsquema || (env.find? c).get!.type.getUsedConstants.any tiposParquet.contains
  if inst || p == `Tabulean then
    return (env.find? c).get!.type.getUsedConstants.any tiposPublicos.contains
  return false

/-! ## Tabela por tipo de coluna -/

open Tabulean in
/-- Um exemplo de cada tipo. A lista é conferida com os construtores de `DType`. -/
def tipos : List DType :=
  [.bool, .int8, .int16, .int32, .int64, .uint8, .uint16, .uint32, .uint64, .float32, .float64, .utf8, .date, .timestamp, .timestampMs, .timestampNs,
   .time, .decimal 18 2]

def exprDe : Tabulean.DType → MetaM Expr
  | .decimal p s _ => do
    let ok ← mkDecideProof (mkApp2 (mkConst ``Tabulean.Decimal.Ok) (mkRawNatLit p) (mkRawNatLit s))
    return mkApp3 (mkConst ``Tabulean.DType.decimal) (mkRawNatLit p) (mkRawNatLit s) ok
  | t => return mkConst (toString (repr t)).toName

/-- Tudo aqui é calculado das definições: `DType.Store`, `DType.Val`, `DType.canon` e `Parquet.ColWF`, abertas para cada tipo. -/
def tabelaDeTipos : MetaM String := noNivel do
  let pp (e : Expr) : MetaM String := return s!"`{(← ppExpr e).pretty 200}`"
  let mut vistos : List Name := []
  let mut out := "| Tipo | Na memória, para `n` linhas | Bytes por valor | Valor em Lean | O que gravar e ler muda (`canon`) | O que a boa formação exige (`ColWF`) |\n|---|---|---|---|---|---|\n"
  for t in tipos do
    let te ← exprDe t
    let k := te.getAppFn.constName!
    vistos := k :: vistos
    let mem := match t.layout with
      | .bit => "`Bitmap n`" | .w8 => "`Buf UInt8 n`" | .w16 => "`Buf UInt16 n`" | .w32 => "`Buf UInt32 n`" | .w64 => "`Buf UInt64 n`" | .str => "`StrBuf n`"
    let larg := match t.layout with
      | .bit => "1/8 (um bit)" | .w8 => "1" | .w16 => "2" | .w32 => "4" | .w64 => "8" | .str => "4 da posição, mais os do texto"
    let nome := match t with | .decimal .. => "decimal p s" | _ => k.getString!
    let val ← whnfR (mkApp (mkConst ``Tabulean.DType.Val) te)
    let val ← match t with | .decimal .. => pure "`Decimal p s`" | _ => pp val
    let linha ← withLocalDeclD `n (mkConst ``Nat) fun n => do
      -- a coluna "na memória" é conferida com o tipo compilado
      let dito ← match t.layout with
        | .bit => pure (mkApp (mkConst ``Tabulean.Bitmap) n)
        | .str => pure (mkApp (mkConst ``Tabulean.StrBuf) n)
        | l => do
          let w := match l with | .w8 => ``UInt8 | .w16 => ``UInt16 | .w32 => ``UInt32 | _ => ``UInt64
          mkAppOptM ``Tabulean.Buf #[mkConst w, none, n]
      unless ← isDefEq (mkApp2 (mkConst ``Tabulean.DType.Store) te n) dito do throwError "a forma de {k} na memória não é {dito}"
      let canon ← withLocalDeclD `x (mkApp (mkConst ``Tabulean.DType.Val) te) fun x => do
        let y ← withTransparency .default <| unfoldDefinition (mkApp2 (mkConst ``Tabulean.DType.canon) te x)
        let y ← whnfCore y
        if y == x then pure "nada" else pp y
      let wf ← withLocalDeclD `c (mkApp2 (mkConst ``Tabulean.Column) te n) fun c => do
        let p ← whnfCore (← unfoldDefinition (mkApp3 (mkConst ``Tabulean.Parquet.ColWF) te n c))
        if p.isConstOf ``True then pure "nada: o tipo já garante" else pp p
      pure s!"| `{nome}` | {mem} | {larg} | {val} | {canon} | {wf} |\n"
    out := out ++ linha
  let .inductInfo i ← getConstInfo ``Tabulean.DType | return out
  for k in i.ctors do unless vistos.contains k do throwError "a tabela de tipos não tem {k}: acrescente-o em `Contratos.tipos`"
  return out ++ "\n"

/-! ## Modelos -/

inductive Item where
  | texto (s : String)
  | defs (ns : List Name)
  | contrato (ops ts : List Name)
  | fronteira (ns : List Name)
  | teoremas (ns : List Name)
  | tipos | apoio | semContrato | indice

structure Nivel where
  nome : String
  modulos : List Name := []
  itens : Array Item := #[]

def nomes (s : String) : List Name := ((s.splitOn " ").filter (!·.isEmpty)).map fun x => if x.startsWith "Tabulean" then x.toName else `Tabulean ++ x.toName

def leNivel (nome src : String) : Except String Nivel := do
  let mut n : Nivel := { nome }
  for l in src.splitOn "\n" do
    if !l.startsWith "@" then n := { n with itens := n.itens.push (.texto l) }; continue
    let (d, r) := match l.splitOn " " with | d :: r => (d, " ".intercalate r) | [] => (l, "")
    match d with
    | "@modulos" => n := { n with modulos := n.modulos ++ nomes r }
    | "@def" => n := { n with itens := n.itens.push (.defs (nomes r)) }
    | "@fronteira" => n := { n with itens := n.itens.push (.fronteira (nomes r)) }
    | "@teorema" => n := { n with itens := n.itens.push (.teoremas (nomes r)) }
    | "@contrato" => match r.splitOn " := " with
      | [a, b] => n := { n with itens := n.itens.push (.contrato (nomes a) (nomes b)) }
      | _ => throw s!"{nome}: falta `:=` em `{l}`"
    | "@tipos" => n := { n with itens := n.itens.push .tipos }
    | "@apoio" => n := { n with itens := n.itens.push .apoio }
    | "@indice" => n := { n with itens := n.itens.push .indice }
    | "@semcontrato" => n := { n with itens := n.itens.push .semContrato }
    | _ => throw s!"{nome}: não conheço `{l}`"
  return n

/-- `sem-contrato.txt`: um motivo por linha que começa com `#`, e abaixo dele as operações, uma ou mais por linha. -/
def leSemContrato (src : String) : Array (String × List Name) := Id.run do
  let mut out : Array (String × List Name) := #[]
  for l in src.splitOn "\n" do
    if l.trimAscii.isEmpty then continue
    if l.startsWith "# " then out := out.push ((l.drop 2).toString, [])
    else if out.isEmpty then continue
    else out := out.modify (out.size - 1) fun (m, ns) => (m, ns ++ nomes l)
  return out

def cercado (s : String) : String := s!"```lean\n{s}\n```\n\n"

/-- Onde dois textos começam a diferir e as linhas que só um deles tem. Se as linhas são as mesmas em outra ordem, mostra o trecho todo. -/
def diferenca (a b : String) : String := Id.run do
  let x := (a.splitOn "\n").toArray
  let y := (b.splitOn "\n").toArray
  let mut i := 0
  while i < x.size && i < y.size && x[i]! == y[i]! do i := i + 1
  let mut p := 0
  while p < x.size - i && p < y.size - i && x[x.size - 1 - p]! == y[y.size - 1 - p]! do p := p + 1
  let mx := (x.extract i (x.size - p)).toList
  let my := (y.extract i (y.size - p)).toList
  let sx := Std.HashSet.ofList mx
  let sy := Std.HashSet.ofList my
  let (dx, dy) := (mx.filter (!sy.contains ·), my.filter (!sx.contains ·))
  let (dx, dy) := if dx.isEmpty && dy.isEmpty then (mx, my) else (dx, dy)
  let corta (m : List String) (s : String) : List String :=
    (m.take 25).map (s ++ ·) ++ (if m.length > 25 then [s!"{s}… e mais {m.length - 25} linhas"] else [])
  let antes := ((x.extract (i - 3) i).toList).map ("  " ++ ·)
  return "\n".intercalate (s!"  linha {i + 1}:" :: antes ++ corta dx "- " ++ corta dy "+ ")

def ler (p : System.FilePath) : IO String := return (← IO.FS.readFile p).replace "\r\n" "\n"

def principal : MetaM (Array String) := do
  let env ← getEnv
  let mut erros : Array String := #[]
  -- modelos
  let mut niveis : Array Nivel := #[]
  for f in (← fonte.readDir).qsort (fun a b => a.fileName < b.fileName) do
    if f.path.extension == some "md" then
      match leNivel f.fileName (← ler f.path) with
      | .ok n => niveis := niveis.push n
      | .error e => throwError "contratos/fonte/{e}"
  let semC := leSemContrato (← ler (fonte / "sem-contrato.txt"))
  let mut defs : NameSet := {}
  let mut opacas : NameSet := {}
  let mut teoremas : Array Name := #[]
  let mut ruins : Array String := #[]
  for n in niveis do for i in n.itens do
    match i with
    | .defs ns => for d in ns do
        if (env.find? d).isNone || ehTeorema env d then ruins := ruins.push s!"{n.nome}: `@def {d}`: não existe, ou é um teorema"
        if defs.contains d then erros := erros.push s!"{n.nome}: {d} aparece em dois `@def`"
        defs := defs.insert d
    | .fronteira ns => for d in ns do
        if (env.find? d).isNone || ehTeorema env d then ruins := ruins.push s!"{n.nome}: `@fronteira {d}`: não existe, ou é um teorema"
        opacas := opacas.insert d
    | .contrato ops ts =>
      for o in ops do
        if (env.find? o).isNone then ruins := ruins.push s!"{n.nome}: `@contrato {o}`: não existe"
        opacas := opacas.insert o
      for t in ts do
        unless ehTeorema env t do ruins := ruins.push s!"{n.nome}: {t} não é um teorema"
      for o in ops do
        unless ts.any fun t => ((env.find? t).map (·.type.getUsedConstants.contains o)).getD true do
          erros := erros.push s!"{n.nome}: nenhum dos teoremas {ts} fala de {o}"
      teoremas := teoremas ++ ts
    | .teoremas ts =>
      for t in ts do unless ehTeorema env t do ruins := ruins.push s!"{n.nome}: {t} não é um teorema"
      teoremas := teoremas ++ ts
    | _ => pure ()
  unless ruins.isEmpty do return ruins
  for o in opacas do if defs.contains o then erros := erros.push s!"{o} aparece em `@def` e em `@contrato`"
  -- fecho
  let mut mem : Mem := {}
  let mut imp : Std.HashMap Name UInt64 := {}
  let mut pai : Std.HashMap Name Name := {}
  -- as instâncias de cada classe da biblioteca: um enunciado sobre `[NumT t]` só diz o que `+` faz em `int16` com a instância de `int16`
  let mut instancias : Std.HashMap Name (List Name) := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    unless (`Tabulean).isPrefixOf m && !(`Tabulean.Dyn).isPrefixOf m do continue
    for c in d.constNames do
      if ← isInstance c then
        if let some k := cabeca (env.find? c).get!.type then
          if daLib k then instancias := instancias.insert k (c :: instancias.getD k [])
  let mut fila := teoremas.toList ++ defs.toList ++ opacas.toList
  while !fila.isEmpty do
    let c := fila.head!
    fila := fila.tail!
    if imp.contains c || rapidas.contains c then continue
    let ((h, ds), m) ← (conteudo c (opacas.contains c || ehTeorema env c)).run mem
    mem := m
    imp := imp.insert c h
    let ds := (instancias.getD c []).foldl NameSet.insert ds
    for d in ds do unless pai.contains d || imp.contains d do pai := pai.insert d c
    fila := ds.toList ++ fila
  if let some alvo ← IO.getEnv "CONTRATOS_PORQUE" then
    for x in nomes alvo do
      let mut c := x
      let mut caminho := [curto c]
      while pai.contains c && caminho.length < 40 do c := pai[c]!; caminho := caminho ++ [curto c]
      IO.println s!"{" ← ".intercalate (caminho.map toString)}"
  -- quem mostra o quê
  let mods := env.header.moduleNames
  let mut ordem : Std.HashMap Name Nat := {}
  for h : i in [0:mods.size] do ordem := ordem.insert mods[i] i
  let mut soltas : Array (Nat × Nat × Name) := #[]
  for (c, _) in imp do
    if defs.contains c || opacas.contains c || ehTeorema env c then continue
    let some r ← findDeclarationRanges? c | continue
    soltas := soltas.push (ordem.getD (moduloDe env c) 0, r.range.pos.line, c)
  -- um comando pode criar várias constantes na mesma linha: o nome desempata, para a ordem não vir da tabela `imp`
  soltas := soltas.qsort fun (m, l, c) (m', l', c') => m < m' || (m == m' && (l < l' || (l == l' && toString c < toString c')))
  let nivelDe (c : Name) : Option String :=
    let m := moduloDe env c
    (niveis.filterMap fun n => (n.modulos.filter (·.isPrefixOf m)).foldl (fun (b : Option (Nat × String)) p =>
      if (b.map (·.1)).getD 0 < p.components.length then some (p.components.length, n.nome) else b) none).foldl
      (fun (b : Option (Nat × String)) x => if (b.map (·.1)).getD 0 < x.1 then some x else b) none |>.map (·.2)
  for (_, _, c) in soltas do
    if (nivelDe c).isNone then erros := erros.push s!"{c}, de {moduloDe env c}, é usada por um contrato e não pertence a nenhum nível (`@modulos`)"
  -- operações
  let mut semSet : NameSet := {}
  for (_, ns) in semC do for o in ns do
    if semSet.contains o then erros := erros.push s!"sem-contrato.txt: {o} aparece duas vezes"
    semSet := semSet.insert o
    if (env.find? o).isNone then erros := erros.push s!"sem-contrato.txt: {o} não existe mais: tire a linha"
    else if opacas.contains o || defs.contains o then erros := erros.push s!"sem-contrato.txt: {o} já tem contrato: tire a linha"
  let mut nOps := 0
  let mut faltam : Array Name := #[]
  for m in mods, d in env.header.moduleData do
    unless (`Tabulean).isPrefixOf m do continue
    for c in d.constNames do
      if ← ehOperacao m c then
        nOps := nOps + 1
        unless opacas.contains c || imp.contains c || semSet.contains c do faltam := faltam.push c
  unless faltam.isEmpty do
    erros := erros.push s!"{faltam.size} operações públicas sem contrato. Dê a cada uma um `@contrato` (ou `@def`, se a definição já diz tudo) no nível dela, em \
      contratos/fonte/, ou escreva-a em contratos/fonte/sem-contrato.txt com o motivo:\n  {"\n  ".intercalate (faltam.toList.map fun c => s!"{curto c}   ({moduloDe env c})")}"
  -- axiomas
  let mut axMem : Std.HashMap Name (Array Name) := {}
  let mut axs : Std.HashMap Name (List Name) := {}
  let outras := ((imp.toArray.map (·.1)).filter (!teoremas.contains ·)).qsort fun a b => toString a < toString b
  for t in teoremas ++ outras do
    let (a, m) := (axiomasDe env t).run axMem
    axMem := m
    axs := axs.insert t (permitidos.filter a.contains ++ a.toList.filter fun x => !permitidos.contains x)
    for x in a do unless permitidos.contains x do erros := erros.push s!"{t} depende do axioma {x}"
  -- textos
  let mut saida : Array (System.FilePath × String) := #[]
  let mut fontes : Fontes := {}
  for n in niveis do
    let mut s := ""
    for i in n.itens do
      match i with
      | .texto l => s := s ++ l ++ "\n"
      | .defs ns => for c in ns do
          let (t, f) ← (declaracao c).run fontes
          fontes := f
          s := s ++ (← doc c) ++ cercado t
      | .fronteira ns => for c in ns do s := s ++ (← doc c) ++ cercado s!"def {← assinatura c}\n  -- só a assinatura: o corpo não é congelado"
      | .contrato ops ts =>
        for o in ops do s := s ++ (← doc o) ++ cercado s!"def {← assinatura o}"
        for t in ts do s := s ++ (← mostraTeorema t (axs.getD t []))
      | .teoremas ts => for t in ts do s := s ++ (← mostraTeorema t (axs.getD t []))
      | .tipos => s := s ++ (← tabelaDeTipos)
      | .apoio =>
        let mut fim : Std.HashMap Name Nat := {}
        for (_, l, c) in soltas do
          if nivelDe c != some n.nome then continue
          -- dentro de uma declaração já mostrada: um `where`, uma instância de `deriving`
          let m := moduloDe env c
          let some r ← findDeclarationRanges? c | continue
          if l ≤ fim.getD m 0 then continue
          fim := fim.insert m r.range.endPos.line
          let (t, f) ← (declaracao c).run fontes
          fontes := f
          unless t.isEmpty do s := s ++ (← doc c) ++ cercado t
      | .indice => s := s ++ "@indice\n"
      | .semContrato => for (m, ns) in semC do
          s := s ++ s!"**{m}** ({ns.length})\n\n{", ".intercalate (ns.map fun c => s!"`{curto c}`")}\n\n"
    saida := saida.push (pasta / n.nome, "\n".intercalate (compacta ((s.replace "```\n\n```lean\n" "\n").splitOn "\n")))
  -- o índice conta as linhas dos outros arquivos: vem por último
  for n in niveis do
    if n.itens.any (· matches .indice) then
      let mut tab := "| Arquivo | O que cobre | Teoremas | Operações com teorema | Linhas |\n|---|---|---|---|---|\n"
      for k in niveis do
        if k.nome == n.nome then continue
        let some (_, t) := saida.find? (·.1 == pasta / k.nome) | continue
        let titulo := ((t.splitOn "\n").headD "").dropWhile (· == '#')
        let nt := k.itens.foldl (fun a i => match i with | .contrato _ ts | .teoremas ts => a + ts.length | _ => a) 0
        let no := k.itens.foldl (fun a i => match i with | .contrato os _ => a + os.length | _ => a) 0
        tab := tab ++ s!"| [{k.nome}]({k.nome}) | {titulo.trimAscii} | {nt} | {no} | {(t.splitOn "\n").length} |\n"
      saida := saida.map fun (p, t) => (p, if p == pasta / n.nome then t.replace "@indice\n" tab else t)
  let linhas := (imp.toList.map fun (c, h) => s!"{privateToUserName c} {h.toNat}").mergeSort (· ≤ ·)
  saida := saida.push (pasta / "impressoes.txt", "\n".intercalate linhas ++ "\n")
  -- comparação
  let atualiza := (← IO.getEnv "CONTRATOS_ATUALIZA").isSome
  for (p, t) in saida do
    if atualiza then IO.FS.writeFile p t
    let ref ← if ← p.pathExists then ler p else pure ""
    if ref != t then
      erros := erros.push s!"{p} mudou. Confira a diferença; se é de propósito, rode `CONTRATOS_ATUALIZA=1 lake env lean scripts/Contratos.lean`.\n{diferenca ref t}"
  for f in (← pasta.readDir).qsort (fun a b => a.fileName < b.fileName) do
    if f.path.extension == some "md" && !saida.any (·.1 == f.path) then erros := erros.push s!"{f.path} não tem modelo em contratos/fonte/"
  if erros.isEmpty then
    logInfo m!"ok: {niveis.size} arquivos, {teoremas.size} teoremas, {imp.size} constantes congeladas; {nOps} operações públicas, {semSet.size} sem contrato"
  return erros
where
  mostraTeorema (t : Name) (a : List Name) : MetaM String := do
    let ax := if a.isEmpty then "nenhum" else ", ".intercalate (a.map toString)
    return (← doc t) ++ cercado s!"theorem {← assinatura t}\n  -- axiomas: {ax}"
  /-- Sem duas linhas em branco seguidas, nem entre duas instâncias. Blocos de código vizinhos já viraram um só. -/
  compacta : List String → List String
    | a :: "" :: b :: r => if a.startsWith "instance " && b.startsWith "instance " then a :: compacta (b :: r) else a :: compacta ("" :: b :: r)
    | "" :: "" :: r => compacta ("" :: r)
    | x :: r => x :: compacta r
    | [] => []
  termination_by l => l.length

run_cmd liftTermElabM do
  let erros ← principal
  unless erros.isEmpty do logError m!"{"\n\n".intercalate erros.toList}"

end Contratos
