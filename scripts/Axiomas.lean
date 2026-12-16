import Tabulean
import Tabulean.Dyn
import Lean

/-! # Confere em que as provas se apoiam

uso, na raiz do repositório e depois de `lake build`: `lake env lean scripts/Axiomas.lean`

Falha (código de saída 1) se:
1. alguma declaração da biblioteca, pública ou privada, depender de um axioma fora de `permitidos`.
   Isto pega `sorry` (`sorryAx`), `native_decide`, `bv_decide` e qualquer `axiom` novo;
2. alguma declaração tiver `@[implemented_by]` ou `@[extern]`, ou for `unsafe`;
3. uma palavra de `proibidas` aparecer no código-fonte, fora de comentários e textos. Isto pega o
   que não vira declaração, como um `example`;
4. um arquivo de `Tabulean/` não for importado por `Tabulean.lean` nem por `Tabulean/Dyn.lean`: ele escaparia das regras 1 e 2;
5. a biblioteca importar o motor, `Tabulean.Dyn`, que deve ficar fora de `import Tabulean`.

`@[csimp]` é permitido: exige um teorema de igualdade, que passa pela regra 1. As rotinas do próprio
Lean (`ByteArray`, `Float`, `Task`, …) continuam implementadas em C e são confiadas. -/

open Lean

namespace Axiomas

def permitidos : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def proibidas : List String := ["sorry", "admit", "native_decide", "bv_decide", "bv_check", "implemented_by",
  "unsafe", "extern", "axiom", "ofReduceBool", "ofReduceNat", "trustCompiler", "sorryAx"]

def idChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '\'' || c == '!' || c == '?' || c.val > 127

/-- Depois das aspas de abertura: salta até fechar o texto. -/
def pulaTexto : List Char → Nat → List Char × Nat
  | [], l => ([], l)
  | '\\' :: c :: r, l => pulaTexto r (if c == '\n' then l + 1 else l)
  | '"' :: r, l => (r, l)
  | c :: r, l => pulaTexto r (if c == '\n' then l + 1 else l)

/-- Depois de abrir um comentário de bloco: salta até fechar, contando comentários aninhados. -/
def pulaBloco : List Char → Nat → Nat → List Char × Nat
  | [], _, l => ([], l)
  | '/' :: '-' :: r, k, l => pulaBloco r (k + 1) l
  | '-' :: '/' :: r, k, l => if k == 0 then (r, l) else pulaBloco r (k - 1) l
  | c :: r, k, l => pulaBloco r k (if c == '\n' then l + 1 else l)

/-- Texto cru `r##"…"##`: salta até as aspas seguidas de `k` cerquilhas. -/
partial def pulaCru (k : Nat) : List Char → Nat → List Char × Nat
  | [], l => ([], l)
  | '"' :: r, l => if (r.take k).length == k && (r.take k).all (· == '#') then (r.drop k, l) else pulaCru k r l
  | c :: r, l => pulaCru k r (if c == '\n' then l + 1 else l)

/-- Identificadores do código (partes separadas por `.`) com a linha, sem comentários nem textos. -/
partial def palavras (cs : List Char) (l : Nat := 1) (acc : Array (String × Nat) := #[]) : Array (String × Nat) :=
  match cs with
  | [] => acc
  | '\n' :: r => palavras r (l + 1) acc
  | '-' :: '-' :: r => palavras (r.dropWhile (· != '\n')) l acc
  | '/' :: '-' :: r => let (r, l) := pulaBloco r 0 l; palavras r l acc
  | '"' :: r => let (r, l) := pulaTexto r l; palavras r l acc
  | '\'' :: '\\' :: _ :: r => palavras ((r.dropWhile (· != '\'')).drop 1) l acc
  | '\'' :: _ :: '\'' :: r => palavras r l acc
  | 'r' :: r =>
    let k := (r.takeWhile (· == '#')).length
    match r.drop k with
    | '"' :: r' => let (r', l) := pulaCru k r' l; palavras r' l acc
    | _ => palavra cs l acc
  | '+' :: r =>
    let w := String.ofList (r.takeWhile idChar)
    -- `decide +native` é `native_decide`
    palavras (r.drop w.length) l (acc.push (if w == "native" then "native_decide" else w, l))
  | c :: r => if idChar c then palavra cs l acc else palavras r l acc
where
  palavra (cs : List Char) (l : Nat) (acc : Array (String × Nat)) :=
    let w := cs.takeWhile idChar
    palavras (cs.drop w.length) l (acc.push (String.ofList w, l))

def achadas (src : String) : Array (String × Nat) :=
  let ws := palavras src.toList
  let ruins := ws.filter fun (w, _) => proibidas.contains w
  -- `decide (config := { native := true })`
  ruins ++ ((ws.toList.zip (ws.toList.drop 1)).filter fun (a, b) => a.1 == "native" && b.1 == "true").toArray.map (·.1)

/-! O próprio leitor de código é conferido a cada execução. -/
#guard (achadas "-- sorry\n/- unsafe /- axiom -/ sorry -/ theorem sorry_free : \"sorry\" = r#\"a\" sorry\"# := rfl").isEmpty
#guard achadas "def x := 'a'\n/- -/ example : 1 = 2 := by\n  sorry -- sorry" == #[("sorry", 3)]
#guard achadas "def q := '\"'\n@[implemented_by f] unsafe def g := '\\''" == #[("implemented_by", 2), ("unsafe", 2)]
#guard (achadas "by decide +native").size == 1 && (achadas "by decide (config := { native := true })").size == 1
#guard (achadas "by native_decide").size == 1 && (achadas "by bv_decide").size == 1 && (achadas "Lean.ofReduceBool").size == 1

/-- Axiomas não permitidos de que `c` depende. A memória é partilhada entre as declarações: cada
constante é visitada uma vez (o `#[]` inicial corta o ciclo entre um tipo indutivo e seus construtores). -/
partial def ruinsDe (env : Environment) (c : Name) : StateM (Std.HashMap Name (Array Name)) (Array Name) := do
  if let some r := (← get)[c]? then return r
  modify (·.insert c #[])
  let some info := env.find? c | return #[]
  let mut deps := info.type.getUsedConstants
  if let .inductInfo i := info then deps := deps ++ i.ctors
  if let some e := info.value? (allowOpaque := true) then deps := deps ++ e.getUsedConstants
  let mut r := if (info matches .axiomInfo _) && !permitidos.contains c then #[c] else #[]
  for d in deps do
    for a in ← ruinsDe env d do
      unless r.contains a do r := r.push a
  modify (·.insert c r)
  return r

/-- O que o próprio compilador cria: `_unsafe_rec` para cada `partial def`, e `T.ctorIdx._impl` com
seu `implemented_by` para cada tipo indutivo `T`. -/
def doCompilador (env : Environment) (c : Name) : Bool :=
  if let .str _ "_unsafe_rec" := c then true
  else if let .str (.str t "ctorIdx") "_impl" := c then env.find? t matches some (.inductInfo _)
  else false

run_cmd
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut erros : Array String := #[]
  -- regras 3, 4 e 5
  let mut arquivos : Array System.FilePath := #["Tabulean.lean"]
  for f in ← System.FilePath.walkDir "Tabulean" do
    if f.extension == some "lean" then arquivos := arquivos.push f
  for f in arquivos do
    let m := (f.withExtension "").components.foldl Name.mkStr Name.anonymous
    unless mods.contains m do erros := erros.push s!"{f}: não é importado por Tabulean.lean nem por Tabulean/Dyn.lean"
    let src ← IO.FS.readFile f
    if !(`Tabulean.Dyn).isPrefixOf m && src.contains "import Tabulean.Dyn" then erros := erros.push s!"{f}: importa o motor, Tabulean.Dyn"
    for (w, l) in achadas src do
      erros := erros.push s!"{f}:{l}: `{w}` no código"
  -- regras 1 e 2
  let mut decls : Array Name := #[]
  let mut teoremas := 0
  for m in mods, d in env.header.moduleData do
    if (`Tabulean).isPrefixOf m then decls := decls ++ d.constNames
  for c in decls do
    let some info := env.find? c | continue
    if info matches .thmInfo _ then
      unless c.isInternalDetail do teoremas := teoremas + 1
    if info.isUnsafe && !doCompilador env c then erros := erros.push s!"{c}: é unsafe"
    if let some f := Compiler.getImplementedBy? env c then
      unless doCompilador env f do erros := erros.push s!"{c}: implemented_by {f}"
    if isExtern env c then erros := erros.push s!"{c}: extern"
  for c in decls, r in (decls.mapM (ruinsDe env)).run' {} |>.run do
    unless r.isEmpty do erros := erros.push s!"{c}: depende de {r.toList}"
  if teoremas == 0 then erros := erros.push "nenhum teorema encontrado: a biblioteca foi importada?"
  if erros.isEmpty then
    logInfo m!"ok: {arquivos.size} arquivos, {decls.size} declarações, {teoremas} teoremas; axiomas: {permitidos}"
  else
    logError m!"{erros.size} problemas:\n{"\n".intercalate (erros.toList.take 50)}"

end Axiomas
