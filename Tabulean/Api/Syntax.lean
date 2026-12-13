import Lean
import Tabulean.Api.Expr

/-! # Notação no estilo polars

* `col "x"` — o schema vem do tipo esperado. Quando ele ainda não é conhecido (folhas de
  `+`/`*`, que o Lean elabora sem tipo esperado), a elaboração é adiada; isso faz
  `col "fare" * 2.0 + 1` funcionar sem anotações. Nome inexistente gera erro com a lista de
  colunas e a mais parecida.
* `inSchema% e` — elabora `e` reescrevendo cada `col "x"` para o schema do tipo esperado.
  É usado pelas comparações (`>.` etc.), por `when … then … otherwise …` e pelos itens de
  `sel![…]`/`aggs![…]`, onde o tipo de saída ainda é desconhecido.
* Comparações `==. !=. <. <=. >. >=.` (prec. 62: abaixo de `+`/`*`, acima de `&&&`/`|||`,
  então `col "a" + 1 >. 2 &&& col "b" <. 3` dispensa parênteses).
* Lógica: `&&&`, `|||`, `~~~` (os `&`, `|`, `~` do polars).
-/

namespace Tabulean
open Lean Elab Term Meta

/-- Nome de coluna: literal, ou com sufixo do `join` (`RightName`: `String.ofList ['v', '_', …]`). -/
def columnName? (e : Lean.Expr) : MetaM (Option String) := do
  let e ← instantiateMVars e
  if e.isAppOfArity ``String.ofList 1 then
    let some (_, cs) := e.appArg!.listLit? | return none
    return (cs.mapM fun (c : Lean.Expr) => (c.appArg!.rawNatLit?).map Char.ofNat).map String.ofList
  match ← whnfD e with
  | .lit (.strVal s) => return some s
  | _ => return none

/-- Nomes e tipos de um schema literal (para mensagens de erro). -/
partial def schemaNames (σ : Lean.Expr) : MetaM (List String) := do
  let σ ← whnfD (← instantiateMVars σ)
  if σ.isAppOfArity ``List.cons 3 then
    let p ← whnfD (σ.getArg! 1)
    let rest ← schemaNames (σ.getArg! 2)
    if p.isAppOfArity ``Prod.mk 4 then
      return (← columnName? (p.getArg! 2)).getD "?" :: rest
    else return "?" :: rest
  else return []

/-- Distância de edição (para sugerir o nome mais parecido). -/
def editDist (a b : String) : Nat := Id.run do
  let a := a.toList.toArray; let b := b.toList.toArray
  let mut prev : Array Nat := Array.range (b.size + 1)
  for i in [0:a.size] do
    let mut cur : Array Nat := #[i + 1]
    for j in [0:b.size] do
      let c := if a[i]! == b[j]! then prev[j]! else prev[j]! + 1
      cur := cur.push (min c (min (prev[j+1]! + 1) (cur[j]! + 1)))
    prev := cur
  return prev[b.size]!

/-- Elabora `col nm` no schema `σ`, com erro amigável se a coluna não existir. -/
def elabColIn (σ : Lean.Expr) (nmStx : TSyntax `str) (expectedType? : Option Lean.Expr) : TermElabM Lean.Expr := do
  let nm := nmStx.getString
  let t ← mkFreshExprMVar (mkConst ``DType)
  let cls := mkApp3 (mkConst ``HasIdx) σ (mkStrLit nm) t
  match ← trySynthInstance cls with
  | .some inst =>
    let e := mkApp4 (mkConst ``Tabulean.col) σ (mkStrLit nm) (← instantiateMVars t) inst
    ensureHasType expectedType? e
  | _ =>
    let names ← schemaNames σ
    if names.isEmpty then
      -- schema não literal (variável): deixa a resolução de instâncias decidir depois
      elabTerm (← `(Tabulean.col (σ := $(← exprToSyntax σ)) $nmStx)) expectedType?
    else
      let best := names.foldl (fun (acc : Option (String × Nat)) n =>
        let d := editDist nm n
        match acc with
        | some (_, d') => if d < d' then some (n, d) else acc
        | none => some (n, d)) none
      let hint := match best with
        | some (n, d) => if d ≤ max 2 (nm.length / 3) then s!"\nVocê quis dizer \"{n}\"?" else ""
        | none => ""
      throwErrorAt nmStx m!"coluna \"{nm}\" não existe no schema.\nColunas disponíveis: {names}{hint}"

/-- Schema do tipo esperado `Expr σ t` / `AggExpr σ t` / `Exprs σ τ`, se já conhecido. -/
def schemaOfExpected? (expectedType? : Option Lean.Expr) : TermElabM (Option Lean.Expr) := do
  let some et := expectedType? | return none
  let et ← whnfR (← instantiateMVars et)
  let args := et.getAppArgs
  if et.getAppFn.isConst && args.size ≥ 1 then
    let σ ← instantiateMVars args[0]!
    if σ.getAppFn.isMVar then return none
    -- só aceitamos tipos com um `Schema` como 1º argumento
    if (← isDefEq (← inferType σ) (mkConst ``Schema)) then return some σ
  return none

/-- `col "x"` como aplicação: intercepta só esse formato; o resto segue para o elaborador padrão. -/
@[term_elab app] def elabColApp : TermElab := fun stx expectedType? => do
  match stx with
  | `($f:ident $s:str) =>
    unless f.getId.eraseMacroScopes == `col do throwUnsupportedSyntax
    match ← schemaOfExpected? expectedType? with
    | some σ => elabColIn σ s expectedType?
    | none =>
      tryPostpone
      throwUnsupportedSyntax
  | _ => throwUnsupportedSyntax

/-- Elabora `col` num schema dado: `colIn% σ "x"`. -/
syntax (name := colInStx) "colIn% " term:max str : term

@[term_elab colInStx] def elabColInStx : TermElab := fun stx expectedType? => do
  let σ ← elabTerm stx[1] (mkConst ``Schema)
  elabColIn σ ⟨stx[2]⟩ expectedType?

/-- Reescreve `col "x"` ↦ `colIn% σ "x"` em toda a sintaxe. -/
partial def rewriteCols (σ : Term) (stx : Syntax) : MacroM Syntax := do
  if let `($f:ident $s:str) := stx then
    if f.getId.eraseMacroScopes == `col then return ← `(colIn% $σ $s)
  match stx with
  | .node info k args => return .node info k (← args.mapM (rewriteCols σ))
  | _ => pure stx

/-- Há algum `col "…"` na sintaxe? -/
partial def hasCol (stx : Syntax) : Bool :=
  match stx with
  | .node _ k args =>
    k == ``colInStx || (args.size ≥ 2 && args[0]!.isIdent && args[0]!.getId.eraseMacroScopes == `col
      && (args[1]!.getArgs.toList.head?.bind (·.isStrLit?)).isSome) || args.any hasCol
  | _ => false

/-- Elabora `e` no schema do tipo esperado (veja o cabeçalho do arquivo). -/
syntax (name := inSchemaStx) "inSchema% " term:max : term

@[term_elab inSchemaStx] def elabInSchema : TermElab := fun stx expectedType? => do
  let e := stx[1]
  let some σ ← schemaOfExpected? expectedType? | do
    tryPostpone
    elabTerm e expectedType?
  let some et := expectedType? | elabTerm e none
  let et ← instantiateMVars et
  if !et.hasExprMVar then
    -- tipo totalmente conhecido: elaboração normal (literais pegam o tipo certo)
    return ← elabTermEnsuringType e et
  if !hasCol e then
    tryPostpone
    return ← elabTermEnsuringType e et
  let σs ← exprToSyntax σ
  let e' ← liftMacroM (rewriteCols σs e)
  let r ← elabTerm e' none
  ensureHasType et r

/-- `binSchema% f a b`: elabora `f a b` com `a`, `b : Expr σ t`, elaborando primeiro o lado que
cita colunas (fixa `t`) e depois o outro com o tipo já conhecido (literais acertam o tipo). -/
syntax (name := binSchemaStx) "binSchema% " term:max term:max term:max : term

@[term_elab binSchemaStx] def elabBinSchema : TermElab := fun stx expectedType? => do
  let f : Term := ⟨stx[1]⟩; let a : Term := ⟨stx[2]⟩; let b : Term := ⟨stx[3]⟩
  match ← schemaOfExpected? expectedType? with
  | none =>
    tryPostpone
    elabTerm (← `($f (inSchema% $a) (inSchema% $b))) expectedType?
  | some σ =>
    let σs ← exprToSyntax σ
    let a' : Term := ⟨← liftMacroM (rewriteCols σs a)⟩
    let b' : Term := ⟨← liftMacroM (rewriteCols σs b)⟩
    if hasCol a' then
      let ea ← elabTerm a' none
      let ty ← exprToSyntax (← instantiateMVars (← inferType ea))
      elabTerm (← `($f $(← exprToSyntax ea) ($b' : $ty))) expectedType?
    else if hasCol b' then
      let eb ← elabTerm b' none
      let ty ← exprToSyntax (← instantiateMVars (← inferType eb))
      elabTerm (← `($f ($a' : $ty) $(← exprToSyntax eb))) expectedType?
    else
      elabTerm (← `($f $a' $b')) expectedType?

/-! ## Operadores de comparação e `when` -/

syntax:62 term:63 " ==. " term:63 : term
syntax:62 term:63 " !=. " term:63 : term
syntax:62 term:63 " <. " term:63 : term
syntax:62 term:63 " <=. " term:63 : term
syntax:62 term:63 " >. " term:63 : term
syntax:62 term:63 " >=. " term:63 : term
macro_rules
  | `($a ==. $b) => `(binSchema% Expr.eq $a $b)
  | `($a !=. $b) => `(binSchema% Expr.ne $a $b)
  | `($a <. $b) => `(binSchema% Expr.lt $a $b)
  | `($a <=. $b) => `(binSchema% Expr.le $a $b)
  | `($a >. $b) => `(binSchema% Expr.gt $a $b)
  | `($a >=. $b) => `(binSchema% Expr.ge $a $b)

/-- `when c then a [when c' then a']* otherwise b` (como `pl.when(c).then(a).otherwise(b)`). -/
syntax "when " term " then " term (" when " term " then " term)* " otherwise " term : term
macro_rules
  | `(when $c then $a otherwise $b) => `(binSchema% (Expr.cond (inSchema% $c)) $a $b)
  | `(when $c then $a when $c' then $a' $[when $cs then $as]* otherwise $b) =>
      `(binSchema% (Expr.cond (inSchema% $c)) $a (when $c' then $a' $[when $cs then $as]* otherwise $b))

/-! ## `sel![…]`: listas de saídas nomeadas

Itens: `nome := expr`, `"nome com espaço" := expr`, ou só `expr` — neste caso o nome é o da
primeira coluna citada (`col "x" * 2` ↦ `"x"`), como no polars. Serve para `Exprs` e `Aggs`
(o construtor `.cons` é resolvido pelo tipo esperado). -/

declare_syntax_cat selItem
syntax ident " := " term : selItem
syntax str " := " term : selItem
syntax term : selItem

/-- Lista de expressões nomeadas: `sel![col "a", total := col "p" * col "q"]`. -/
syntax "sel![" withoutPosition(selItem,*,?) "]" : term
/-- Sinônimo de `sel!` para agregações: `aggs![(col "x").sum, n := len]`. -/
syntax "aggs![" withoutPosition(selItem,*,?) "]" : term

/-- Primeiro `col "nome"` dentro de um termo (busca em profundidade, da esquerda). -/
partial def firstColName? (stx : Syntax) : Option String :=
  match stx with
  | .node _ _ args =>
    if args.size ≥ 2 && args[0]!.isIdent && args[0]!.getId.eraseMacroScopes == `col then
      match args[1]!.getArgs.toList.head?.bind (·.isStrLit?) with
      | some s => some s
      | none => args.findSome? firstColName?
    else args.findSome? firstColName?
  | _ => none

def expandSelItems (items : Array (TSyntax `selItem)) : MacroM Term := do
  let mut acc ← `(.nil)
  for it in items.reverse do
    match it with
    | `(selItem| $x:ident := $e) =>
      let nm := Syntax.mkStrLit x.getId.toString
      acc ← `(.cons $nm (inSchema% $e) $acc)
    | `(selItem| $s:str := $e) => acc ← `(.cons $s (inSchema% $e) $acc)
    | `(selItem| $e:term) =>
      match firstColName? e with
      | some n => acc ← `(.cons $(Syntax.mkStrLit n) (inSchema% $e) $acc)
      | none => Macro.throwErrorAt e "não há `col \"…\"` nesta expressão para dar nome à saída; use `nome := expr`"
    | _ => Macro.throwUnsupported
  return acc

macro_rules
  | `(sel![ $items,* ]) => expandSelItems items.getElems
macro_rules
  | `(aggs![ $items,* ]) => expandSelItems items.getElems

end Tabulean
