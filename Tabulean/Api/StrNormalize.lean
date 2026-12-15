import Tabulean.Text.Normalize
import Tabulean.Api.StrCut

/-! # `.str.stripAccents`, `.str.collapseSpaces` e `.str.normalize`

Para comparar textos escritos de jeitos diferentes: `" São  Paulo"` e `"SAO PAULO"` viram `"sao paulo"`. O que cada função faz com
os caracteres está em `Tabulean/Text/Normalize.lean`. Nulo dá nulo. -/

namespace Tabulean
namespace StrExpr
variable {σ : Schema}

/-- Tira os acentos: `é`, num code point só ou com o acento separado, vira `e`. `ø`, `ł`, `ß` e `æ` ficam como estão. -/
def stripAccents (s : StrExpr σ) : Expr σ .utf8 :=
  .mapK (t := .utf8) (u := .utf8) "str.strip_accents" (fun (x : String) => some (String.ofList (unaccentList x.toList))) StrKern.unaccentK s.e

/-- **Especificação de `stripAccents`**. -/
theorem eval_stripAccents (s : StrExpr σ) (r : Row σ) :
    s.stripAccents.eval r = (s.e.eval r).map (fun x : String => String.ofList (unaccentList x.toList)) := by
  simp only [stripAccents, Expr.eval]; cases s.e.eval r <;> rfl

/-- Tira os espaços das pontas e troca cada sequência de espaços (tabulação e quebra de linha incluídas) por um só. -/
def collapseSpaces (s : StrExpr σ) : Expr σ .utf8 :=
  .mapK (t := .utf8) (u := .utf8) "str.collapse_spaces" (fun (x : String) => some (String.ofList (collapseList x.toList))) StrKern.collapseK s.e

/-- **Especificação de `collapseSpaces`**. -/
theorem eval_collapseSpaces (s : StrExpr σ) (r : Row σ) :
    s.collapseSpaces.eval r = (s.e.eval r).map (fun x : String => String.ofList (collapseList x.toList)) := by
  simp only [collapseSpaces, Expr.eval]; cases s.e.eval r <;> rfl

/-- Tira os acentos, passa para minúsculas e deixa os espaços simples, numa passada só. -/
def normalize (s : StrExpr σ) : Expr σ .utf8 :=
  .mapK (t := .utf8) (u := .utf8) "str.normalize" (fun (x : String) => some (String.ofList (normalizeList x.toList))) StrKern.normalizeK s.e

/-- **Especificação de `normalize`**: `stripAccents`, depois minúsculas (`lowerSpec`, como em `toLowercase`), depois `collapseSpaces`. -/
theorem eval_normalize (s : StrExpr σ) (r : Row σ) :
    s.normalize.eval r = (s.e.eval r).map (fun x : String => String.ofList (collapseList ((unaccentList x.toList).map lowerSpec))) := by
  simp only [normalize, Expr.eval, normalizeList_eq]; cases s.e.eval r <;> rfl

end StrExpr
end Tabulean
