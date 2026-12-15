import Tabulean.Api.Str
import Tabulean.Text.Pair

/-! # Distância entre textos: `.str.levenshtein`

`(col "name").str.levenshtein (col "other")` compara duas colunas, e `(col "name").str.levenshtein (lit "ana")` uma coluna com um
texto. Nulo em um dos lados dá nulo. Os caracteres são os code points do Unicode: `é` em um só code point está a 1 de `e`, e na
forma com acento separado também. -/

namespace Tabulean
namespace StrExpr
variable {σ : Schema}

/-- Distância de Levenshtein: o menor número de caracteres a inserir, tirar ou trocar para um texto virar o outro. -/
def levenshtein (s : StrExpr σ) (other : Expr σ .utf8) : Expr σ .int64 :=
  .zipK (t := .utf8) (u := .utf8) (v := .int64) "str.levenshtein" (fun (x y : String) => some (Int64.ofNat (Text.levenshtein x y))) Text.levenshteinK s.e other

/-- **Especificação de `levenshtein`**: é a definição recursiva `Text.lev`, sobre os caracteres. -/
theorem eval_levenshtein (s : StrExpr σ) (other : Expr σ .utf8) (r : Row σ) :
    (s.levenshtein other).eval r = Expr.lift2 (fun x y : String => some (Int64.ofNat (Text.lev x.toList y.toList))) (s.e.eval r) (other.eval r) := by
  simp only [levenshtein, Expr.eval, Text.levenshtein_spec]

/-- `levenshtein ≤ k`, mais rápido do que calcular a distância e comparar: para assim que o limite passa. -/
def levenshteinAtMost (s : StrExpr σ) (other : Expr σ .utf8) (k : Nat) : Expr σ .bool :=
  .zipK (t := .utf8) (u := .utf8) (v := .bool) s!"str.levenshtein_at_most[{k}]" (fun (x y : String) => some (Text.levenshteinAtMost k x y)) (Text.levenshteinAtMostK k) s.e other

/-- **Especificação de `levenshteinAtMost`**: a distância é no máximo `k`. -/
theorem eval_levenshteinAtMost (s : StrExpr σ) (other : Expr σ .utf8) (k : Nat) (r : Row σ) :
    (s.levenshteinAtMost other k).eval r =
      Expr.lift2 (fun x y : String => some (decide (Text.lev x.toList y.toList ≤ k))) (s.e.eval r) (other.eval r) := by
  simp only [levenshteinAtMost, Expr.eval, Text.levenshteinAtMost_spec]

end StrExpr
end Tabulean
