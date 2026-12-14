import Tabulean.Api.Syntax
import Tabulean.Api.Lower

/-! # Texto: `e.str.…` (o `.str` do polars)

`(col "nome").str.contains "ana"`. Todas as operações são elemento a elemento e propagam nulo.

**Padrão para acrescentar uma operação** (veja `docs/interfaces.md`):
1. a função, com `Expr.map` e o nome que o polars usa (aparece no `explain`);
2. o teorema `eval_…`, que diz o resultado em termos de `String.toList` (a lista de caracteres),
   e não da função que a implementa;
3. os testes em `Tests/Interfaces.lean`, com valores do polars (acentos, vazio e nulo incluídos).

Como `Expr.map` já tem denotação, execução vetorizada (`evalCol`) e transporte no otimizador
(`lower`) provados, não há mais nada a provar. -/

namespace Tabulean

/-- O espaço de nomes `.str` de uma expressão de texto. -/
structure StrExpr (σ : Schema) where
  e : Expr σ .utf8

/-- `pl.col(x).str`. -/
def Expr.str {σ : Schema} (e : Expr σ .utf8) : StrExpr σ := ⟨e⟩

namespace StrExpr
variable {σ : Schema}

/-- `.str.len_chars()`: número de caracteres (code points), não de bytes. -/
def lenChars (s : StrExpr σ) : Expr σ .int64 :=
  .map "str.len_chars" (fun (x : String) => some (Int64.ofNat x.length)) s.e

/-- **Especificação de `lenChars`**. -/
theorem eval_lenChars (s : StrExpr σ) (r : Row σ) :
    s.lenChars.eval r = (s.e.eval r).map (fun x : String => Int64.ofNat x.toList.length) := by
  simp only [lenChars, Expr.eval, String.length_toList]
  cases s.e.eval r <;> rfl

/-- `.str.contains(pat, literal=True)`: `pat` aparece no texto. É sempre literal: não há
expressões regulares. -/
def contains (s : StrExpr σ) (pat : String) : Expr σ .bool :=
  .map s!"str.contains[{pat.quote}]" (fun (x : String) => some (x.contains pat)) s.e

/-- **Especificação de `contains`**: os caracteres de `pat` são um trecho contíguo do texto. -/
theorem eval_contains (s : StrExpr σ) (pat : String) (r : Row σ) :
    (s.contains pat).eval r = (s.e.eval r).map (fun x : String => decide (pat.toList <:+: x.toList)) := by
  have h : ∀ x : String, x.contains pat = decide (pat.toList <:+: x.toList) := fun x => by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact String.contains_string_iff
  simp only [contains, Expr.eval, h]
  cases s.e.eval r <;> rfl

/-- `.str.to_lowercase()`: minúsculas do Unicode, caractere a caractere (`lowerChar`). O número de
caracteres não muda. Difere do polars em dois casos: `Σ` no fim da palavra vira `σ` (lá, `ς`) e
`İ` vira `i` (lá, `i` e um ponto combinante). -/
def toLowercase (s : StrExpr σ) : Expr σ .utf8 :=
  .map "str.to_lowercase" (fun (x : String) => some (x.map lowerChar)) s.e

/-- **Especificação de `toLowercase`**: cada caractere vira a sua minúscula simples. -/
theorem eval_toLowercase (s : StrExpr σ) (r : Row σ) :
    s.toLowercase.eval r = (s.e.eval r).map (fun x : String => String.ofList (x.toList.map lowerSpec)) := by
  have h : ∀ x : String, x.map lowerChar = String.ofList (x.toList.map lowerSpec) := fun x => by
    rw [← String.toList_inj, String.toList_map, String.toList_ofList, funext lowerChar_eq]
  simp only [toLowercase, Expr.eval, h]
  cases s.e.eval r <;> rfl

end StrExpr
end Tabulean
