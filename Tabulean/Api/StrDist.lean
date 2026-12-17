import Tabulean.Api.Str
import Tabulean.Text.Pair
import Tabulean.Text.Cosine
import Tabulean.Text.PairMore
import Tabulean.Text.Once

/-! # Distância entre textos: `.str.levenshtein`

`(col "name").str.levenshtein (col "other")` compara duas colunas, e `(col "name").str.levenshtein (lit "ana")` uma coluna com um
texto. Nulo em um dos lados dá nulo. Os caracteres são os code points do Unicode: `é` em um só code point está a 1 de `e`, e na
forma com acento separado também. -/

namespace Tabulean
namespace StrExpr
variable {σ : Schema}

/-- Distância de Levenshtein: o menor número de caracteres a inserir, tirar ou trocar para um texto virar o outro. -/
def levenshtein (s : StrExpr σ) (other : Expr σ .utf8) : Expr σ .int64 :=
  .zipK (t := .utf8) (u := .utf8) (v := .int64) "str.levenshtein" (fun (x y : String) => some (Int64.ofNat (Text.levenshtein x y))) Text.levenshteinK.once s.e other

/-- **Especificação de `levenshtein`**: é a definição recursiva `Text.lev`, sobre os caracteres. -/
theorem eval_levenshtein (s : StrExpr σ) (other : Expr σ .utf8) (r : Row σ) :
    (s.levenshtein other).eval r = Expr.lift2 (fun x y : String => some (Int64.ofNat (Text.lev x.toList y.toList))) (s.e.eval r) (other.eval r) := by
  simp only [levenshtein, Expr.eval, Text.levenshtein_spec]

/-- `levenshtein ≤ k`, mais rápido do que calcular a distância e comparar: para assim que o limite passa. -/
def levenshteinAtMost (s : StrExpr σ) (other : Expr σ .utf8) (k : Nat) : Expr σ .bool :=
  .zipK (t := .utf8) (u := .utf8) (v := .bool) s!"str.levenshtein_at_most[{k}]" (fun (x y : String) => some (Text.levenshteinAtMost k x y)) (if k ≤ 3 then Text.levenshteinAtMostK k else (Text.levenshteinAtMostK k).once (long := 0)) s.e other

/-- **Especificação de `levenshteinAtMost`**: a distância é no máximo `k`. -/
theorem eval_levenshteinAtMost (s : StrExpr σ) (other : Expr σ .utf8) (k : Nat) (r : Row σ) :
    (s.levenshteinAtMost other k).eval r =
      Expr.lift2 (fun x y : String => some (decide (Text.lev x.toList y.toList ≤ k))) (s.e.eval r) (other.eval r) := by
  simp only [levenshteinAtMost, Expr.eval, Text.levenshteinAtMost_spec]

/-! ## Trigramas

Os trigramas são os trechos de três caracteres seguidos. Com menos de 3 caracteres em um dos textos, o resultado é nulo. -/

/-- Cosseno entre as contagens de trigramas, de 0 a 1. Para comparar com um limite, use `cosineAtLeast`. -/
def cosine (s : StrExpr σ) (other : Expr σ .utf8) : Expr σ .float64 :=
  .zipK (t := .utf8) (u := .utf8) (v := .float64) "str.cosine" Text.cosine Text.cosineK.once s.e other

/-- **Especificação de `cosine`**: `dot a b / √(dot a a · dot b b)`, em `Float`. -/
theorem eval_cosine (s : StrExpr σ) (other : Expr σ .utf8) (r : Row σ) :
    (s.cosine other).eval r = Expr.lift2 (fun x y : String => Text.cosValue x.toList y.toList) (s.e.eval r) (other.eval r) := by
  simp only [cosine, Expr.eval, ← Text.cosine_spec]

/-- `cosine ≥ p / q`, sem arredondamento: a conta é toda em inteiros. -/
def cosineAtLeast (s : StrExpr σ) (other : Expr σ .utf8) (p q : Nat) : Expr σ .bool :=
  .zipK (t := .utf8) (u := .utf8) (v := .bool) s!"str.cosine_at_least[{p}/{q}]" (Text.cosineAtLeast p q) (Text.cosineAtLeastK p q).once s.e other

/-- **Especificação de `cosineAtLeast`**. -/
theorem eval_cosineAtLeast (s : StrExpr σ) (other : Expr σ .utf8) (p q : Nat) (r : Row σ) :
    (s.cosineAtLeast other p q).eval r = Expr.lift2 (fun x y : String => Text.cosGe p q x.toList y.toList) (s.e.eval r) (other.eval r) := by
  simp only [cosineAtLeast, Expr.eval, ← Text.cosineAtLeast_spec]

/-- Jaccard dos trigramas distintos, de 0 a 1: os que estão nos dois textos, divididos pelos que estão em algum. -/
def jaccard (s : StrExpr σ) (other : Expr σ .utf8) : Expr σ .float64 :=
  .zipK (t := .utf8) (u := .utf8) (v := .float64) "str.jaccard" Text.jaccard Text.jaccardK.once s.e other

/-- **Especificação de `jaccard`**. -/
theorem eval_jaccard (s : StrExpr σ) (other : Expr σ .utf8) (r : Row σ) :
    (s.jaccard other).eval r = Expr.lift2 (fun x y : String => Text.jaccValue x.toList y.toList) (s.e.eval r) (other.eval r) := by
  simp only [jaccard, Expr.eval, ← Text.jaccard_spec]

/-- `jaccard ≥ p / q`, sem arredondamento. -/
def jaccardAtLeast (s : StrExpr σ) (other : Expr σ .utf8) (p q : Nat) : Expr σ .bool :=
  .zipK (t := .utf8) (u := .utf8) (v := .bool) s!"str.jaccard_at_least[{p}/{q}]" (Text.jaccardAtLeast p q) (Text.jaccardAtLeastK p q).once s.e other

/-- **Especificação de `jaccardAtLeast`**. -/
theorem eval_jaccardAtLeast (s : StrExpr σ) (other : Expr σ .utf8) (p q : Nat) (r : Row σ) :
    (s.jaccardAtLeast other p q).eval r = Expr.lift2 (fun x y : String => Text.jaccGe p q x.toList y.toList) (s.e.eval r) (other.eval r) := by
  simp only [jaccardAtLeast, Expr.eval, ← Text.jaccardAtLeast_spec]

/-! ## Outras comparações -/

/-- Similaridade de Jaro-Winkler, de 0 a 1: caracteres em comum em posições próximas, com um bônus para o mesmo começo.
Boa para nomes de pessoas. -/
def jaroWinkler (s : StrExpr σ) (other : Expr σ .utf8) : Expr σ .float64 :=
  .zipK (t := .utf8) (u := .utf8) (v := .float64) "str.jaro_winkler" (fun x y => some (Text.jaroWinkler x y)) (Text.jaroWinklerK.once (long := 2)) s.e other

/-- **Especificação de `jaroWinkler`**: a definição sobre listas, com os códigos dos caracteres. -/
theorem eval_jaroWinkler (s : StrExpr σ) (other : Expr σ .utf8) (r : Row σ) :
    (s.jaroWinkler other).eval r =
      Expr.lift2 (fun x y : String => some (Text.jaroWinklerList (x.toList.map Char.toNat) (y.toList.map Char.toNat))) (s.e.eval r) (other.eval r) := by
  simp only [jaroWinkler, Expr.eval, ← Text.jaroWinkler_spec]

/-- Distância de Hamming: em quantas posições os caracteres são diferentes. Nulo se os comprimentos diferem. -/
def hamming (s : StrExpr σ) (other : Expr σ .utf8) : Expr σ .int64 :=
  .zipK (t := .utf8) (u := .utf8) (v := .int64) "str.hamming" (fun x y => (Text.hamming x y).map Int64.ofNat) Text.hammingK s.e other

/-- **Especificação de `hamming`**. -/
theorem eval_hamming (s : StrExpr σ) (other : Expr σ .utf8) (r : Row σ) :
    (s.hamming other).eval r = Expr.lift2 (fun x y : String => (Text.hammingList x.toList y.toList).map Int64.ofNat) (s.e.eval r) (other.eval r) := by
  simp only [hamming, Expr.eval, Text.hamming]

/-- Quantos caracteres do começo os dois textos têm em comum. -/
def commonPrefixLen (s : StrExpr σ) (other : Expr σ .utf8) : Expr σ .int64 :=
  .zipK (t := .utf8) (u := .utf8) (v := .int64) "str.common_prefix_len" (fun x y => some (Int64.ofNat (Text.commonPrefixLen x y))) Text.commonPrefixLenK s.e other

/-- **Especificação de `commonPrefixLen`**. -/
theorem eval_commonPrefixLen (s : StrExpr σ) (other : Expr σ .utf8) (r : Row σ) :
    (s.commonPrefixLen other).eval r = Expr.lift2 (fun x y : String => some (Int64.ofNat (Text.prefixLen x.toList y.toList))) (s.e.eval r) (other.eval r) := by
  simp only [commonPrefixLen, Expr.eval, Text.commonPrefixLen]

/-- O comprimento da maior subsequência comum: caracteres que estão nos dois textos na mesma ordem, seguidos ou não. -/
def lcsLen (s : StrExpr σ) (other : Expr σ .utf8) : Expr σ .int64 :=
  .zipK (t := .utf8) (u := .utf8) (v := .int64) "str.lcs_len" (fun x y => some (Int64.ofNat (Text.lcsLen x y))) Text.lcsLenK.once s.e other

/-- **Especificação de `lcsLen`**: é a definição recursiva `Text.lcs`. -/
theorem eval_lcsLen (s : StrExpr σ) (other : Expr σ .utf8) (r : Row σ) :
    (s.lcsLen other).eval r = Expr.lift2 (fun x y : String => some (Int64.ofNat (Text.lcs x.toList y.toList))) (s.e.eval r) (other.eval r) := by
  simp only [lcsLen, Expr.eval, Text.lcsLen_spec]

end StrExpr
end Tabulean
