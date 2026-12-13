import Tabulean.Compute.Agg

/-! Top-k (ideia do duckdb): os `k` maiores valores sem ordenar a coluna inteira.

Cada tarefa percorre uma faixa contínua de linhas e guarda candidatos num buffer. Quando o buffer chega a `2k`,
ele é ordenado e cortado em `k`, e o `k`-ésimo valor vira o limiar: valores que não passam
do limiar são descartados sem tocar no buffer. Os blocos rodam em `T` tarefas e os
resultados são fundidos em ordem. As faixas são longas (uma por tarefa), para o limiar só
subir: com blocos curtos o limiar recomeçava do zero a cada bloco e o Q5 levava 128 ms em
vez de ~10 ms. O resultado não depende de `T` (top-k de um multiconjunto).

Semântica (testada contra `argsortFast` em `mem-check`, ainda sem prova): `topKF64 c k` são
os `k` maiores valores não nulos em ordem decrescente, como em `sort(desc, nulls_last).head(k)`
restrito aos não nulos. Diferença conhecida: NaN é descartado (no polars, NaN é o maior valor). -/

set_option linter.deprecated false

namespace Tabulean
namespace TopK

/-- Ordena em ordem decrescente e corta em `k`. -/
@[inline] def prune (k : Nat) (buf : Array Float) : Array Float :=
  (buf.qsort (fun a b => a > b)).extract 0 k

/-- Estado do bloco: candidatos, limiar e se o limiar já vale. -/
structure St where
  buf : Array Float
  thr : Float
  act : Bool

@[inline] def push (k : Nat) (s : St) (x : Float) : St :=
  if s.act && !(x > s.thr) then s
  else
    let buf := s.buf.push x
    if buf.size ≥ 2 * k then
      let b := prune k buf
      { buf := b, thr := b[k - 1]!, act := true }
    else { s with buf }

end TopK

namespace Column
variable {n : Nat}

/-- Os `k` maiores valores não nulos, em ordem decrescente (`T` tarefas). -/
def topKF64 (c : Column .float64 n) (k : Nat) (T : Nat := 1) : Array Float :=
  if k == 0 then #[] else
  let init : TopK.St := { buf := Array.emptyWithCapacity (2 * k), thr := 0, act := false }
  let nb := max T 1
  let blk : Fin nb → Array Float := fun b =>
    let lo := b.val * n / nb
    let hi := (b.val + 1) * n / nb
    let s := match c.valid with
      | none => foldR (fun s i => TopK.push k s (DType.load .float64 c.data i)) lo hi init
      | some v => foldR (fun s i => if v.get i then TopK.push k s (DType.load .float64 c.data i) else s) lo hi init
    TopK.prune k s.buf
  parCombine nb blk (fun acc b => TopK.prune k (acc ++ b)) #[] T

end Column
end Tabulean
