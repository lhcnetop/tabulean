/-! # Modelo de custo: quando uma GPU compensa

Tempos em picossegundos, como `Nat`; taxas em picossegundos por linha (o inverso da vazão). Uma operação
com GPU custa

    lançamento + n · (cópia + kernel + conferência)

e a versão de CPU, pelo menos `w` por linha. **As taxas são hipóteses**, medidas em `docs/gpu.md`: nada
aqui diz que elas valem na máquina. O que está provado é o que se segue delas: a partir de quantas linhas
a GPU ganha (`ganha_iff`, `ganha_de_cotas`), quanto ela economiza (`economia`), quando nenhuma GPU ganha
(`nenhuma_gpu_ganha`) e o teto do ganho quando só uma parte da operação vai para a GPU (`teto`).

A conferência entra no custo porque a biblioteca não confia na GPU. Se a versão de CPU já confere o
próprio resultado, como no `sort`, a conferência está dos dois lados e se cancela (`conferencia_cancela`).

Este arquivo acompanha o estudo e não faz parte da biblioteca. `scripts/check.sh` o compila (`lake build gpu-custo`),
e a compilação falha se uma prova usar um axioma além dos listados no fim. -/

namespace GpuCusto

/-- Custos de uma operação na GPU: o lançamento uma vez, o resto por linha. -/
structure Gpu where
  lancamento : Nat
  copia : Nat
  kernel : Nat
  confere : Nat

/-- Tempo com `n` linhas. -/
def Gpu.tempo (g : Gpu) (n : Nat) : Nat := g.lancamento + n * (g.copia + g.kernel + g.confere)

/-- **Ponto de virada.** Contra uma CPU que gasta `w` por linha, a GPU ganha exatamente a partir de
`lançamento / (w - custo por linha)` linhas. -/
theorem ganha_iff (g : Gpu) (w n : Nat) (h : g.copia + g.kernel + g.confere < w) :
    g.tempo n < n * w ↔ g.lancamento / (w - (g.copia + g.kernel + g.confere)) < n := by
  rw [Nat.div_lt_iff_lt_mul (by omega), Gpu.tempo, Nat.mul_sub]
  have := Nat.mul_le_mul_left n (Nat.le_of_lt h)
  omega

/-- **Com cotas em vez de igualdades.** Os tempos reais não são retas. Basta que, a partir de `n₀` linhas,
a CPU gaste no mínimo `w` por linha e a GPU no máximo o que diz o modelo. -/
theorem ganha_de_cotas (cpu gpu : Nat → Nat) (g : Gpu) (w n₀ : Nat)
    (hc : ∀ n, n₀ ≤ n → n * w ≤ cpu n) (hg : ∀ n, n₀ ≤ n → gpu n ≤ g.tempo n)
    (h : g.copia + g.kernel + g.confere < w) (n : Nat) (h0 : n₀ ≤ n)
    (hn : g.lancamento / (w - (g.copia + g.kernel + g.confere)) < n) : gpu n < cpu n :=
  Nat.lt_of_le_of_lt (hg n h0) (Nat.lt_of_lt_of_le ((ganha_iff g w n h).mpr hn) (hc n h0))

/-- **Economia mínima**: a diferença por linha vezes `n`, menos o lançamento. -/
theorem economia (cpu gpu : Nat → Nat) (g : Gpu) (w n : Nat) (hc : n * w ≤ cpu n) (hg : gpu n ≤ g.tempo n) :
    gpu n + n * w ≤ cpu n + g.lancamento + n * (g.copia + g.kernel + g.confere) := by
  unfold Gpu.tempo at hg; omega

/-- **Limite.** Se a cópia mais a conferência já custam o que a CPU gasta, nenhuma GPU ganha, com qualquer
kernel (mesmo de tempo zero), qualquer lançamento e qualquer número de linhas. -/
theorem nenhuma_gpu_ganha (g : Gpu) (w n : Nat) (h : w ≤ g.copia + g.confere) : n * w ≤ g.tempo n := by
  have := Nat.mul_le_mul_left n (Nat.le_trans h (show g.copia + g.confere ≤ g.copia + g.kernel + g.confere by omega))
  unfold Gpu.tempo; omega

/-- O limite com tempos medidos num `n` só: cópia e conferência são cotas inferiores do tempo da GPU. -/
theorem nenhuma_gpu_ganha_em {cpu gpu copia confere kernel : Nat} (hg : copia + kernel + confere ≤ gpu)
    (h : cpu ≤ copia + confere) : cpu ≤ gpu := by omega

/-- Se a CPU também confere o resultado, a conferência não muda quem ganha. -/
theorem conferencia_cancela (cpu gpu confere : Nat) : gpu + confere < cpu + confere ↔ gpu < cpu := by omega

/-- **Teto do ganho.** A operação gasta `troca + resto`, e a GPU só substitui `troca` (por `gpu`, quanto for).
Se a operação inteira fica `p / q` vezes mais rápida, então `p / q ≤ (troca + resto) / resto`. -/
theorem teto (troca resto gpu p q : Nat) (h : p * (gpu + resto) ≤ q * (troca + resto)) :
    p * resto ≤ q * (troca + resto) :=
  Nat.le_trans (Nat.mul_le_mul_left p (Nat.le_add_left resto gpu)) h

/-! ## Com as taxas medidas

RTX 5080 em PCIe 5.0 x16 contra 16 tarefas num Ryzen 7 9700X; cotas tiradas das medidas de 14/12/2026
(`docs/gpu.md`), de 100 mil a 100 milhões de linhas. Os números entram como hipótese. -/

/-- Radix de chaves de 64 bits com as cópias, 8 bytes de ida e 4 de volta por linha: até 0,9 ms mais 1,8 ns por linha.
A conferência fica de fora porque o `sort` de hoje já a faz. -/
def radix : Gpu := { lancamento := 900000000, copia := 1000, kernel := 800, confere := 0 }

/-- **Radix**: se a CPU gasta pelo menos 4,49 ns por linha e a GPU no máximo o que diz `radix`, a partir de
100 mil linhas, a GPU ganha com 334.573 linhas ou mais. -/
theorem radix_ganha (cpu gpu : Nat → Nat) (hc : ∀ n, 100000 ≤ n → n * 4490 ≤ cpu n)
    (hg : ∀ n, 100000 ≤ n → gpu n ≤ radix.tempo n) (n : Nat) (hn : 334573 ≤ n) : gpu n < cpu n :=
  ganha_de_cotas cpu gpu radix 4490 100000 hc hg (by decide) n (by omega)
    (Nat.lt_of_lt_of_le (by decide) hn)

/-- **`sort` inteiro com 3 milhões de linhas e 4 colunas**: 20,8 ms de radix e 55,8 ms de conferência e
escolha das linhas. Nenhuma GPU, trocando só o radix, chega a 1,4 vez mais rápido. -/
theorem sort_teto (gpu : Nat) : ¬ 14 * (gpu + 55800) ≤ 10 * (20800 + 55800) := by omega

/-- **Soma de `int64`**: a cópia, sozinha, custa 350 ps por linha ou mais, e a CPU soma em 329 ps ou menos (1 milhão de linhas ou mais). Nenhuma
GPU ganha com os dados na memória da CPU, nem sem conferência. -/
theorem soma_nao_ganha (g : Gpu) (hg : 350 ≤ g.copia) (n w : Nat) (hw : w ≤ 329) : n * w ≤ g.tempo n :=
  nenhuma_gpu_ganha g w n (by omega)

/-! ## Axiomas

`scripts/Axiomas.lean` só olha a biblioteca; aqui a conferência é esta. -/

/-- info: 'GpuCusto.ganha_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ganha_iff
/-- info: 'GpuCusto.ganha_de_cotas' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ganha_de_cotas
/-- info: 'GpuCusto.economia' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms economia
/-- info: 'GpuCusto.nenhuma_gpu_ganha' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nenhuma_gpu_ganha
/-- info: 'GpuCusto.nenhuma_gpu_ganha_em' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms nenhuma_gpu_ganha_em
/-- info: 'GpuCusto.conferencia_cancela' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms conferencia_cancela
/-- info: 'GpuCusto.teto' does not depend on any axioms -/
#guard_msgs in #print axioms teto
/-- info: 'GpuCusto.radix_ganha' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms radix_ganha
/-- info: 'GpuCusto.sort_teto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sort_teto
/-- info: 'GpuCusto.soma_nao_ganha' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms soma_nao_ganha

end GpuCusto
