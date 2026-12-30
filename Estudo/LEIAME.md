# Estudo: menos cópias

Protótipos fora da biblioteca, de 30/12/2026. A branch parte de `perf/menos-copias`.

| Arquivo | O que tem |
|---|---|
| `Escrita.lean` (`estudo-escrita`) | várias tarefas escrevendo num buffer: cada passagem de mão copia o buffer inteiro |
| `Colunas.lean` (`estudo-colunas`) | colunas de saída feitas ao mesmo tempo |
| `Vistas.lean` | teoremas de vista, tabela em pedaços, `join` por posições e buffer em pedaços iguais |
| `Pedacos.lean` (`estudo-pedacos`) | conta seguida de soma: juntando, em pedaços e direto; leitura solta em pedaços |
| `Meio.lean` | `concat`+`sort` por intercalação e `concat`+`group_by` com um estado só, com os teoremas |
| `MeioBench.lean` (`estudo-meio`), `meio_polars.py` | tempos dos pares de etapas, nossos e do polars |
| `Ruins.lean` (`estudo-ruins`) | casos ruins do que foi para `perf/menos-copias` |
| `mapa.py` | mapa das cópias a partir de `scripts/bench_perfil.py --dono-da-junta` |
| `patches/` | o que foi medido e descartado, sobre `1d326e7` |
