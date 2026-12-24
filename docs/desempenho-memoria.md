# Memória: Tabulean e polars

<!-- As tabelas são geradas por scripts/bench.py; o texto é escrito à mão. -->

Quanto de memória cada consulta de [desempenho.md](desempenho.md), [H2O](desempenho-h2o.md), [TPC-H](desempenho-tpch.md) e [Parquet](desempenho-parquet.md) usa. **Os números são provisórios**: uma execução de cada.

**Os números desta página são contra o polars no modo eager**, e ainda não foram refeitos contra o melhor modo. O lazy e o streaming podem gastar menos memória; nenhuma comparação daqui vale contra eles. Desde 23/12/2026, `--memoria` roda os três modos e compara com o de menor pico, escrito ao lado do número.

**No total, o Tabulean costuma ocupar menos que o polars eager.** O pico do processo, na mediana das consultas:

| Dados | 1 thread | 16 threads |
|---|---:|---:|
| Viagens de táxi | 0,75× | 0,85× |
| TPC-H, SF1 | 0,81× | 0,93× |
| TPC-H, SF10 | 0,81× | 0,82× |
| H2O | 0,94× | 1,03× |
| Parquet | 1,02× | 1,12× |

A vantagem vem dos dados carregados, que ocupam menos: em SF10, 8,5 GB contra 10,6. Hipótese: o polars guarda 16 bytes por texto além do conteúdo, e o Tabulean, 4.

## Onde gastamos mais

São os casos em que a consulta gasta, além dos dados, bem mais que no polars. Os números foram medidos; **as causas são hipóteses**, nenhuma foi testada para a memória.

| Onde | Além dos dados, Tabulean e polars | Hipótese da causa |
|---|---|---|
| H2O q9, K=10 mil (quase um grupo por linha) | 4,0 GB e 1,3 a 1,5 GB | A receita é outra: falta `corr` no `agg`, e a correlação sai de seis somas por grupo. São dez milhões de grupos, com uma coluna por soma e as contas do meio |
| H2O q6, K=10 mil | 2,1 GB e 0,8 a 0,9 GB | Cada agregação refaz a tabela de grupos, do tamanho das linhas |
| H2O q2, K=10 mil, e q10 | 1,9 a 2,0 GB e 1,3 a 1,8 GB | A mesma |
| H2O q5, K=100 | 400 a 450 MB e 70 a 80 MB | A mesma, com três somas |
| TPC-H q21, SF10 | 3,3 a 3,5 GB e 2,1 a 2,8 GB | `n_unique` por grupo guarda todos os pares de chave e valor |
| TPC-H q18, SF10 | 2,5 GB e 1,6 a 2,1 GB | A tabela de grupos, com 15 milhões de pedidos |
| Ler textos longos | 640 MB e 230 MB, para uma tabela de 220 MB | O texto existe três vezes ao mesmo tempo: nas páginas descomprimidas, por pedaço e na coluna final |
| Gravar textos longos | 450 MB e 250 a 320 MB | O texto é copiado antes de comprimir |
| Ler Parquet com 16 threads | 1,5 a 2 vezes o polars, na tabela de 7 colunas | Cada tarefa tem os seus buffers, e parte não é devolvida: veja abaixo |
| H2O q1 e q4, K=100 | 80 a 140 MB e 10 a 20 MB | Uma coluna a mais por linha, com o número do grupo ou a chave convertida. A razão é alta, mas o valor é pequeno |

**Com 16 threads, sobra memória depois da carga.** Com os mesmos dados, o processo do Tabulean ocupa de 90 a 180 MB a mais que com 1 thread, tanto em SF1 quanto em SF10. No polars são de 10 a 40 MB. Hipótese: cada thread guarda páginas do alocador parcialmente usadas.

**Onde gastamos menos:** os `join` do H2O (0,6 a 0,8 vez), a q9 do TPC-H (0,3 a 0,6) e, com 16 threads, a q8 do H2O (0,4 a 0,6), mesmo com uma receita que ordena tudo.

## Como ler as tabelas

- Cada número é memória residente, em MB (milhões de bytes): as páginas do processo que estão na memória física.
- `1500 (+400)`: o pico do processo foi de 1500 MB, 400 a mais do que ele ocupava com os dados já carregados. Os 400 são o que a consulta gasta além dos dados: o resultado e o que ela usa no caminho.
- "Razão" é Tabulean ÷ polars, do pico e, entre parênteses, do que passa dos dados. Há um traço quando os dois lados gastam menos de 10 MB.

## H2O, 10 milhões de linhas

<!-- memoria h2o 1e7 -->
**15/12/2026**, Windows 11, 16 processadores lógicos, Lean nightly-2026-12-09, polars 2.2.0; mediana de 1 execução.

| Operação | Tabulean, 1 thread | polars, 1 thread | razão | Tabulean, 16 threads | polars, 16 threads | razão |
|---|---:|---:|---:|---:|---:|---:|
| K=100, q1: `sum` de `v1` por `id1` | 765 (+82) | 829 (+10) | 0.9× (8.1×) | 924 (+89) | 854 (+19) | 1.1× (4.6×) |
| K=100, q2: `sum` de `v1` por `id1` e `id2` | 956 (+288) | 1319 (+501) | 0.7× (0.6×) | 1124 (+282) | 1339 (+505) | 0.8× (0.6×) |
| K=100, q3: `sum` de `v1` e `mean` de `v3` por `id3` | 1160 (+493) | 1137 (+318) | 1.0× (1.5×) | 1256 (+417) | 1142 (+308) | 1.1× (1.4×) |
| K=100, q4: `mean` de `v1`, `v2` e `v3` por `id4` | 791 (+124) | 828 (+10) | 1.0× (12.2×) | 961 (+139) | 852 (+18) | 1.1× (7.7×) |
| K=100, q5: `sum` de `v1`, `v2` e `v3` por `id6` | 1122 (+454) | 897 (+79) | 1.3× (5.8×) | 1244 (+404) | 911 (+77) | 1.4× (5.2×) |
| K=100, q6: `median` e `std` de `v3` por `id4` e `id5` | 854 (+186) | 963 (+145) | 0.9× (1.3×) | 1041 (+228) | 979 (+147) | 1.1× (1.6×) |
| K=100, q7: `max` de `v1` menos `min` de `v2` por `id3` | 1160 (+493) | 1137 (+318) | 1.0× (1.5×) | 1270 (+447) | 1142 (+309) | 1.1× (1.4×) |
| K=100, q8: os dois maiores `v3` de cada `id6` | 1066 (+398) | 959 (+140) | 1.1× (2.8×) | 1238 (+402) | 1745 (+911) | 0.7× (0.4×) |
| K=100, q9: quadrado da correlação de `v1` e `v2` por `id2` e `id4` | 1118 (+451) | 1300 (+482) | 0.9× (0.9×) | 1286 (+458) | 1321 (+486) | 1.0× (0.9×) |
| K=100, q10: `sum` de `v3` e `len` pelas seis chaves | 2662 (+1994) | 2341 (+1522) | 1.1× (1.3×) | 2722 (+1880) | 2567 (+1734) | 1.1× (1.1×) |
| K=10 mil, q1: `sum` de `v1` por `id1` | 906 (+222) | 1119 (+301) | 0.8× (0.7×) | 961 (+177) | 1135 (+303) | 0.8× (0.6×) |
| K=10 mil, q2: `sum` de `v1` por `id1` e `id2` | 2661 (+1977) | 2117 (+1299) | 1.3× (1.5×) | 2697 (+1906) | 2301 (+1468) | 1.2× (1.3×) |
| K=10 mil, q3: `sum` de `v1` e `mean` de `v3` por `id3` | 809 (+125) | 1112 (+294) | 0.7× (0.4×) | 955 (+155) | 1124 (+290) | 0.8× (0.5×) |
| K=10 mil, q4: `mean` de `v1`, `v2` e `v3` por `id4` | 871 (+187) | 879 (+61) | 1.0× (3.1×) | 950 (+160) | 896 (+63) | 1.1× (2.5×) |
| K=10 mil, q5: `sum` de `v1`, `v2` e `v3` por `id6` | 738 (+54) | 874 (+56) | 0.8× (1.0×) | 821 (+38) | 883 (+50) | 0.9× (0.8×) |
| K=10 mil, q6: `median` e `std` de `v3` por `id4` e `id5` | 2813 (+2129) | 1742 (+924) | 1.6× (2.3×) | 2876 (+2101) | 1608 (+777) | 1.8× (2.7×) |
| K=10 mil, q7: `max` de `v1` menos `min` de `v2` por `id3` | 809 (+125) | 1112 (+294) | 0.7× (0.4×) | 919 (+137) | 1121 (+289) | 0.8× (0.5×) |
| K=10 mil, q8: os dois maiores `v3` de cada `id6` | 1062 (+379) | 942 (+125) | 1.1× (3.0×) | 1189 (+393) | 1724 (+891) | 0.7× (0.4×) |
| K=10 mil, q9: quadrado da correlação de `v1` e `v2` por `id2` e `id4` | 4724 (+4040) | 2088 (+1270) | 2.3× (3.2×) | 4787 (+3987) | 2337 (+1504) | 2.0× (2.7×) |
| K=10 mil, q10: `sum` de `v3` e `len` pelas seis chaves | 2680 (+1996) | 2358 (+1540) | 1.1× (1.3×) | 2701 (+1910) | 2593 (+1760) | 1.0× (1.1×) |
| K=100, 5% de nulos, q1: `sum` de `v1` por `id1` | 750 (+82) | 844 (+11) | 0.9× (7.2×) | 927 (+89) | 877 (+21) | 1.1× (4.3×) |
| K=100, 5% de nulos, q2: `sum` de `v1` por `id1` e `id2` | 957 (+290) | 1327 (+495) | 0.7× (0.6×) | 1138 (+298) | 1354 (+498) | 0.8× (0.6×) |
| K=100, 5% de nulos, q3: `sum` de `v1` e `mean` de `v3` por `id3` | 1161 (+493) | 1148 (+316) | 1.0× (1.6×) | 1256 (+409) | 1163 (+308) | 1.1× (1.3×) |
| K=100, 5% de nulos, q4: `mean` de `v1`, `v2` e `v3` por `id4` | 792 (+125) | 844 (+11) | 0.9× (11.0×) | 955 (+140) | 875 (+19) | 1.1× (7.5×) |
| K=100, 5% de nulos, q5: `sum` de `v1`, `v2` e `v3` por `id6` | 1122 (+455) | 909 (+76) | 1.2× (6.0×) | 1280 (+435) | 923 (+68) | 1.4× (6.4×) |
| K=100, 5% de nulos, q6: `median` e `std` de `v3` por `id4` e `id5` | 855 (+188) | 1055 (+223) | 0.8× (0.8×) | 1055 (+212) | 1085 (+228) | 1.0× (0.9×) |
| K=100, 5% de nulos, q7: `max` de `v1` menos `min` de `v2` por `id3` | 1161 (+494) | 1148 (+316) | 1.0× (1.6×) | 1247 (+424) | 1167 (+310) | 1.1× (1.4×) |
| K=100, 5% de nulos, q8: os dois maiores `v3` de cada `id6` | 1635 (+969) | 1706 (+874) | 1.0× (1.1×) | 1753 (+914) | 2469 (+1613) | 0.7× (0.6×) |
| K=100, 5% de nulos, q9: quadrado da correlação de `v1` e `v2` por `id2` e `id4` | 1119 (+452) | 1320 (+487) | 0.8× (0.9×) | 1284 (+455) | 1346 (+491) | 1.0× (0.9×) |
| K=100, 5% de nulos, q10: `sum` de `v3` e `len` pelas seis chaves | 2663 (+1996) | 2374 (+1541) | 1.1× (1.3×) | 2714 (+1885) | 2637 (+1780) | 1.0× (1.1×) |
| join, q1: `join` com a tabela pequena, por `id1` | 1225 (+679) | 1639 (+902) | 0.7× (0.8×) | 1339 (+617) | 1670 (+915) | 0.8× (0.7×) |
| join, q2: `join` com a média, por `id2` | 1353 (+806) | 1819 (+1082) | 0.7× (0.7×) | 1462 (+750) | 1849 (+1096) | 0.8× (0.7×) |
| join, q3: `join` à esquerda com a média, por `id2` | 886 (+340) | 1263 (+526) | 0.7× (0.6×) | 1082 (+360) | 1278 (+526) | 0.8× (0.7×) |
| join, q4: `join` com a média, por `id5`, de texto | 1294 (+748) | 1712 (+974) | 0.8× (0.8×) | 1384 (+670) | 1743 (+988) | 0.8× (0.7×) |
| join, q5: `join` com a grande, por `id3` | 2048 (+996) | 2681 (+1262) | 0.8× (0.8×) | 2103 (+888) | 2726 (+1282) | 0.8× (0.7×) |

<!-- fim -->

## TPC-H, SF1

<!-- memoria tpch sf1 -->
**15/12/2026**, Windows 11, 16 processadores lógicos, Lean nightly-2026-12-09, polars 2.2.0; mediana de 1 execução.

| Operação | Tabulean, 1 thread | polars, 1 thread | razão | Tabulean, 16 threads | polars, 16 threads | razão |
|---|---:|---:|---:|---:|---:|---:|
| q1: resumo de preços por situação | 1753 (+851) | 1971 (+855) | 0.9× (1.0×) | 1860 (+803) | 1995 (+858) | 0.9× (0.9×) |
| q2: fornecedor de menor custo | 907 (+6) | 1120 (+4) | 0.8× (-) | 1055 (+4) | 1136 (+6) | 0.9× (-) |
| q3: pedidos de maior valor a entregar | 1043 (+141) | 1246 (+130) | 0.8× (1.1×) | 1174 (+116) | 1261 (+132) | 0.9× (0.9×) |
| q4: pedidos por prioridade, com atraso | 1009 (+108) | 1211 (+96) | 0.8× (1.1×) | 1147 (+89) | 1228 (+99) | 0.9× (0.9×) |
| q5: receita por país, na Ásia | 940 (+39) | 1138 (+22) | 0.8× (1.8×) | 1127 (+51) | 1166 (+37) | 1.0× (1.4×) |
| q6: receita com desconto | 903 (+2) | 1122 (+6) | 0.8× (-) | 1071 (+9) | 1140 (+11) | 0.9× (0.8×) |
| q7: volume entre dois países | 990 (+89) | 1206 (+90) | 0.8× (1.0×) | 1123 (+76) | 1227 (+98) | 0.9× (0.8×) |
| q8: participação no mercado | 914 (+13) | 1133 (+17) | 0.8× (0.7×) | 1088 (+12) | 1149 (+20) | 0.9× (0.6×) |
| q9: lucro por país e ano | 951 (+50) | 1205 (+89) | 0.8× (0.6×) | 1101 (+42) | 1257 (+127) | 0.9× (0.3×) |
| q10: clientes com mais devoluções | 959 (+58) | 1186 (+70) | 0.8× (0.8×) | 1106 (+48) | 1253 (+124) | 0.9× (0.4×) |
| q11: peças de maior valor em estoque | 905 (+4) | 1123 (+7) | 0.8× (-) | 1045 (+5) | 1149 (+11) | 0.9× (0.4×) |
| q12: pedidos por modo de envio | 914 (+12) | 1122 (+6) | 0.8× (1.9×) | 1093 (+26) | 1141 (+13) | 1.0× (2.0×) |
| q14: efeito de promoções | 908 (+6) | 1125 (+9) | 0.8× (-) | 1059 (+10) | 1148 (+21) | 0.9× (0.5×) |
| q15: maior fornecedor | 911 (+9) | 1131 (+15) | 0.8× (0.6×) | 1085 (+15) | 1156 (+27) | 0.9× (0.5×) |
| q17: receita de pedidos pequenos | 901 (+0) | 1119 (+3) | 0.8× (-) | 1065 (+1) | 1134 (+4) | 0.9× (-) |
| q18: clientes de pedidos grandes | 1170 (+268) | 1257 (+141) | 0.9× (1.9×) | 1318 (+258) | 1247 (+120) | 1.1× (2.2×) |
| q19: receita com muitas condições | 923 (+22) | 1156 (+40) | 0.8× (0.5×) | 1073 (+25) | 1185 (+56) | 0.9× (0.4×) |
| q20: possíveis promoções | 1040 (+139) | 1245 (+128) | 0.8× (1.1×) | 1124 (+65) | 1275 (+145) | 0.9× (0.4×) |
| q21: fornecedores que atrasaram | 1271 (+370) | 1324 (+209) | 1.0× (1.8×) | 1343 (+276) | 1442 (+312) | 0.9× (0.9×) |
| q22: clientes sem pedidos | 917 (+15) | 1123 (+7) | 0.8× (2.3×) | 1059 (+6) | 1138 (+9) | 0.9× (-) |

<!-- fim -->

## TPC-H, SF10

<!-- memoria tpch sf10 -->
**15/12/2026**, Windows 11, 16 processadores lógicos, Lean nightly-2026-12-09, polars 2.2.0; mediana de 1 execução.

| Operação | Tabulean, 1 thread | polars, 1 thread | razão | Tabulean, 16 threads | polars, 16 threads | razão |
|---|---:|---:|---:|---:|---:|---:|
| q1: resumo de preços por situação | 16888 (+8422) | 19152 (+8526) | 0.9× (1.0×) | 17054 (+8452) | 19180 (+8535) | 0.9× (1.0×) |
| q2: fornecedor de menor custo | 8536 (+70) | 10636 (+11) | 0.8× (6.6×) | 8698 (+74) | 10663 (+18) | 0.8× (4.2×) |
| q3: pedidos de maior valor a entregar | 9837 (+1371) | 11876 (+1250) | 0.8× (1.1×) | 9930 (+1297) | 11902 (+1257) | 0.8× (1.0×) |
| q4: pedidos por prioridade, com atraso | 9544 (+1078) | 11563 (+938) | 0.8× (1.2×) | 9681 (+1035) | 11596 (+951) | 0.8× (1.1×) |
| q5: receita por país, na Ásia | 8820 (+354) | 10799 (+174) | 0.8× (2.0×) | 8948 (+342) | 10832 (+187) | 0.8× (1.8×) |
| q6: receita com desconto | 8509 (+43) | 10673 (+47) | 0.8× (0.9×) | 8617 (+31) | 10718 (+73) | 0.8× (0.4×) |
| q7: volume entre dois países | 9310 (+844) | 11485 (+859) | 0.8× (1.0×) | 9442 (+852) | 11543 (+897) | 0.8× (0.9×) |
| q8: participação no mercado | 8598 (+132) | 10768 (+142) | 0.8× (0.9×) | 8757 (+118) | 10805 (+161) | 0.8× (0.7×) |
| q9: lucro por país e ano | 8926 (+460) | 11498 (+873) | 0.8× (0.5×) | 9016 (+382) | 11722 (+1076) | 0.8× (0.4×) |
| q10: clientes com mais devoluções | 9048 (+582) | 11294 (+668) | 0.8× (0.9×) | 9185 (+539) | 11499 (+854) | 0.8× (0.6×) |
| q11: peças de maior valor em estoque | 8525 (+59) | 10659 (+34) | 0.8× (1.7×) | 8659 (+29) | 10694 (+48) | 0.8× (0.6×) |
| q12: pedidos por modo de envio | 8610 (+144) | 10657 (+32) | 0.8× (4.5×) | 8746 (+132) | 10715 (+70) | 0.8× (1.9×) |
| q14: efeito de promoções | 8531 (+65) | 10694 (+68) | 0.8× (1.0×) | 8674 (+62) | 10744 (+98) | 0.8× (0.6×) |
| q15: maior fornecedor | 8646 (+181) | 10757 (+131) | 0.8× (1.4×) | 8760 (+141) | 10884 (+238) | 0.8× (0.6×) |
| q17: receita de pedidos pequenos | 8468 (+2) | 10634 (+8) | 0.8× (-) | 8615 (+7) | 10658 (+12) | 0.8× (0.6×) |
| q18: clientes de pedidos grandes | 10996 (+2530) | 12690 (+2065) | 0.9× (1.2×) | 11064 (+2462) | 12260 (+1616) | 0.9× (1.5×) |
| q19: receita com muitas condições | 8696 (+230) | 10996 (+371) | 0.8× (0.6×) | 8780 (+171) | 11074 (+429) | 0.8× (0.4×) |
| q20: possíveis promoções | 9761 (+1295) | 11715 (+1089) | 0.8× (1.2×) | 9813 (+1184) | 11943 (+1297) | 0.8× (0.9×) |
| q21: fornecedores que atrasaram | 11937 (+3471) | 12690 (+2064) | 0.9× (1.7×) | 11978 (+3338) | 13427 (+2782) | 0.9× (1.2×) |
| q22: clientes sem pedidos | 8607 (+142) | 10677 (+51) | 0.8× (2.8×) | 8745 (+120) | 10706 (+62) | 0.8× (2.0×) |

<!-- fim -->

## Ler e gravar Parquet

<!-- memoria parquet - -->
**15/12/2026**, Windows 11, 16 processadores lógicos, Lean nightly-2026-12-09, polars 2.2.0; mediana de 1 execução.

| Operação | Tabulean, 1 thread | polars, 1 thread | razão | Tabulean, 16 threads | polars, 16 threads | razão |
|---|---:|---:|---:|---:|---:|---:|
| Ler: 3 milhões de linhas e 7 colunas, Snappy | 463 (+321) | 438 (+285) | 1.1× (1.1×) | 640 (+499) | 448 (+296) | 1.4× (1.7×) |
| Ler: a mesma tabela, ZSTD | 444 (+320) | 420 (+285) | 1.1× (1.1×) | 628 (+505) | 434 (+300) | 1.4× (1.7×) |
| Ler: a mesma tabela, GZIP | 441 (+318) | 419 (+286) | 1.1× (1.1×) | 624 (+501) | 434 (+300) | 1.4× (1.7×) |
| Ler: a mesma tabela, Snappy, sem dicionário | 555 (+397) | 451 (+282) | 1.2× (1.4×) | 737 (+579) | 460 (+290) | 1.6× (2.0×) |
| Ler: a mesma tabela, Snappy, 300 grupos de linhas | 540 (+370) | 486 (+305) | 1.1× (1.2×) | 649 (+479) | 496 (+316) | 1.3× (1.5×) |
| Ler: 240 colunas e 100 mil linhas, Snappy | 408 (+287) | 413 (+281) | 1.0× (1.0×) | 522 (+401) | 468 (+336) | 1.1× (1.2×) |
| Ler: 200 mil linhas com textos de 50 a 2000 bytes, Snappy | 742 (+641) | 336 (+225) | 2.2× (2.9×) | 746 (+645) | 338 (+227) | 2.2× (2.8×) |
| Ler: 3 milhões de linhas e 9 colunas com 90% de nulos, Snappy | 264 (+210) | 347 (+283) | 0.8× (0.7×) | 313 (+260) | 359 (+295) | 0.9× (0.9×) |
| Gravar: 3 milhões de linhas e 7 colunas, Snappy | 483 (+213) | 554 (+223) | 0.9× (1.0×) | 631 (+205) | 609 (+268) | 1.0× (0.8×) |
| Gravar: a mesma tabela, ZSTD | 440 (+171) | 502 (+171) | 0.9× (1.0×) | 565 (+139) | 563 (+222) | 1.0× (0.6×) |
| Gravar: a mesma tabela, sem compressão | 567 (+297) | 663 (+332) | 0.9× (0.9×) | 704 (+293) | 699 (+359) | 1.0× (0.8×) |
| Gravar: a mesma tabela, Snappy, 300 grupos de linhas | 560 (+290) | 550 (+220) | 1.0× (1.3×) | 663 (+261) | 593 (+253) | 1.1× (1.0×) |
| Gravar: 240 colunas e 100 mil linhas, Snappy | 516 (+193) | 618 (+288) | 0.8× (0.7×) | 627 (+196) | 665 (+278) | 0.9× (0.7×) |
| Gravar: 200 mil linhas com textos de 50 a 2000 bytes, Snappy | 703 (+446) | 521 (+247) | 1.3× (1.8×) | 715 (+452) | 596 (+319) | 1.2× (1.4×) |
| Gravar: 3 milhões de linhas e 9 colunas com 90% de nulos, Snappy | 279 (+34) | 369 (+38) | 0.8× (0.9×) | 327 (+61) | 428 (+90) | 0.8× (0.7×) |

Com o resultado pronto, em MB:

| Operação | Tabulean, 1 thread | polars, 1 thread | razão | Tabulean, 16 threads | polars, 16 threads | razão |
|---|---:|---:|---:|---:|---:|---:|
| Ler: 3 milhões de linhas e 7 colunas, Snappy | 373 (+232) | 434 (+282) | 0.9× (0.8×) | 543 (+401) | 443 (+291) | 1.2× (1.4×) |
| Ler: a mesma tabela, ZSTD | 354 (+231) | 416 (+282) | 0.9× (0.8×) | 522 (+399) | 426 (+292) | 1.2× (1.4×) |
| Ler: a mesma tabela, GZIP | 355 (+232) | 416 (+282) | 0.9× (0.8×) | 516 (+393) | 426 (+292) | 1.2× (1.3×) |
| Ler: a mesma tabela, Snappy, sem dicionário | 387 (+228) | 451 (+282) | 0.9× (0.8×) | 510 (+351) | 460 (+290) | 1.1× (1.2×) |
| Ler: a mesma tabela, Snappy, 300 grupos de linhas | 402 (+232) | 485 (+304) | 0.8× (0.8×) | 535 (+365) | 496 (+315) | 1.1× (1.2×) |
| Ler: 240 colunas e 100 mil linhas, Snappy | 407 (+285) | 413 (+281) | 1.0× (1.0×) | 501 (+380) | 468 (+336) | 1.1× (1.1×) |
| Ler: 200 mil linhas com textos de 50 a 2000 bytes, Snappy | 320 (+219) | 336 (+225) | 1.0× (1.0×) | 325 (+224) | 338 (+227) | 1.0× (1.0×) |
| Ler: 3 milhões de linhas e 9 colunas com 90% de nulos, Snappy | 260 (+207) | 344 (+280) | 0.8× (0.7×) | 282 (+229) | 348 (+284) | 0.8× (0.8×) |

<!-- fim -->

## Viagens de táxi

<!-- memoria taxi - -->
**15/12/2026**, Windows 11, 16 processadores lógicos, Lean nightly-2026-12-09, polars 2.2.0; mediana de 1 execução.

| Operação | Tabulean, 1 thread | polars, 1 thread | razão | Tabulean, 16 threads | polars, 16 threads | razão |
|---|---:|---:|---:|---:|---:|---:|
| Ler 10 colunas de Parquet (da memória) | 874 (+266) | 1100 (+274) | 0.8× (1.0×) | 998 (+276) | 1141 (+278) | 0.9× (1.0×) |
| Gravar 10 colunas em Parquet, Snappy (na memória) | 702 (+94) | 954 (+128) | 0.7× (0.7×) | 838 (+118) | 1059 (+204) | 0.8× (0.6×) |
| `filter` com duas condições | 655 (+46) | 872 (+47) | 0.8× (1.0×) | 763 (+42) | 902 (+47) | 0.8× (0.9×) |
| `with_columns` com uma expressão aritmética | 635 (+27) | 851 (+25) | 0.7× (1.1×) | 755 (+33) | 888 (+25) | 0.8× (1.3×) |
| `sum` e `mean` no frame todo | 609 (+0) | 826 (+0) | 0.7× (-) | 717 (+0) | 864 (+0) | 0.8× (-) |
| `group_by` de uma chave `int64`: `len`, `sum`, `mean` | 609 (+1) | 846 (+20) | 0.7× (0.0×) | 723 (+0) | 882 (+20) | 0.8× (0.0×) |
| `group_by` de uma chave `int64`: `min`, `max` | 609 (+1) | 846 (+20) | 0.7× (0.0×) | 723 (+0) | 874 (+20) | 0.8× (0.0×) |
| `group_by` de duas chaves `int64`: `len`, `sum` | 656 (+47) | 895 (+69) | 0.7× (0.7×) | 760 (+39) | 910 (+55) | 0.8× (0.7×) |
| `group_by` de uma chave de texto: `len`, `sum` | 627 (+19) | 827 (+1) | 0.8× (18.5×) | 731 (+13) | 864 (+0) | 0.8× (>13×) |
| `group_by` de uma chave `int64`: `n_unique` de outra coluna `int64` | 638 (+29) | 851 (+25) | 0.7× (1.2×) | 745 (+25) | 895 (+40) | 0.8× (0.6×) |
| `group_by` de uma chave `int64`: `quantile(0.9)` de `float64` | 651 (+43) | 848 (+22) | 0.8× (1.9×) | 776 (+52) | 880 (+25) | 0.9× (2.1×) |
| `group_by` de uma chave `int64`: `std` de `float64` | 657 (+48) | 846 (+20) | 0.8× (2.4×) | 774 (+51) | 875 (+20) | 0.9× (2.5×) |
| `group_by` de uma chave `int64`: `min`, `max` de texto | 628 (+19) | 846 (+20) | 0.7× (0.9×) | 734 (+13) | 875 (+20) | 0.8× (0.6×) |
| `min` e `max` de texto no frame todo | 609 (+0) | 826 (+0) | 0.7× (-) | 724 (+0) | 855 (+0) | 0.8× (-) |
| `join` à esquerda com 265 zonas | 651 (+42) | 876 (+50) | 0.7× (0.8×) | 759 (+40) | 905 (+50) | 0.8× (0.8×) |
| `join` à esquerda com 265 zonas, com o nome da zona na saída | 677 (+69) | 900 (+74) | 0.8× (0.9×) | 773 (+53) | 929 (+74) | 0.8× (0.7×) |
| `join` à esquerda por duas chaves `int64`, com uma linha por par de zonas | 651 (+42) | 927 (+101) | 0.7× (0.4×) | 764 (+40) | 1006 (+150) | 0.8× (0.3×) |
| `join` cruzado com uma tabela de 3 linhas | 1397 (+788) | 1749 (+923) | 0.8× (0.9×) | 1508 (+787) | 1821 (+966) | 0.8× (0.8×) |
| `unique` de duas colunas `int64` | 650 (+41) | 894 (+68) | 0.7× (0.6×) | 760 (+37) | 910 (+55) | 0.8× (0.7×) |
| `value_counts` de uma coluna `int64` | 609 (+1) | 846 (+20) | 0.7× (0.0×) | 725 (+0) | 876 (+20) | 0.8× (0.0×) |
| `sort` decrescente por uma coluna `float64` | 865 (+256) | 1110 (+284) | 0.8× (0.9×) | 954 (+234) | 1144 (+289) | 0.8× (0.8×) |
| `sort` por uma coluna de texto (3 colunas) | 730 (+121) | 973 (+147) | 0.7× (0.8×) | 850 (+128) | 1010 (+147) | 0.8× (0.9×) |
| `filter` por igualdade de texto (3 colunas) | 616 (+8) | 832 (+6) | 0.7× (-) | 729 (+7) | 860 (+6) | 0.8× (-) |
| `concat` do frame com ele mesmo | 1083 (+474) | 1368 (+542) | 0.8× (0.9×) | 1195 (+474) | 1396 (+542) | 0.9× (0.9×) |
| `str.len_chars` | 635 (+26) | 838 (+12) | 0.8× (2.1×) | 749 (+28) | 867 (+12) | 0.9× (2.2×) |
| `str.contains` (literal) em texto ASCII | 641 (+33) | 852 (+26) | 0.8× (1.3×) | 764 (+43) | 880 (+25) | 0.9× (1.7×) |
| `str.to_lowercase` em texto com acentos | 673 (+65) | 876 (+50) | 0.8× (1.3×) | 770 (+51) | 904 (+49) | 0.9× (1.0×) |
| `dt.hour` | 635 (+27) | 854 (+28) | 0.7× (0.9×) | 748 (+28) | 882 (+28) | 0.8× (1.0×) |
| `dt.truncate` de uma hora | 635 (+27) | 851 (+25) | 0.7× (1.1×) | 757 (+34) | 880 (+25) | 0.9× (1.3×) |
| `cum_sum().over(...)` por zona | 648 (+40) | 935 (+109) | 0.7× (0.4×) | 761 (+37) | 958 (+95) | 0.8× (0.4×) |
| `shift(1).over(...)` por zona | 662 (+54) | 913 (+87) | 0.7× (0.6×) | 772 (+50) | 966 (+103) | 0.8× (0.5×) |
| `n_unique().over(...)` de uma coluna `int64`, por zona | 649 (+41) | 874 (+48) | 0.7× (0.9×) | 749 (+25) | 908 (+53) | 0.8× (0.5×) |
| `median().over(...)` de uma coluna `float64`, por zona | 651 (+43) | 871 (+46) | 0.7× (0.9×) | 775 (+53) | 899 (+44) | 0.9× (1.2×) |
| `rank` (`min`) de uma coluna `float64` | 708 (+99) | 900 (+74) | 0.8× (1.3×) | 844 (+124) | 953 (+98) | 0.9× (1.3×) |
| `rank` (`min`) com `over(...)` por zona | 743 (+134) | 924 (+98) | 0.8× (1.4×) | 855 (+134) | 952 (+97) | 0.9× (1.4×) |
| `round` com uma casa decimal | 635 (+27) | 851 (+25) | 0.7× (1.1×) | 755 (+34) | 880 (+25) | 0.9× (1.4×) |
| `abs` de `float64` | 635 (+27) | 851 (+25) | 0.7× (1.1×) | 754 (+30) | 880 (+25) | 0.9× (1.2×) |
| `clip` de `float64`, com os dois limites | 635 (+27) | 851 (+25) | 0.7× (1.1×) | 751 (+31) | 880 (+25) | 0.9× (1.2×) |
| `ceil` de `float64` | 635 (+27) | 851 (+25) | 0.7× (1.1×) | 754 (+32) | 879 (+25) | 0.9× (1.3×) |
| `filter` com `is_in` de 6 valores `int64` | 675 (+67) | 891 (+66) | 0.8× (1.0×) | 769 (+47) | 921 (+66) | 0.8× (0.7×) |
| `min` e `max` de `float32` no frame todo | 609 (+0) | 826 (+0) | 0.7× (-) | 723 (+0) | 855 (+0) | 0.8× (-) |
| `top_k` de 1000 linhas por uma coluna `float64` | 610 (+2) | 900 (+75) | 0.7× (0.0×) | 733 (+9) | 928 (+74) | 0.8× (0.1×) |
| `unpivot` de 3 colunas `float64` | 894 (+286) | 1121 (+295) | 0.8× (1.0×) | 1002 (+283) | 1149 (+295) | 0.9× (1.0×) |
| `join` semi com 6 zonas | 676 (+68) | 894 (+68) | 0.8× (1.0×) | 785 (+65) | 933 (+71) | 0.8× (0.9×) |
| `join` semi por texto, com `nulls_equal` | 618 (+10) | 900 (+75) | 0.7× (0.1×) | 732 (+9) | 929 (+75) | 0.8× (0.1×) |
| `str.to_uppercase` em texto ASCII | 668 (+59) | 875 (+49) | 0.8× (1.2×) | 790 (+69) | 913 (+49) | 0.9× (1.4×) |
| `str.to_uppercase` em texto com acentos | 673 (+65) | 875 (+49) | 0.8× (1.3×) | 769 (+52) | 903 (+49) | 0.9× (1.0×) |
| `str.replace_all` (literal) em texto ASCII | 654 (+45) | 875 (+49) | 0.7× (0.9×) | 736 (+16) | 904 (+49) | 0.8× (0.3×) |
| `str.strip_chars` com 2 caracteres | 661 (+53) | 875 (+49) | 0.8× (1.1×) | 743 (+20) | 904 (+49) | 0.8× (0.4×) |
| `str.head` em texto com acentos | 657 (+48) | 875 (+49) | 0.8× (1.0×) | 733 (+12) | 904 (+49) | 0.8× (0.2×) |
| `dt.second` | 635 (+27) | 854 (+28) | 0.7× (0.9×) | 751 (+27) | 883 (+28) | 0.9× (1.0×) |
| `dt.ordinal_day` | 635 (+27) | 857 (+31) | 0.7× (0.9×) | 757 (+30) | 885 (+31) | 0.9× (1.0×) |
| `shift(1)` sem `over` | 633 (+25) | 826 (+0) | 0.8× (>25×) | 745 (+25) | 855 (+0) | 0.9× (>25×) |
| `diff` de `int64` sem `over` | 633 (+25) | 851 (+25) | 0.7× (1.0×) | 746 (+25) | 879 (+25) | 0.8× (1.0×) |
| `cum_max` sem `over` | 637 (+28) | 851 (+25) | 0.7× (1.1×) | 747 (+28) | 879 (+25) | 0.8× (1.1×) |
| `forward_fill` sem `over` | 637 (+28) | 851 (+25) | 0.7× (1.1×) | 750 (+28) | 879 (+25) | 0.9× (1.1×) |
| `rolling_sum` com janela de 7 linhas | 635 (+27) | 851 (+25) | 0.7× (1.1×) | 752 (+31) | 880 (+25) | 0.9× (1.2×) |
| `rolling_sum` com janela de 100 linhas | 636 (+27) | 851 (+25) | 0.7× (1.1×) | 753 (+35) | 888 (+25) | 0.8× (1.4×) |
| `rolling_max` com janela de 7 linhas | 635 (+27) | 851 (+25) | 0.7× (1.1×) | 752 (+27) | 888 (+25) | 0.8× (1.1×) |
| `rolling_max` com janela de 100 linhas | 635 (+27) | 851 (+25) | 0.7× (1.1×) | 749 (+29) | 880 (+25) | 0.9× (1.2×) |
| `a - b` entre duas colunas `int64` | 635 (+27) | 851 (+25) | 0.7× (1.1×) | 751 (+28) | 880 (+25) | 0.9× (1.1×) |
| `a % b` entre duas colunas `int64` | 635 (+27) | 851 (+25) | 0.7× (1.1×) | 750 (+28) | 880 (+25) | 0.9× (1.1×) |
| `a // b` entre duas colunas `int64` | 635 (+27) | 851 (+25) | 0.7× (1.1×) | 749 (+28) | 880 (+25) | 0.9× (1.1×) |
| `a % 7` de uma coluna `int64` | 635 (+27) | 851 (+25) | 0.7× (1.1×) | 750 (+27) | 880 (+25) | 0.9× (1.1×) |
| `a // 7` de uma coluna `int64` | 635 (+27) | 851 (+25) | 0.7× (1.1×) | 752 (+28) | 880 (+25) | 0.9× (1.1×) |
| `a < b` entre duas colunas `int64` | 610 (+1) | 827 (+1) | 0.7× (-) | 738 (+17) | 855 (+0) | 0.9× (>17×) |
| `a < b` entre duas colunas `float64` | 610 (+1) | 827 (+1) | 0.7× (-) | 740 (+18) | 855 (+0) | 0.9× (>18×) |
| `a < b` entre duas colunas de data e hora | 610 (+1) | 827 (+1) | 0.7× (-) | 736 (+17) | 855 (+0) | 0.9× (>17×) |
| `a == b` entre duas colunas de texto | 609 (+1) | 826 (+1) | 0.7× (-) | 720 (+1) | 854 (+0) | 0.8× (-) |
| `abs(a - b) <= 30` entre duas colunas `int64` | 610 (+1) | 876 (+49) | 0.7× (0.0×) | 741 (+17) | 905 (+50) | 0.8× (0.3×) |
| `min_horizontal` de duas colunas `int64` | 635 (+27) | 851 (+25) | 0.7× (1.1×) | 749 (+28) | 879 (+25) | 0.9× (1.1×) |
| `(a - b).dt.total_days` entre duas colunas de data e hora | 635 (+27) | 875 (+49) | 0.7× (0.5×) | 752 (+28) | 904 (+49) | 0.8× (0.6×) |

Com o resultado pronto, em MB:

| Operação | Tabulean, 1 thread | polars, 1 thread | razão | Tabulean, 16 threads | polars, 16 threads | razão |
|---|---:|---:|---:|---:|---:|---:|
| Ler 10 colunas de Parquet (da memória) | 853 (+245) | 1097 (+272) | 0.8× (0.9×) | 971 (+250) | 1137 (+274) | 0.9× (0.9×) |

<!-- fim -->

## Como é medido

```bash
lake build api-bench
python -I scripts/bench.py run PASTA --dados h2o --memoria --saida docs/desempenho-memoria.md
python -I scripts/bench.py run taxi_2023_01_snappy.parquet --memoria --conjunto rapido --rodadas 3
python -I scripts/bench.py run --dados calibra --memoria
```

As opções são as mesmas da medição de tempo, e as duas nunca rodam juntas. Com o polars só em eager, tudo levava cerca de 18 minutos; com os três modos, leva mais, e não foi medido. Eram: H2O 4, SF1 1 e meio, SF10 8, Parquet 1 e táxi 4 e meio.

- **Um processo por consulta.** Ele carrega os dados e espera. Outro processo, que mede, lê a memória de antes, manda fazer a consulta uma vez e lê a memória sem pausa até o resultado ficar pronto. Entradas e resultado continuam vivos até o fim.
- **O que conta é a memória residente** (`WorkingSetSize` no Windows, `VmRSS` no Linux), dos dois lados. A memória reservada e nunca escrita não entra. O próprio programa entra: cerca de 38 MB no Tabulean e 49 no polars.
- **O pico** é o do sistema operacional quando a consulta passa do pico da carga. Quando não passa, vale o maior valor lido, e um pico muito curto pode escapar.
- **O alocador devolve a memória solta na hora** (`MIMALLOC_PURGE_DELAY=0` nos dois lados). Sem isso, a consulta reaproveita o lixo da carga, e o gasto dela some.
- **O resultado confere** com o do polars: linhas e soma de uma coluna.
- **Linux:** o código existe, mas não foi testado. Lá o polars usa outro alocador, com um ajuste equivalente.

**Conferência com alocações conhecidas** (`--dados calibra`), três vezes cada, com 1 e 16 threads:

| O que faz | Pico esperado | Tabulean | polars |
|---|---:|---:|---:|
| Fica com 400 MB | +400 | +400 | +402 a +404 |
| Usa 300 MB, solta, e fica com outros 200 | +500 | +500 | +502 a +504 |
| Fica com 400 MB, depois de a carga soltar 600 | +400 | +400 | +400 |
| Usa 20 MB, solta, e fica com outros 10 | +30 | +30 | +32 a +34 |

### Quanto varia, e o que é mudança de verdade

Cinco execuções iguais do conjunto rápido de H2O, SF1 e Parquet. A diferença entre a maior e a menor:

| | Além dos dados | Pico total |
|---|---:|---:|
| Tabulean, 1 thread | até 4 MB | até 1% |
| Tabulean, 16 threads | até 50 MB (em geral, de 2% a 15%; num caso, 27%) | até 3,5% |
| polars, 1 thread | até 3 MB | até 0,5% |
| polars, 16 threads | até 17 MB | até 2% |

Para comparar antes e depois de uma otimização, use `--rodadas 3` ou mais e olhe o que passa dos dados:
- **Com 1 thread**, conta como mudança o que passar de 2% e de 5 MB. É a comparação mais confiável.
- **Com 16 threads**, só o que passar de 15% e de 50 MB.

### Na configuração de fábrica

Com `--alocador padrao`, os dois lados demoram a devolver a memória solta, e o processo ocupa mais. No H2O (conjunto rápido, 16 threads), já com os dados carregados, são 1200 a 2000 MB no Tabulean e 1600 a 2700 no polars, contra 700 a 1230 e 750 a 1440 com a devolução imediata. É o que se vê na prática num processo curto, mas não separa o gasto da consulta do lixo da carga.
