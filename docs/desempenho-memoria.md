# Memória: Tabulean e polars

<!-- As tabelas são geradas por scripts/bench.py; o texto é escrito à mão. -->

Quanto de memória cada consulta de [desempenho.md](desempenho.md), [H2O](desempenho-h2o.md), [TPC-H](desempenho-tpch.md) e [Parquet](desempenho-parquet.md) usa. **Os números são provisórios**: uma execução de cada.

**Cada número do polars é o do modo dele com o menor pico**, escrito ao lado. **O Tabulean só é medido no eager**: o plano, que filtra sem copiar as linhas, pode gastar menos em algumas consultas, e não foi medido aqui. Até 26/12/2026, esta página comparava só com o polars em eager.

**No total, o Tabulean costuma ocupar menos no táxi e no TPC-H, empata no H2O e ocupa mais ao ler e gravar Parquet.** O pico do processo, na mediana das consultas:

| Dados | 1 thread | 16 threads |
|---|---:|---:|
| Viagens de táxi | 0,75× | 0,85× |
| TPC-H, SF1 | 0,81× | 0,94× |
| TPC-H, SF10 | 0,81× | 0,81× |
| H2O | 0,91× | 1,05× |
| Parquet | 1,05× | 1,18× |

A vantagem vem dos dados carregados, que ocupam menos: em SF10, 8,5 GB contra 10,6. Hipótese: o polars guarda 16 bytes por texto além do conteúdo, e o Tabulean, 4. **Além dos dados, a consulta costuma gastar mais que no streaming do polars**, que não guarda as tabelas do meio.

## Onde gastamos mais

São os casos em que a consulta gasta, além dos dados, bem mais que no polars. Os números foram medidos; **as causas são hipóteses**, nenhuma foi testada para a memória.

| Onde | Além dos dados, Tabulean e polars | Hipótese da causa |
|---|---|---|
| TPC-H q1, SF10 | 4,6 GB e 10 a 100 MB | O `filter` do eager copia 98% das linhas. O eager do polars também copia, e gasta 4,3 GB |
| TPC-H `scan_q1` e `scan_q6`, SF10 | 4,6 e 2,5 GB, contra 0,3 a 1,7 e 0,04 a 0,3 GB | O arquivo é lido inteiro antes do filtro; o streaming lê e agrega por partes |
| TPC-H q3 e q4, SF10 | 1,1 a 1,4 GB e 130 a 510 MB | As linhas filtradas são copiadas antes do `join` |
| H2O q9, K=10 mil (quase um grupo por linha) | 2,8 GB e 1,1 GB | A receita é outra: falta `corr` no `agg`, e a correlação sai de seis somas por grupo. São dez milhões de grupos, com uma coluna por soma e as contas do meio |
| H2O q9, K=100 | 450 MB e 20 a 140 MB | As colunas dos produtos, com uma linha por linha da entrada |
| H2O q8 | 380 a 540 MB e 120 a 200 MB | A receita ordena tudo: falta `top_k` por grupo |
| TPC-H q21, SF10 | 3,2 GB e 2,1 a 2,7 GB | `n_unique` por grupo guarda todos os pares de chave e valor |
| TPC-H q18, SF10 | 2,5 GB e 0,9 a 1,0 GB | A tabela de grupos, com 15 milhões de pedidos |
| Ler textos longos | 640 MB e 230 MB, para uma tabela de 220 MB | O texto existe três vezes ao mesmo tempo: nas páginas descomprimidas, por pedaço e na coluna final |
| Gravar textos longos | 450 MB e 250 a 320 MB | O texto é copiado antes de comprimir |
| Ler Parquet com 16 threads | 1,5 a 2 vezes o polars, na tabela de 7 colunas | Cada tarefa tem os seus buffers, e parte não é devolvida: veja abaixo |
| H2O q1 e q4, K=100 | 80 a 140 MB e 10 a 20 MB | Uma coluna a mais por linha, com o número do grupo ou a chave convertida. A razão é alta, mas o valor é pequeno |

**Com 16 threads, sobra memória depois da carga.** Com os mesmos dados, o processo do Tabulean ocupa de 110 a 160 MB a mais que com 1 thread, no táxi, no H2O, em SF1 e em SF10. No polars são de 15 a 30 MB. Hipótese: cada thread guarda páginas do alocador parcialmente usadas.

**Onde gastamos menos:** os `join` do H2O (0,7 a 0,8 vez), a q10 do H2O (0,6 a 0,7) e a q9 do TPC-H (0,3 a 0,7).

## Como ler as tabelas

- Cada número é memória residente, em MB (milhões de bytes): as páginas do processo que estão na memória física.
- `1500 (+400)`: o pico do processo foi de 1500 MB, 400 a mais do que ele ocupava com os dados já carregados. Os 400 são o que a consulta gasta além dos dados: o resultado e o que ela usa no caminho.
- "Razão" é Tabulean ÷ polars, do pico e, entre parênteses, do que passa dos dados. Há um traço quando os dois lados gastam menos de 10 MB.

## H2O, 10 milhões de linhas

<!-- memoria h2o 1e7 -->
**26/12/2026**, Windows 11, 16 processadores lógicos, Lean nightly-2026-12-09, polars 2.2.0; mediana de 1 execução.

| Operação | Tabulean, 1 thread | polars, 1 thread | razão | Tabulean, 16 threads | polars, 16 threads | razão |
|---|---:|---:|---:|---:|---:|---:|
| K=100, q1: `sum` de `v1` por `id1` | 751 (+83) | 829 (+10) streaming | 0.9× (8.3×) | 928 (+88) | 854 (+18) streaming | 1.1× (4.9×) |
| K=100, q2: `sum` de `v1` por `id1` e `id2` | 957 (+289) | 835 (+16) streaming | 1.1× (18.4×) | 1107 (+278) | 964 (+131) streaming | 1.1× (2.1×) |
| K=100, q3: `sum` de `v1` e `mean` de `v3` por `id3` | 795 (+127) | 991 (+172) streaming | 0.8× (0.7×) | 960 (+129) | 1043 (+207) streaming | 0.9× (0.6×) |
| K=100, q4: `mean` de `v1`, `v2` e `v3` por `id4` | 792 (+124) | 829 (+10) streaming | 1.0× (12.5×) | 992 (+135) | 853 (+17) streaming | 1.2× (7.9×) |
| K=100, q5: `sum` de `v1`, `v2` e `v3` por `id6` | 796 (+128) | 857 (+38) streaming | 0.9× (3.4×) | 981 (+140) | 904 (+69) eager | 1.1× (2.0×) |
| K=100, q6: `median` e `std` de `v3` por `id4` e `id5` | 831 (+163) | 964 (+145) lazy | 0.9× (1.1×) | 1003 (+186) | 981 (+147) eager | 1.0× (1.3×) |
| K=100, q7: `max` de `v1` menos `min` de `v2` por `id3` | 795 (+127) | 962 (+143) streaming | 0.8× (0.9×) | 983 (+151) | 1127 (+292) streaming | 0.9× (0.5×) |
| K=100, q8: os dois maiores `v3` de cada `id6` | 1066 (+398) | 959 (+140) eager | 1.1× (2.8×) | 1232 (+399) | 987 (+150) eager | 1.2× (2.7×) |
| K=100, q9: quadrado da correlação de `v1` e `v2` por `id2` e `id4` | 1119 (+450) | 837 (+18) streaming | 1.3× (25.5×) | 1286 (+456) | 977 (+143) streaming | 1.3× (3.2×) |
| K=100, q10: `sum` de `v3` e `len` pelas seis chaves | 1740 (+1072) | 2341 (+1522) eager | 0.7× (0.7×) | 1915 (+1077) | 2537 (+1703) streaming | 0.8× (0.6×) |
| K=10 mil, q1: `sum` de `v1` por `id1` | 907 (+222) | 834 (+15) streaming | 1.1× (14.6×) | 968 (+187) | 925 (+92) streaming | 1.0× (2.0×) |
| K=10 mil, q2: `sum` de `v1` por `id1` e `id2` | 1512 (+827) | 1790 (+971) streaming | 0.8× (0.9×) | 1615 (+829) | 1764 (+930) streaming | 0.9× (0.9×) |
| K=10 mil, q3: `sum` de `v1` e `mean` de `v3` por `id3` | 810 (+125) | 829 (+11) streaming | 1.0× (11.6×) | 947 (+150) | 861 (+28) streaming | 1.1× (5.4×) |
| K=10 mil, q4: `mean` de `v1`, `v2` e `v3` por `id4` | 810 (+126) | 836 (+17) streaming | 1.0× (7.2×) | 941 (+164) | 897 (+63) eager | 1.0× (2.6×) |
| K=10 mil, q5: `sum` de `v1`, `v2` e `v3` por `id6` | 810 (+125) | 829 (+11) streaming | 1.0× (11.9×) | 951 (+166) | 859 (+25) streaming | 1.1× (6.5×) |
| K=10 mil, q6: `median` e `std` de `v3` por `id4` e `id5` | 1515 (+831) | 1743 (+924) lazy | 0.9× (0.9×) | 1631 (+863) | 1561 (+727) eager | 1.0× (1.2×) |
| K=10 mil, q7: `max` de `v1` menos `min` de `v2` por `id3` | 810 (+125) | 829 (+11) streaming | 1.0× (11.5×) | 941 (+157) | 860 (+27) streaming | 1.1× (5.9×) |
| K=10 mil, q8: os dois maiores `v3` de cada `id6` | 1062 (+377) | 943 (+124) eager | 1.1× (3.0×) | 1183 (+395) | 962 (+128) eager | 1.2× (3.1×) |
| K=10 mil, q9: quadrado da correlação de `v1` e `v2` por `id2` e `id4` | 3478 (+2793) | 1944 (+1125) streaming | 1.8× (2.5×) | 3637 (+2858) | 1982 (+1148) streaming | 1.8× (2.5×) |
| K=10 mil, q10: `sum` de `v3` e `len` pelas seis chaves | 1758 (+1073) | 2359 (+1540) eager | 0.7× (0.7×) | 1860 (+1077) | 2540 (+1706) streaming | 0.7× (0.6×) |
| K=100, 5% de nulos, q1: `sum` de `v1` por `id1` | 750 (+82) | 844 (+11) streaming | 0.9× (7.4×) | 932 (+88) | 877 (+22) streaming | 1.1× (4.0×) |
| K=100, 5% de nulos, q2: `sum` de `v1` por `id1` e `id2` | 958 (+290) | 848 (+15) streaming | 1.1× (19.7×) | 1140 (+297) | 981 (+126) streaming | 1.2× (2.4×) |
| K=100, 5% de nulos, q3: `sum` de `v1` e `mean` de `v3` por `id3` | 796 (+128) | 887 (+54) streaming | 0.9× (2.4×) | 985 (+135) | 1159 (+303) streaming | 0.9× (0.4×) |
| K=100, 5% de nulos, q4: `mean` de `v1`, `v2` e `v3` por `id4` | 792 (+125) | 844 (+12) lazy | 0.9× (10.8×) | 979 (+133) | 875 (+19) streaming | 1.1× (7.1×) |
| K=100, 5% de nulos, q5: `sum` de `v1`, `v2` e `v3` por `id6` | 797 (+130) | 866 (+33) streaming | 0.9× (4.0×) | 997 (+153) | 926 (+69) lazy | 1.1× (2.2×) |
| K=100, 5% de nulos, q6: `median` e `std` de `v3` por `id4` e `id5` | 832 (+164) | 1057 (+223) eager | 0.8× (0.7×) | 1029 (+184) | 1083 (+227) lazy | 0.9× (0.8×) |
| K=100, 5% de nulos, q7: `max` de `v1` menos `min` de `v2` por `id3` | 795 (+128) | 882 (+49) streaming | 0.9× (2.6×) | 988 (+153) | 1052 (+195) streaming | 0.9× (0.8×) |
| K=100, 5% de nulos, q8: os dois maiores `v3` de cada `id6` | 1162 (+495) | 1024 (+191) eager | 1.1× (2.6×) | 1373 (+537) | 1054 (+198) eager | 1.3× (2.7×) |
| K=100, 5% de nulos, q9: quadrado da correlação de `v1` e `v2` por `id2` e `id4` | 1119 (+452) | 853 (+20) streaming | 1.3× (23.1×) | 1300 (+469) | 992 (+136) streaming | 1.3× (3.5×) |
| K=100, 5% de nulos, q10: `sum` de `v3` e `len` pelas seis chaves | 1740 (+1073) | 2374 (+1541) eager | 0.7× (0.7×) | 1900 (+1080) | 2421 (+1563) lazy | 0.8× (0.7×) |
| join, q1: `join` com a tabela pequena, por `id1` | 1226 (+679) | 1596 (+858) streaming | 0.8× (0.8×) | 1345 (+635) | 1629 (+874) streaming | 0.8× (0.7×) |
| join, q2: `join` com a média, por `id2` | 1351 (+804) | 1781 (+1043) streaming | 0.8× (0.8×) | 1463 (+759) | 1812 (+1059) streaming | 0.8× (0.7×) |
| join, q3: `join` à esquerda com a média, por `id2` | 887 (+340) | 1226 (+488) streaming | 0.7× (0.7×) | 1088 (+381) | 1261 (+505) streaming | 0.9× (0.8×) |
| join, q4: `join` com a média, por `id5`, de texto | 1289 (+742) | 1676 (+938) streaming | 0.8× (0.8×) | 1393 (+688) | 1701 (+944) streaming | 0.8× (0.7×) |
| join, q5: `join` com a grande, por `id3` | 2050 (+998) | 2682 (+1262) eager | 0.8× (0.8×) | 2101 (+874) | 2726 (+1282) eager | 0.8× (0.7×) |

<!-- fim -->

## TPC-H, SF1

<!-- memoria tpch sf1 -->
**26/12/2026**, Windows 11, 16 processadores lógicos, Lean nightly-2026-12-09, polars 2.2.0; mediana de 1 execução.

| Operação | Tabulean, 1 thread | polars, 1 thread | razão | Tabulean, 16 threads | polars, 16 threads | razão |
|---|---:|---:|---:|---:|---:|---:|
| q1: resumo de preços por situação | 1371 (+469) | 1126 (+9) streaming | 1.2× (50.8×) | 1532 (+477) | 1236 (+98) streaming | 1.2× (4.9×) |
| q2: fornecedor de menor custo | 903 (+2) | 1121 (+4) eager | 0.8× (-) | 1063 (+2) | 1135 (+5) streaming | 0.9× (-) |
| q3: pedidos de maior valor a entregar | 1044 (+142) | 1220 (+103) streaming | 0.9× (1.4×) | 1187 (+121) | 1266 (+128) streaming | 0.9× (0.9×) |
| q4: pedidos por prioridade, com atraso | 1009 (+108) | 1135 (+18) streaming | 0.9× (6.0×) | 1165 (+101) | 1169 (+38) streaming | 1.0× (2.7×) |
| q5: receita por país, na Ásia | 941 (+40) | 1136 (+19) streaming | 0.8× (2.0×) | 1114 (+48) | 1156 (+27) streaming | 1.0× (1.8×) |
| q6: receita com desconto | 904 (+3) | 1119 (+2) streaming | 0.8× (-) | 1081 (+8) | 1139 (+2) streaming | 0.9× (-) |
| q7: volume entre dois países | 988 (+87) | 1202 (+85) streaming | 0.8× (1.0×) | 1128 (+80) | 1226 (+96) streaming | 0.9× (0.8×) |
| q8: participação no mercado | 914 (+12) | 1135 (+17) eager | 0.8× (0.7×) | 1091 (+14) | 1150 (+20) eager | 0.9× (0.7×) |
| q9: lucro por país e ano | 940 (+39) | 1170 (+53) streaming | 0.8× (0.7×) | 1091 (+32) | 1229 (+91) streaming | 0.9× (0.3×) |
| q10: clientes com mais devoluções | 960 (+58) | 1156 (+40) streaming | 0.8× (1.5×) | 1109 (+54) | 1215 (+86) streaming | 0.9× (0.6×) |
| q11: peças de maior valor em estoque | 905 (+3) | 1124 (+7) eager | 0.8× (-) | 1059 (+4) | 1134 (+4) streaming | 0.9× (-) |
| q12: pedidos por modo de envio | 904 (+2) | 1124 (+6) eager | 0.8× (-) | 1077 (+13) | 1138 (+9) streaming | 0.9× (1.5×) |
| q14: efeito de promoções | 908 (+7) | 1126 (+9) eager | 0.8× (-) | 1062 (+12) | 1152 (+14) streaming | 0.9× (0.8×) |
| q15: maior fornecedor | 911 (+10) | 1124 (+7) streaming | 0.8× (1.4×) | 1072 (+15) | 1150 (+12) streaming | 0.9× (1.2×) |
| q17: receita de pedidos pequenos | 902 (+0) | 1119 (+3) eager | 0.8× (-) | 1060 (+1) | 1135 (+5) eager | 0.9× (-) |
| q18: clientes de pedidos grandes | 1170 (+268) | 1233 (+117) streaming | 0.9× (2.3×) | 1317 (+262) | 1245 (+115) lazy | 1.1× (2.3×) |
| q19: receita com muitas condições | 924 (+22) | 1123 (+6) streaming | 0.8× (3.7×) | 1080 (+24) | 1143 (+5) streaming | 0.9× (5.1×) |
| q20: possíveis promoções | 976 (+74) | 1183 (+67) streaming | 0.8× (1.1×) | 1140 (+63) | 1227 (+97) streaming | 0.9× (0.7×) |
| q21: fornecedores que atrasaram | 1245 (+343) | 1324 (+207) lazy | 0.9× (1.7×) | 1408 (+332) | 1432 (+303) streaming | 1.0× (1.1×) |
| q22: clientes sem pedidos | 909 (+8) | 1124 (+7) eager | 0.8× (-) | 1071 (+0) | 1135 (+5) streaming | 0.9× (-) |
| scan_q1: a q1 a partir do arquivo de `lineitem` | 727 (+468) | 1614 (+287) streaming | 0.5× (1.6×) | 909 (+493) | 1634 (+293) streaming | 0.6× (1.7×) |
| scan_q6: a q6 a partir do arquivo de `lineitem` | 500 (+241) | 1366 (+38) lazy | 0.4× (6.3×) | 646 (+225) | 1449 (+108) streaming | 0.4× (2.1×) |

<!-- fim -->

## TPC-H, SF10

<!-- memoria tpch sf10 -->
**26/12/2026**, Windows 11, 16 processadores lógicos, Lean nightly-2026-12-09, polars 2.2.0; mediana de 1 execução.

| Operação | Tabulean, 1 thread | polars, 1 thread | razão | Tabulean, 16 threads | polars, 16 threads | razão |
|---|---:|---:|---:|---:|---:|---:|
| q1: resumo de preços por situação | 13086 (+4620) | 10636 (+9) streaming | 1.2× (491.9×) | 13236 (+4621) | 10746 (+100) streaming | 1.2× (46.2×) |
| q2: fornecedor de menor custo | 8483 (+17) | 10636 (+10) eager | 0.8× (1.7×) | 8634 (+13) | 10663 (+18) streaming | 0.8× (0.7×) |
| q3: pedidos de maior valor a entregar | 9837 (+1371) | 10986 (+359) streaming | 0.9× (3.8×) | 9984 (+1360) | 11158 (+512) streaming | 0.9× (2.7×) |
| q4: pedidos por prioridade, com atraso | 9545 (+1079) | 10758 (+132) streaming | 0.9× (8.2×) | 9711 (+1124) | 10786 (+139) streaming | 0.9× (8.1×) |
| q5: receita por país, na Ásia | 8821 (+355) | 10732 (+106) streaming | 0.8× (3.4×) | 8954 (+358) | 10806 (+160) lazy | 0.8× (2.2×) |
| q6: receita com desconto | 8511 (+45) | 10628 (+2) streaming | 0.8× (23.0×) | 8619 (+14) | 10649 (+3) streaming | 0.8× (4.6×) |
| q7: volume entre dois países | 9312 (+845) | 11076 (+449) streaming | 0.8× (1.9×) | 9439 (+844) | 11218 (+572) streaming | 0.8× (1.5×) |
| q8: participação no mercado | 8601 (+135) | 10769 (+142) eager | 0.8× (0.9×) | 8718 (+135) | 10807 (+161) eager | 0.8× (0.8×) |
| q9: lucro por país e ano | 8830 (+364) | 11120 (+493) streaming | 0.8× (0.7×) | 8918 (+299) | 11186 (+540) streaming | 0.8× (0.6×) |
| q10: clientes com mais devoluções | 9048 (+582) | 10820 (+194) streaming | 0.8× (3.0×) | 9246 (+615) | 10940 (+295) streaming | 0.8× (2.1×) |
| q11: peças de maior valor em estoque | 8504 (+38) | 10651 (+24) streaming | 0.8× (1.6×) | 8628 (+27) | 10673 (+28) streaming | 0.8× (1.0×) |
| q12: pedidos por modo de envio | 8497 (+31) | 10658 (+32) eager | 0.8× (1.0×) | 8637 (+17) | 10685 (+39) streaming | 0.8× (0.4×) |
| q14: efeito de promoções | 8534 (+68) | 10690 (+63) lazy | 0.8× (1.1×) | 8647 (+63) | 10737 (+92) lazy | 0.8× (0.7×) |
| q15: maior fornecedor | 8590 (+124) | 10649 (+22) streaming | 0.8× (5.5×) | 8730 (+108) | 10718 (+72) streaming | 0.8× (1.5×) |
| q17: receita de pedidos pequenos | 8469 (+3) | 10632 (+6) lazy | 0.8× (-) | 8623 (+9) | 10656 (+10) lazy | 0.8× (-) |
| q18: clientes de pedidos grandes | 10996 (+2530) | 11562 (+936) streaming | 1.0× (2.7×) | 11057 (+2458) | 11652 (+1006) streaming | 0.9× (2.4×) |
| q19: receita com muitas condições | 8698 (+231) | 10642 (+16) streaming | 0.8× (14.5×) | 8785 (+167) | 10659 (+13) streaming | 0.8× (12.9×) |
| q20: possíveis promoções | 9148 (+682) | 11245 (+619) streaming | 0.8× (1.1×) | 9287 (+709) | 11281 (+635) streaming | 0.8× (1.1×) |
| q21: fornecedores que atrasaram | 11690 (+3224) | 12691 (+2064) eager | 0.9× (1.6×) | 11799 (+3169) | 13380 (+2734) streaming | 0.9× (1.2×) |
| q22: clientes sem pedidos | 8561 (+95) | 10657 (+31) streaming | 0.8× (3.1×) | 8686 (+108) | 10678 (+32) streaming | 0.8× (3.4×) |
| scan_q1: a q1 a partir do arquivo de `lineitem` | 6866 (+4620) | 13107 (+294) streaming | 0.5× (15.7×) | 7028 (+4626) | 14537 (+1705) streaming | 0.5× (2.7×) |
| scan_q6: a q6 a partir do arquivo de `lineitem` | 4685 (+2440) | 12851 (+39) streaming | 0.4× (62.5×) | 4983 (+2580) | 13126 (+294) streaming | 0.4× (8.8×) |

<!-- fim -->

## Ler e gravar Parquet

<!-- memoria parquet - -->
**26/12/2026**, Windows 11, 16 processadores lógicos, Lean nightly-2026-12-09, polars 2.2.0; mediana de 1 execução.

| Operação | Tabulean, 1 thread | polars, 1 thread | razão | Tabulean, 16 threads | polars, 16 threads | razão |
|---|---:|---:|---:|---:|---:|---:|
| Ler: 3 milhões de linhas e 7 colunas, Snappy | 460 (+318) | 438 (+285) eager | 1.0× (1.1×) | 640 (+498) | 449 (+296) streaming | 1.4× (1.7×) |
| Ler: a mesma tabela, ZSTD | 445 (+320) | 421 (+286) eager | 1.1× (1.1×) | 627 (+503) | 434 (+299) streaming | 1.4× (1.7×) |
| Ler: a mesma tabela, GZIP | 441 (+318) | 420 (+286) eager | 1.0× (1.1×) | 625 (+502) | 430 (+295) eager | 1.5× (1.7×) |
| Ler: a mesma tabela, Snappy, sem dicionário | 556 (+397) | 452 (+282) eager | 1.2× (1.4×) | 717 (+558) | 460 (+289) eager | 1.6× (1.9×) |
| Ler: a mesma tabela, Snappy, 300 grupos de linhas | 541 (+371) | 487 (+305) eager | 1.1× (1.2×) | 649 (+479) | 497 (+316) eager | 1.3× (1.5×) |
| Ler: 240 colunas e 100 mil linhas, Snappy | 409 (+287) | 413 (+280) eager | 1.0× (1.0×) | 540 (+417) | 468 (+335) eager | 1.2× (1.2×) |
| Ler: 200 mil linhas com textos de 50 a 2000 bytes, Snappy | 742 (+642) | 336 (+225) eager | 2.2× (2.9×) | 746 (+645) | 339 (+227) eager | 2.2× (2.8×) |
| Ler: 3 milhões de linhas e 9 colunas com 90% de nulos, Snappy | 264 (+210) | 348 (+283) eager | 0.8× (0.7×) | 309 (+255) | 361 (+296) eager | 0.9× (0.9×) |
| Gravar: 3 milhões de linhas e 7 colunas, Snappy | 483 (+212) | 554 (+222) eager | 0.9× (1.0×) | 634 (+208) | 607 (+265) eager | 1.0× (0.8×) |
| Gravar: a mesma tabela, ZSTD | 441 (+171) | 503 (+171) eager | 0.9× (1.0×) | 567 (+131) | 567 (+226) lazy | 1.0× (0.6×) |
| Gravar: a mesma tabela, sem compressão | 567 (+297) | 664 (+332) streaming | 0.9× (0.9×) | 733 (+284) | 697 (+355) eager | 1.1× (0.8×) |
| Gravar: a mesma tabela, Snappy, 300 grupos de linhas | 561 (+290) | 551 (+220) lazy | 1.0× (1.3×) | 671 (+259) | 592 (+251) eager | 1.1× (1.0×) |
| Gravar: 240 colunas e 100 mil linhas, Snappy | 517 (+193) | 618 (+288) lazy | 0.8× (0.7×) | 654 (+204) | 664 (+277) streaming | 1.0× (0.7×) |
| Gravar: 200 mil linhas com textos de 50 a 2000 bytes, Snappy | 704 (+446) | 522 (+247) eager | 1.3× (1.8×) | 715 (+452) | 597 (+319) streaming | 1.2× (1.4×) |
| Gravar: 3 milhões de linhas e 9 colunas com 90% de nulos, Snappy | 279 (+34) | 370 (+38) eager | 0.8× (0.9×) | 328 (+61) | 432 (+94) lazy | 0.8× (0.6×) |
| Do arquivo: `filter` de um mês, 300 grupos de linhas em ordem de data | 333 (+162) | 199 (+17) streaming | 1.7× (9.5×) | 369 (+199) | 207 (+25) streaming | 1.8× (8.1×) |
| Do arquivo: `filter` de um mês e `group_by`, 300 grupos de linhas em ordem de data | 259 (+89) | 195 (+13) streaming | 1.3× (6.9×) | 299 (+129) | 208 (+26) streaming | 1.4× (4.9×) |
| Do arquivo: `group_by` de uma chave `int64`: `len`, `sum`, 300 grupos de linhas | 230 (+59) | 193 (+11) streaming | 1.2× (5.6×) | 255 (+85) | 229 (+47) streaming | 1.1× (1.8×) |

Com o resultado pronto, em MB:

| Operação | Tabulean, 1 thread | polars, 1 thread | razão | Tabulean, 16 threads | polars, 16 threads | razão |
|---|---:|---:|---:|---:|---:|---:|
| Ler: 3 milhões de linhas e 7 colunas, Snappy | 374 (+232) | 435 (+282) eager | 0.9× (0.8×) | 537 (+395) | 444 (+291) streaming | 1.2× (1.4×) |
| Ler: a mesma tabela, ZSTD | 355 (+230) | 417 (+282) eager | 0.9× (0.8×) | 519 (+395) | 428 (+292) streaming | 1.2× (1.4×) |
| Ler: a mesma tabela, GZIP | 356 (+232) | 417 (+282) eager | 0.9× (0.8×) | 500 (+377) | 426 (+291) eager | 1.2× (1.3×) |
| Ler: a mesma tabela, Snappy, sem dicionário | 388 (+229) | 452 (+282) eager | 0.9× (0.8×) | 510 (+351) | 460 (+289) eager | 1.1× (1.2×) |
| Ler: a mesma tabela, Snappy, 300 grupos de linhas | 402 (+232) | 486 (+304) eager | 0.8× (0.8×) | 538 (+368) | 497 (+316) eager | 1.1× (1.2×) |
| Ler: 240 colunas e 100 mil linhas, Snappy | 407 (+285) | 413 (+280) eager | 1.0× (1.0×) | 515 (+393) | 468 (+335) eager | 1.1× (1.2×) |
| Ler: 200 mil linhas com textos de 50 a 2000 bytes, Snappy | 320 (+220) | 336 (+225) eager | 1.0× (1.0×) | 325 (+224) | 339 (+227) eager | 1.0× (1.0×) |
| Ler: 3 milhões de linhas e 9 colunas com 90% de nulos, Snappy | 261 (+207) | 345 (+280) eager | 0.8× (0.7×) | 282 (+229) | 350 (+285) eager | 0.8× (0.8×) |

<!-- fim -->

## Viagens de táxi

<!-- memoria taxi - -->
**26/12/2026**, Windows 11, 16 processadores lógicos, Lean nightly-2026-12-09, polars 2.2.0; mediana de 1 execução.

| Operação | Tabulean, 1 thread | polars, 1 thread | razão | Tabulean, 16 threads | polars, 16 threads | razão |
|---|---:|---:|---:|---:|---:|---:|
| Ler 10 colunas de Parquet (da memória) | 874 (+264) | 1101 (+274) lazy | 0.8× (1.0×) | 995 (+273) | 1132 (+276) eager | 0.9× (1.0×) |
| Gravar 10 colunas em Parquet, Snappy (na memória) | 703 (+94) | 953 (+126) eager | 0.7× (0.7×) | 842 (+118) | 1056 (+201) lazy | 0.8× (0.6×) |
| `filter` com duas condições | 655 (+46) | 873 (+47) eager | 0.8× (1.0×) | 768 (+45) | 899 (+44) streaming | 0.9× (1.0×) |
| Do arquivo (na memória): `filter`, 3 das colunas | 690 (+80) | 835 (+8) streaming | 0.8× (9.7×) | 806 (+84) | 879 (+23) lazy | 0.9× (3.7×) |
| Do arquivo (na memória): `group_by` de uma chave `int64`: `len`, `sum`, `mean` | 690 (+80) | 901 (+74) streaming | 0.8× (1.1×) | 804 (+84) | 935 (+80) streaming | 0.9× (1.1×) |
| `filter` com duas condições, depois `len` e `sum` | 626 (+17) | 828 (+2) streaming | 0.8× (10.0×) | 739 (+18) | 857 (+1) streaming | 0.9× (>18×) |
| `filter` em que passam 1% das linhas, depois `len` e `sum` | 610 (+1) | 828 (+1) streaming | 0.7× (-) | 722 (+0) | 856 (+1) lazy | 0.8× (-) |
| `filter` em que passam 99% das linhas, depois `len` e `sum` | 696 (+87) | 829 (+2) streaming | 0.8× (45.5×) | 793 (+69) | 863 (+8) streaming | 0.9× (9.0×) |
| `filter`, depois `mean` de `a / b` | 685 (+76) | 831 (+4) streaming | 0.8× (21.0×) | 778 (+52) | 882 (+25) streaming | 0.9× (2.1×) |
| `filter` em que passam 1% das linhas, depois `select` de 3 colunas, uma calculada | 611 (+2) | 828 (+1) streaming | 0.7× (-) | 725 (+2) | 857 (+1) streaming | 0.8× (-) |
| `filter` em que passam 17% das linhas, depois `select` de 3 colunas, uma calculada | 636 (+27) | 841 (+14) streaming | 0.8× (1.9×) | 757 (+33) | 874 (+18) lazy | 0.9× (1.9×) |
| `filter` em que passam 99% das linhas, depois `select` de 3 colunas, uma calculada | 759 (+150) | 906 (+79) streaming | 0.8× (1.9×) | 850 (+130) | 933 (+77) streaming | 0.9× (1.7×) |
| `filter` em que passam 1% das linhas, `with_columns` e `filter` pela coluna nova | 613 (+4) | 828 (+1) streaming | 0.7× (-) | 726 (+3) | 856 (+1) streaming | 0.8× (-) |
| `filter` em que passam 99% das linhas, `with_columns` e `filter` pela coluna nova | 901 (+292) | 979 (+152) streaming | 0.9× (1.9×) | 990 (+268) | 1094 (+239) streaming | 0.9× (1.1×) |
| `filter` em que passam 99% das linhas, depois `with_columns` | 881 (+272) | 1121 (+294) lazy | 0.8× (0.9×) | 963 (+241) | 1150 (+294) eager | 0.8× (0.8×) |
| `filter`, depois `group_by` de uma chave `int64`: `len`, `sum` | 626 (+17) | 829 (+2) streaming | 0.8× (8.6×) | 739 (+16) | 864 (+8) streaming | 0.9× (2.0×) |
| `filter` em que passam 1% das linhas, depois `group_by` de uma chave `int64`: `len`, `sum` | 611 (+2) | 829 (+1) streaming | 0.7× (-) | 725 (+2) | 857 (+1) streaming | 0.8× (-) |
| `filter` em que passam 99% das linhas, depois `group_by` de uma chave `int64`: `len`, `sum` | 720 (+111) | 832 (+5) streaming | 0.9× (24.0×) | 811 (+91) | 888 (+33) streaming | 0.9× (2.7×) |
| `filter` em que passam 99% das linhas, depois `group_by` de duas chaves `int64`: `len`, `sum` | 893 (+284) | 836 (+10) streaming | 1.1× (28.9×) | 980 (+257) | 932 (+76) streaming | 1.1× (3.4×) |
| `group_by` de uma chave `int64` e os 10 maiores totais | 610 (+1) | 828 (+2) streaming | 0.7× (-) | 722 (+0) | 870 (+14) streaming | 0.8× (0.0×) |
| `with_columns` com uma expressão aritmética | 636 (+27) | 852 (+25) eager | 0.7× (1.1×) | 752 (+32) | 879 (+24) streaming | 0.9× (1.3×) |
| `sum` e `mean` no frame todo | 609 (+0) | 827 (+0) eager | 0.7× (-) | 722 (+0) | 856 (+0) eager | 0.8× (-) |
| `group_by` de uma chave `int64`: `len`, `sum`, `mean` | 610 (+1) | 828 (+1) streaming | 0.7× (-) | 719 (+0) | 871 (+16) streaming | 0.8× (0.0×) |
| `group_by` de uma chave `int64`: `min`, `max` | 610 (+1) | 828 (+1) streaming | 0.7× (-) | 725 (+0) | 871 (+15) streaming | 0.8× (0.0×) |
| `group_by` de duas chaves `int64`: `len`, `sum` | 654 (+45) | 836 (+9) streaming | 0.8× (4.9×) | 759 (+39) | 904 (+48) streaming | 0.8× (0.8×) |
| `group_by` de uma chave de texto: `len`, `sum` | 628 (+19) | 828 (+1) streaming | 0.8× (>19×) | 738 (+13) | 856 (+0) eager | 0.9× (>13×) |
| `group_by` de uma chave `int64`: `n_unique` de outra coluna `int64` | 638 (+29) | 829 (+1) streaming | 0.8× (21.0×) | 747 (+25) | 870 (+15) streaming | 0.9× (1.7×) |
| `group_by` de uma chave `int64`: `quantile(0.9)` de `float64` | 652 (+43) | 849 (+23) eager | 0.8× (1.9×) | 774 (+52) | 881 (+26) lazy | 0.9× (2.1×) |
| `group_by` de uma chave `int64`: `std` de `float64` | 657 (+48) | 828 (+1) streaming | 0.8× (45.5×) | 771 (+49) | 868 (+12) streaming | 0.9× (4.0×) |
| `group_by` de uma chave `int64`: `min`, `max` de texto | 628 (+19) | 828 (+1) streaming | 0.8× (17.0×) | 733 (+13) | 867 (+12) streaming | 0.8× (1.1×) |
| `min` e `max` de texto no frame todo | 610 (+1) | 827 (+0) eager | 0.7× (-) | 720 (+1) | 856 (+0) eager | 0.8× (-) |
| `join` à esquerda com 265 zonas | 651 (+42) | 877 (+50) eager | 0.7× (0.8×) | 762 (+40) | 905 (+50) lazy | 0.8× (0.8×) |
| `join` à esquerda com 265 zonas, com o nome da zona na saída | 678 (+69) | 901 (+74) eager | 0.8× (0.9×) | 775 (+53) | 930 (+74) eager | 0.8× (0.7×) |
| `join` à esquerda por duas chaves `int64`, com uma linha por par de zonas | 652 (+42) | 928 (+101) eager | 0.7× (0.4×) | 762 (+40) | 935 (+78) streaming | 0.8× (0.5×) |
| `join` cruzado com uma tabela de 3 linhas | 1398 (+789) | 1685 (+858) streaming | 0.8× (0.9×) | 1511 (+788) | 1729 (+873) streaming | 0.9× (0.9×) |
| `unique` de duas colunas `int64` | 651 (+41) | 834 (+7) streaming | 0.8× (6.2×) | 760 (+37) | 892 (+37) streaming | 0.9× (1.0×) |
| `value_counts` de uma coluna `int64` | 610 (+1) | 828 (+1) streaming | 0.7× (-) | 722 (+0) | 871 (+15) streaming | 0.8× (0.0×) |
| `sort` decrescente por uma coluna `float64` | 865 (+256) | 1110 (+284) eager | 0.8× (0.9×) | 956 (+233) | 1145 (+289) eager | 0.8× (0.8×) |
| `sort` por uma coluna de texto (3 colunas) | 731 (+122) | 957 (+130) streaming | 0.8× (0.9×) | 843 (+121) | 1003 (+147) eager | 0.8× (0.8×) |
| `filter` por igualdade de texto (3 colunas) | 617 (+8) | 831 (+5) streaming | 0.7× (-) | 725 (+3) | 858 (+3) streaming | 0.8× (-) |
| `concat` do frame com ele mesmo | 1083 (+474) | 827 (+0) eager | 1.3× (>474×) | 1191 (+474) | 856 (+0) eager | 1.4× (>474×) |
| `str.len_chars` | 635 (+26) | 864 (+37) eager | 0.7× (0.7×) | 750 (+28) | 892 (+37) lazy | 0.8× (0.8×) |
| `str.contains` (literal) em texto ASCII | 610 (+1) | 828 (+1) eager | 0.7× (-) | 726 (+6) | 855 (+1) eager | 0.8× (-) |
| `str.to_lowercase` em texto com acentos | 674 (+65) | 876 (+50) lazy | 0.8× (1.3×) | 773 (+51) | 913 (+49) lazy | 0.8× (1.0×) |
| `dt.hour` | 651 (+42) | 855 (+28) lazy | 0.8× (1.5×) | 766 (+41) | 882 (+26) streaming | 0.9× (1.6×) |
| `dt.truncate` de uma hora | 636 (+27) | 852 (+25) eager | 0.7× (1.1×) | 752 (+31) | 880 (+25) streaming | 0.9× (1.2×) |
| `cum_sum().over(...)` por zona | 649 (+40) | 914 (+88) lazy | 0.7× (0.5×) | 758 (+37) | 941 (+85) lazy | 0.8× (0.4×) |
| `shift(1).over(...)` por zona | 663 (+54) | 926 (+99) lazy | 0.7× (0.5×) | 769 (+50) | 949 (+93) lazy | 0.8× (0.5×) |
| `n_unique().over(...)` de uma coluna `int64`, por zona | 650 (+41) | 869 (+43) streaming | 0.7× (1.0×) | 746 (+25) | 907 (+52) lazy | 0.8× (0.5×) |
| `median().over(...)` de uma coluna `float64`, por zona | 652 (+43) | 872 (+46) lazy | 0.7× (0.9×) | 774 (+52) | 901 (+46) lazy | 0.9× (1.1×) |
| `rank` (`min`) de uma coluna `float64` | 709 (+100) | 901 (+74) lazy | 0.8× (1.3×) | 837 (+115) | 953 (+98) eager | 0.9× (1.2×) |
| `rank` (`min`) com `over(...)` por zona | 743 (+134) | 904 (+77) lazy | 0.8× (1.7×) | 858 (+134) | 956 (+100) eager | 0.9× (1.3×) |
| `round` com uma casa decimal | 636 (+27) | 852 (+25) eager | 0.7× (1.1×) | 749 (+30) | 879 (+23) streaming | 0.9× (1.3×) |
| `abs` de `float64` | 636 (+27) | 851 (+25) eager | 0.7× (1.1×) | 752 (+31) | 880 (+25) lazy | 0.9× (1.3×) |
| `clip` de `float64`, com os dois limites | 636 (+27) | 852 (+25) eager | 0.7× (1.1×) | 754 (+32) | 881 (+25) eager | 0.9× (1.3×) |
| `ceil` de `float64` | 636 (+27) | 852 (+25) eager | 0.7× (1.1×) | 753 (+33) | 880 (+25) streaming | 0.9× (1.3×) |
| `filter` com `is_in` de 6 valores `int64` | 676 (+67) | 893 (+66) eager | 0.8× (1.0×) | 753 (+33) | 922 (+67) lazy | 0.8× (0.5×) |
| `min` e `max` de `float32` no frame todo | 609 (+0) | 827 (+0) eager | 0.7× (-) | 722 (+0) | 856 (+1) streaming | 0.8× (-) |
| `top_k` de 1000 linhas por uma coluna `float64` | 612 (+3) | 828 (+1) streaming | 0.7× (-) | 723 (+2) | 858 (+2) streaming | 0.8× (-) |
| `unpivot` de 3 colunas `float64` | 896 (+287) | 1122 (+295) eager | 0.8× (1.0×) | 1008 (+285) | 1151 (+295) eager | 0.9× (1.0×) |
| `join` semi com 6 zonas | 676 (+67) | 895 (+68) eager | 0.8× (1.0×) | 787 (+65) | 926 (+70) streaming | 0.9× (0.9×) |
| `join` semi por texto, com `nulls_equal` | 619 (+10) | 838 (+11) streaming | 0.7× (0.9×) | 733 (+10) | 867 (+12) streaming | 0.8× (0.8×) |
| `str.to_uppercase` em texto ASCII | 669 (+59) | 876 (+49) eager | 0.8× (1.2×) | 793 (+69) | 905 (+50) streaming | 0.9× (1.4×) |
| `str.to_uppercase` em texto com acentos | 674 (+65) | 876 (+49) eager | 0.8× (1.3×) | 773 (+51) | 904 (+49) lazy | 0.9× (1.0×) |
| `str.replace_all` (literal) em texto ASCII | 654 (+45) | 876 (+49) eager | 0.7× (0.9×) | 736 (+17) | 905 (+50) lazy | 0.8× (0.3×) |
| `str.strip_chars` com 2 caracteres | 662 (+53) | 876 (+49) eager | 0.8× (1.1×) | 739 (+17) | 906 (+50) streaming | 0.8× (0.3×) |
| `str.head` em texto com acentos | 657 (+48) | 876 (+49) eager | 0.8× (1.0×) | 734 (+11) | 905 (+49) eager | 0.8× (0.2×) |
| `dt.second` | 651 (+42) | 855 (+28) eager | 0.8× (1.5×) | 763 (+41) | 883 (+27) streaming | 0.9× (1.6×) |
| `dt.ordinal_day` | 651 (+42) | 858 (+31) eager | 0.8× (1.4×) | 762 (+41) | 886 (+31) eager | 0.9× (1.3×) |
| `shift(1)` sem `over` | 634 (+25) | 827 (+0) lazy | 0.8× (>25×) | 749 (+25) | 856 (+0) eager | 0.9× (>25×) |
| `diff` de `int64` sem `over` | 634 (+25) | 852 (+25) lazy | 0.7× (1.0×) | 748 (+25) | 880 (+25) lazy | 0.8× (1.0×) |
| `cum_max` sem `over` | 637 (+28) | 852 (+25) lazy | 0.7× (1.1×) | 750 (+28) | 880 (+25) lazy | 0.9× (1.1×) |
| `forward_fill` sem `over` | 637 (+28) | 829 (+2) streaming | 0.8× (14.2×) | 746 (+28) | 857 (+1) streaming | 0.9× (20.6×) |
| `rolling_sum` com janela de 7 linhas | 636 (+27) | 852 (+25) lazy | 0.7× (1.1×) | 753 (+31) | 880 (+25) lazy | 0.9× (1.2×) |
| `rolling_sum` com janela de 100 linhas | 636 (+27) | 852 (+25) lazy | 0.7× (1.1×) | 754 (+35) | 880 (+25) lazy | 0.9× (1.4×) |
| `rolling_max` com janela de 7 linhas | 636 (+27) | 852 (+25) lazy | 0.7× (1.1×) | 749 (+27) | 880 (+25) eager | 0.9× (1.1×) |
| `rolling_max` com janela de 100 linhas | 636 (+27) | 852 (+25) eager | 0.7× (1.1×) | 747 (+27) | 880 (+25) eager | 0.8× (1.1×) |
| `a - b` entre duas colunas `int64` | 636 (+27) | 852 (+25) eager | 0.7× (1.1×) | 749 (+27) | 880 (+25) streaming | 0.9× (1.1×) |
| `a % b` entre duas colunas `int64` | 636 (+27) | 852 (+25) eager | 0.7× (1.1×) | 750 (+27) | 880 (+24) streaming | 0.9× (1.1×) |
| `a // b` entre duas colunas `int64` | 636 (+27) | 852 (+25) lazy | 0.7× (1.1×) | 751 (+27) | 879 (+23) streaming | 0.9× (1.2×) |
| `a % 7` de uma coluna `int64` | 636 (+27) | 852 (+25) eager | 0.7× (1.1×) | 750 (+28) | 880 (+25) lazy | 0.9× (1.1×) |
| `a // 7` de uma coluna `int64` | 636 (+27) | 852 (+25) lazy | 0.7× (1.1×) | 749 (+28) | 881 (+25) eager | 0.9× (1.1×) |
| `a < b` entre duas colunas `int64` | 609 (+0) | 827 (+1) eager | 0.7× (-) | 720 (+0) | 855 (+0) lazy | 0.8× (-) |
| `a < b` entre duas colunas `float64` | 609 (+0) | 827 (+1) lazy | 0.7× (-) | 722 (+1) | 855 (+0) eager | 0.8× (-) |
| `a < b` entre duas colunas de data e hora | 609 (+0) | 827 (+1) lazy | 0.7× (-) | 721 (+0) | 856 (+0) eager | 0.8× (-) |
| `a == b` entre duas colunas de texto | 610 (+1) | 827 (+1) eager | 0.7× (-) | 721 (+0) | 856 (+0) eager | 0.8× (-) |
| `abs(a - b) <= 30` entre duas colunas `int64` | 611 (+1) | 830 (+3) streaming | 0.7× (-) | 733 (+14) | 876 (+21) streaming | 0.8× (0.7×) |
| `min_horizontal` de duas colunas `int64` | 636 (+27) | 852 (+25) eager | 0.7× (1.1×) | 751 (+28) | 880 (+24) streaming | 0.9× (1.1×) |
| `(a - b).dt.total_days` entre duas colunas de data e hora | 636 (+27) | 854 (+27) streaming | 0.7× (1.0×) | 748 (+28) | 894 (+31) streaming | 0.8× (0.9×) |

Com o resultado pronto, em MB:

| Operação | Tabulean, 1 thread | polars, 1 thread | razão | Tabulean, 16 threads | polars, 16 threads | razão |
|---|---:|---:|---:|---:|---:|---:|
| Ler 10 colunas de Parquet (da memória) | 854 (+243) | 1098 (+272) lazy | 0.8× (0.9×) | 969 (+248) | 1128 (+272) eager | 0.9× (0.9×) |

<!-- fim -->

## Como é medido

```bash
lake build api-bench
python -I scripts/bench.py run PASTA --dados h2o --memoria --saida docs/desempenho-memoria.md
python -I scripts/bench.py run taxi_2023_01_snappy.parquet --memoria --conjunto rapido --rodadas 3
python -I scripts/bench.py run --dados calibra --memoria
```

As opções são as mesmas da medição de tempo, e as duas nunca rodam juntas. Tudo leva cerca de 40 minutos: H2O 7, SF1 3, SF10 16, Parquet 2 e táxi 12.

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
