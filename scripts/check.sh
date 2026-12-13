#!/usr/bin/env bash
# Suíte de verificação antes de cada commit: compila tudo, roda os testes e confere a
# leitura contra o pyarrow. Sai com erro na primeira falha.
# Uso (na raiz do repositório): PY=caminho/do/python scripts/check.sh [--rapido]
set -euo pipefail
PY=${PY:-python}
D=${BENCH_DATA:-../bench/data}   # Parquets do NY TLC (não versionados)
T=$(mktemp -d)
B=.lake/build/bin
lake build 2>&1 | grep -E "error|Build completed" | grep -v "^warning"
lake build tabulean-tests mem-check api-tests api-teoremas taxi-read taxi-bench regressoes parquet-copy 2>&1 | grep -E "error|Build completed"
$B/tabulean-tests > $T/ft.txt || { echo "FALHOU: tabulean-tests"; tail $T/ft.txt; exit 1; }
$B/mem-check | tail -1 | grep -q ok || { echo "FALHOU: mem-check"; exit 1; }
$PY -I scripts/gen_taxi.py > /dev/null
# arquivo com a coluna `a` repetida: o leitor tem de recusar, não escolher uma
$PY -I -c "import sys, pyarrow as pa, pyarrow.parquet as pq
pq.write_table(pa.Table.from_arrays([pa.array([1]), pa.array([2])], names=['a', 'a']), sys.argv[1])" $T/dup.parquet
$B/regressoes $T/dup.parquet > $T/reg.txt || { echo "FALHOU: regressoes"; cat $T/reg.txt; exit 1; }
bash scripts/edge_matrix.sh "$PY" "$T" | tee $T/edge.txt | tail -5
grep -q "casos=84 falhas=0" $T/edge.txt || { echo "FALHOU: edge_matrix"; exit 1; }
# parquet_schema% lê testdata/taxi.parquet em tempo de compilação
lake build schema-test 2>&1 | grep -E "error|Build completed"
$B/schema-test | grep -q "ok" || { echo "FALHOU: schema-test"; exit 1; }
$B/api-tests testdata/taxi.parquet testdata/zones.parquet > $T/api.txt 2>/dev/null
$PY -I scripts/api_diff.py $T/api.txt | tee $T/apid.txt | tail -1
grep -q "20/20" $T/apid.txt || { echo "FALHOU: api-tests"; exit 1; }
$B/api-teoremas testdata/taxi.parquet testdata/zones.parquet > /dev/null || { echo "FALHOU: api-teoremas"; exit 1; }
FILES="yellow_tripdata_2023-01 yellow_tripdata_2023-02 taxi_2023q1_snappy"
[ "${1:-}" = "--rapido" ] && FILES="yellow_tripdata_2023-02"
for f in $FILES; do
  $B/taxi-read $D/$f.parquet --reps 1 > $T/a.txt
  grep -q "checksums iguais" $T/a.txt || { echo "FALHOU: pedaços $f"; exit 1; }
  $PY -I scripts/taxi_ref.py $D/$f.parquet --no-time > $T/b.txt
  diff <(grep -E "^rows=|nulls=" $T/a.txt) <(grep -E "^rows=|nulls=" $T/b.txt) > /dev/null || { echo "FALHOU: leitura $f difere do pyarrow"; exit 1; }
  echo "leitura $f: igual ao pyarrow"
done
rm -rf $T
echo "TUDO OK"
