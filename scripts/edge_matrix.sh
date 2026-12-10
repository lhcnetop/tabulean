#!/bin/bash
# Matriz de casos de borda do escritor: gera (gen_edge.py), copia com parquet-copy em várias
# opções e confere com pyarrow/polars/duckdb (check_written.py).  uso: edge_matrix.sh PY PASTA
PY=$1; D=$2; export PYTHONIOENCODING=utf-8
cd "$(dirname "$0")/.."
$PY -I scripts/gen_edge.py $D/edge > /dev/null
fails=0; total=0
for n in 0 1 7 8 9 1000 200003; do $PY -I scripts/taxi_ref.py $D/edge/edge_$n.parquet --no-time > $D/edge/ref_$n.txt; done
for f in testdata/*.parquet; do b=$(basename $f .parquet); cp $f $D/edge/fx_$b.parquet; $PY -I scripts/taxi_ref.py $f --no-time > $D/edge/ref_fx_$b.txt; done
for v in "" "--v2" "--plain" "--codec 0 --v2" "--rg 1000 --page 64" "--dict-bytes 64 --page 8"; do
  tag=$(echo "x$v" | tr -d ' -')
  for src in $D/edge/edge_*.parquet $D/edge/fx_*.parquet; do
    b=$(basename $src .parquet); ref=$D/edge/ref_${b#edge_}.txt; o=$D/edge/out_${b}_$tag.parquet
    total=$((total+1))
    .lake/build/bin/parquet-copy $src $o $v > $D/edge/log.txt 2>&1 || { echo "LEAN FALHOU $b [$v]"; cat $D/edge/log.txt; fails=$((fails+1)); continue; }
    r=$($PY -I scripts/check_written.py $o $ref 2>&1 | head -4)
    echo "$r" | grep -q "DIFEREM\|ERRO\|ERRADAS\|Traceback" && { echo "LEITOR FALHOU $b [$v]"; echo "$r"; fails=$((fails+1)); }
  done
done
echo "casos=$total falhas=$fails"
