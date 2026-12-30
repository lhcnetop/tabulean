#!/usr/bin/env bash
# Suíte de verificação antes de cada commit: compila tudo, roda os testes e confere a
# leitura contra o pyarrow. Sai com erro na primeira falha.
# Uso (na raiz do repositório): PY=caminho/do/python scripts/check.sh [--rapido | --sem-taxi | --ci]
#   --rapido    lê um arquivo de táxi em vez de três
#   --sem-taxi  não usa os arquivos de táxi (é o que o CI roda)
#   --ci        --sem-taxi sem rodar o `execucao`, que no CI roda em partes, noutro trabalho
#   --execucao i/k  só compila o `execucao` e roda a parte i de k; não usa Python
# TAXI_ZONES: tabela de zonas em Parquet para o exemplo com os meses reais (sem ela, nomes fictícios)
set -euo pipefail
PY=${PY:-python}
export PYTHONIOENCODING=utf-8
D=${BENCH_DATA:-../bench/data}   # Parquets do NY TLC (não versionados)
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
B=.lake/build/bin
TAXI="testdata/taxi.parquet testdata/zones.parquet"

FILES="yellow_tripdata_2023-01 yellow_tripdata_2023-02 taxi_2023q1_snappy"
case "${1:-}" in
  "") ;;
  --rapido) FILES="yellow_tripdata_2023-02" ;;
  --sem-taxi | --ci) FILES="" ;;
  --execucao) [[ "${2:-}" =~ ^[0-9]+/[0-9]+$ ]] || { echo "uso: $0 --execucao i/k"; exit 2; } ;;
  *) echo "opção desconhecida: $1"; exit 2 ;;
esac

# passo NOME COMANDO...: roda, mostra o tempo e, se falhar, as últimas linhas da saída
passo() {
  local nome=$1 s=$SECONDS; shift
  if "$@" > "$T/log.txt" 2>&1; then echo "ok  $nome ($((SECONDS - s)) s)"
  else echo "FALHOU: $nome"; grep -A20 -E "error|✖" "$T/log.txt" | head -60 || true; tail -40 "$T/log.txt"; exit 1; fi
}

if [ "${1:-}" = --execucao ]; then
  passo "compilar o execucao" lake build execucao
  passo "execucao, parte $2" $B/execucao --parte "$2"
  tail -2 "$T/log.txt"
  echo "TUDO OK ($SECONDS s)"
  exit
fi

# Testes das frentes: entram quando o arquivo existe (`Tests/X.lean`, com um `lean_exe` de raiz
# `Tests.X`). Recebem os dois Parquets de `testdata` e falham com código de saída diferente de 0.
EXTRAS=""
for t in Interfaces Texts Execucao Concat ParquetSeletivo MissingCases IdaEVolta; do
  [ -f "Tests/$t.lean" ] || continue
  exe=$(tr -d '\r' < lakefile.lean | sed -nE "/^lean_exe/{s/^lean_exe «?([^ »]+).*/\1/;h}; /root := \`Tests\.$t\$/{x;p}")
  [ -n "$exe" ] || { echo "FALHOU: Tests/$t.lean existe, mas lakefile.lean não tem o executável"; exit 1; }
  EXTRAS="$EXTRAS $exe"
done

# `parquet_schema%` lê testdata/taxi.parquet em tempo de compilação: os dados vêm primeiro
passo "dados de teste" "$PY" -I scripts/gen_taxi.py
[ -f testdata/dict_snappy_v2_rg.parquet ] || passo "fixtures" "$PY" -I scripts/gen_fixtures.py testdata
passo "compilar a biblioteca" lake build
passo "axiomas e construções proibidas" lake env lean scripts/Axiomas.lean
# `read_write_all` vale para todo tipo: axiomas e enunciados conferidos com scripts/ida-e-volta.txt
passo "guarda da ida e volta do Parquet" lake env lean scripts/IdaEVolta.lean
# estruturas, definições e enunciados públicos: conferidos com contratos/
passo "guarda dos contratos" lake env lean scripts/Contratos.lean
passo "inventário dos usos de tarefas" lake env lean scripts/Tarefas.lean
passo "compilar os testes" lake build tabulean-tests mem-check api-tests api-teoremas taxi-read taxi-bench \
  regressoes parquet-copy schema-test taxi-example api-bench gpu-custo tabulean-engine $EXTRAS

passo "tabulean-tests" $B/tabulean-tests
passo "mem-check" $B/mem-check
# arquivo com a coluna `a` repetida: o leitor tem de recusar, não escolher uma
"$PY" -I -c "import sys, pyarrow as pa, pyarrow.parquet as pq
pq.write_table(pa.Table.from_arrays([pa.array([1]), pa.array([2])], names=['a', 'a']), sys.argv[1])" "$T/dup.parquet"
passo "regressoes" $B/regressoes "$T/dup.parquet"
passo "edge_matrix" "$PY" -I scripts/edge_matrix.py "$T"
grep -q "casos=84 falhas=0" "$T/log.txt" || { echo "FALHOU: edge_matrix"; cat "$T/log.txt"; exit 1; }
passo "schema-test" $B/schema-test
$B/api-tests $TAXI > "$T/api.txt" 2> "$T/err.txt" || { echo "FALHOU: api-tests"; tail "$T/err.txt"; exit 1; }
passo "API contra polars" "$PY" -I scripts/api_diff.py "$T/api.txt"
grep -q "20/20" "$T/log.txt" || { echo "FALHOU: api-tests"; cat "$T/log.txt"; exit 1; }
passo "api-teoremas" $B/api-teoremas $TAXI
for exe in $EXTRAS; do
  if [ "${1:-}" = --ci ] && [ "$exe" = execucao ]; then echo "--  execucao: roda em partes, noutro trabalho"; continue; fi
  passo "$exe" $B/$exe $TAXI
done
# leitura seletiva: linhas, blocos pulados e arquivos com os bytes dispensáveis destruídos
passo "leitura seletiva contra pyarrow" "$PY" -I Tests/parquet_seletivo.py $B/parquet-seletivo "$T/seletivo"
grep -qE "^consultas=[1-9][0-9]* .* falhas=0" "$T/log.txt" || { echo "FALHOU: leitura seletiva"; tail "$T/log.txt"; exit 1; }
passo "encodings contra pyarrow" "$PY" -I Tests/parquet_encodings.py $B/parquet-copy "$T/encodings"
# o executável do pacote Python: cada operação contra o polars. Com `import Lean` ele passaria de 100 MB
passo "motor contra polars" "$PY" -I Tests/engine_diff.py $B/tabulean-engine
[ "$(wc -c < "$(ls $B/tabulean-engine $B/tabulean-engine.exe 2>/dev/null | head -1)")" -lt 40000000 ] \
  || { echo "FALHOU: o tabulean-engine passou de 40 MB; algum módulo importa o compilador"; exit 1; }

# o pacote Python: o mesmo código no polars e no tabulean, e os erros, arquivos e conversões
passo "pacote Python contra polars" "$PY" -I -B python/tests/test_polars.py
passo "pacote Python" "$PY" -I -B python/tests/test_package.py
passo "pacote Python, tabelas na memória" "$PY" -I -B python/tests/test_memory.py
passo "pacote Python, casos esquecidos" "$PY" -I -B python/tests/test_cases.py

# Examples/Taxi.lean: dados sintéticos sempre; os meses reais quando há arquivos de táxi
exemplo() { # NOME ZONAS MÊS...
  local nome=$1 zonas=$2; shift 2
  passo "exemplo de táxi, $nome" $B/taxi-example "$T/resumo.parquet" "$zonas" "$@"
  passo "exemplo de táxi contra polars, $nome" "$PY" -I scripts/taxi_example.py check "$T/resumo.parquet" "$zonas" "$@"
}
passo "dados do exemplo" "$PY" -I scripts/taxi_example.py gen "$T/ex"
exemplo "dados sintéticos" "$T/ex/zones.parquet" "$T/ex/month1.parquet" "$T/ex/month2.parquet"
if $B/taxi-example "$T/nao.parquet" "$T/ex/zones_repeated.parquet" "$T/ex/month1.parquet" > "$T/log.txt" 2>&1 \
  || ! grep -q "repeats a LocationID" "$T/log.txt"; then
  echo "FALHOU: o exemplo de táxi aceitou zonas repetidas"; cat "$T/log.txt"; exit 1
fi
Y=$D/yellow_tripdata_2023
case "${1:-}" in
  --sem-taxi | --ci) ;;
  --rapido) exemplo "2 meses reais" "${TAXI_ZONES:-$T/ex/zones_265.parquet}" $Y-01.parquet $Y-02.parquet ;;
  *) exemplo "3 meses reais" "${TAXI_ZONES:-$T/ex/zones_265.parquet}" $Y-01.parquet $Y-02.parquet $Y-03.parquet ;;
esac

for f in $FILES; do
  $B/taxi-read "$D/$f.parquet" --reps 1 > "$T/a.txt"
  grep -q "checksums iguais" "$T/a.txt" || { echo "FALHOU: pedaços $f"; exit 1; }
  "$PY" -I scripts/taxi_ref.py "$D/$f.parquet" --no-time > "$T/b.txt"
  diff <(grep -E "^rows=|nulls=" "$T/a.txt" | tr -d '\r') <(grep -E "^rows=|nulls=" "$T/b.txt" | tr -d '\r') > /dev/null \
    || { echo "FALHOU: leitura $f difere do pyarrow"; exit 1; }
  echo "ok  leitura $f igual ao pyarrow"
done
echo "TUDO OK ($SECONDS s)"
