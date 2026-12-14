#!/usr/bin/env bash
# Segue o "Getting started" do README numa pasta vazia: copia os blocos `toml`, `lean` e `text`
# de lá, trocando só o endereço do GitHub por este commit, e compara a saída com a prometida.
# Com `--publicado`, não troca nada: baixa do GitHub a versão que o README manda usar.
set -euo pipefail
R=$(git rev-parse --show-toplevel)
P=$(mktemp -d); trap 'rm -rf "$P"' EXIT
# bloco LINGUAGEM: o conteúdo do bloco de código recuado (dentro da lista) nessa linguagem
bloco() { tr -d '\r' < "$R/README.md" | awk -v l="   \`\`\`$1" '$0 == "   ```" {d=0} d {print substr($0, 4)} $0 == l {d=1}'; }
cp "$R/lean-toolchain" "$P/"
bloco toml > "$P/lakefile.toml"
case "${1:-}" in
  --publicado) ;;
  "") sed -i -e "s#https://github.com/lhcnetop/tabulean#file://$R#" -e "s#^rev = \".*\"#rev = \"$(git rev-parse HEAD)\"#" "$P/lakefile.toml" ;;
  *) echo "opção desconhecida: $1"; exit 2 ;;
esac
bloco lean > "$P/Main.lean"
bloco text > "$P/esperado.txt"
[ -s "$P/lakefile.toml" ] && [ -s "$P/Main.lean" ] && [ -s "$P/esperado.txt" ] || { echo "FALHOU: blocos do README não encontrados"; exit 1; }
cd "$P"
lake exe trips | tee saida.txt
[[ "$(cat saida.txt)" == *"$(cat esperado.txt)"* ]] || { echo "FALHOU: a saída não contém a tabela do README"; exit 1; }
# erro de digitação no nome da coluna tem de ser erro de compilação
sed 's/col "fare" >/col "fair" >/' Main.lean > Errado.lean
if lake env lean Errado.lean > erro.txt 2>&1; then echo "FALHOU: coluna inexistente compilou"; exit 1; fi
grep 'Você quis dizer "fare"' erro.txt
echo "ok: projeto do README"
