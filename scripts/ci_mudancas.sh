#!/usr/bin/env bash
# CI: diz o que este PR (ou push na main) obriga a conferir, comparando com o commit anterior.
#   codigo=true  mudou algo além de documentação: roda tudo
#   readme=true  mudou um bloco de código do README: roda só o projeto de exemplo que o segue
# Documentação: arquivos .md, imagens em docs/ e LICENSE. Qualquer outro arquivo conta como código, e também tudo em
# contratos/: é a referência que `scripts/Contratos.lean` confere, e mudá-la sem conferir seria burlar a guarda.
set -euo pipefail
codigo=false readme=false
blocos() { git show "$1:README.md" 2>/dev/null | awk '/^ *```/ {d = !d; print; next} d' || true; }
if [ "${1:-}" = tudo ]; then codigo=true
else
  # num PR, o commit é o merge com a main; na main, o squash. Nos dois, HEAD^1 é a main anterior
  arquivos=$(git diff --no-renames --name-only HEAD^1 HEAD)
  echo "$arquivos" >&2
  if grep -qvE '(^$|\.md$|^docs/.*\.(png|svg)$|^LICENSE$)' <<< "$arquivos"; then codigo=true; fi
  if grep -q '^contratos/' <<< "$arquivos"; then codigo=true; fi
  if [ "$(blocos HEAD^1)" != "$(blocos HEAD)" ]; then readme=true; fi
fi
echo "codigo=$codigo"
echo "readme=$readme"
