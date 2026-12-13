#!/usr/bin/env bash
# CI: instala o elan numa versão fixa, conferida por hash, e a toolchain de `lean-toolchain`.
set -euo pipefail
d=$(mktemp -d)
curl -sSfL --retry 3 -o "$d/elan.tar.gz" \
  "https://github.com/leanprover/elan/releases/download/$ELAN_VERSION/elan-x86_64-unknown-linux-gnu.tar.gz"
echo "$ELAN_SHA256  $d/elan.tar.gz" | sha256sum -c -
tar -xzf "$d/elan.tar.gz" -C "$d"
"$d/elan-init" -y --default-toolchain none
echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
"$HOME/.elan/bin/lake" --version
