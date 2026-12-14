# Publicar uma versão

Escrito para a 0.1.0. Os comandos usam o Git Bash e um clone de `lhcnetop/tabulean`. Tag e release são públicas: só com o OK do usuário.

## 1. Antes

- [ ] Todos os PRs da versão estão na `main`.
- [ ] A medição final está em `docs/desempenho.md`, e os textos que citam tempos concordam com ela: "Known limitations" no `README.md`, "Limits" em `docs/notas-v0.1.md` e "O que falta" em `docs/API-enriquecimento.md`. Os números de hoje juntam a tabela do PR #90 com as medidas dos PRs seguintes.
- [ ] O PR de `docs/v0.1` está na `main`. O último commit dele põe a versão no `lakefile.lean`, a data no `CHANGELOG.md` (confira se é a do dia) e `v0.1.0` no começo rápido do `README.md`. Daí até a tag existir, o README aponta para uma tag que falta: siga logo.

## 2. Conferir a `main`

```bash
git fetch origin
git switch --detach origin/main
grep 'version :=' lakefile.lean        # 0.1.0
grep -m1 '^## ' CHANGELOG.md           # 0.1.0, com a data de hoje
BENCH_DATA=PASTA_DO_TAXI PY=PYTHON bash scripts/check.sh
gh run list -R lhcnetop/tabulean --branch main --limit 1
```

O `check.sh`, sem opções, usa os arquivos reais de táxi e termina com `TUDO OK`. O CI desse commit precisa estar verde.

## 3. Tag

```bash
git tag v0.1.0 origin/main
git push origin v0.1.0
```

A tag é leve, sem nome nem e-mail de quem a criou.

## 4. Conferir pela tag, de outro projeto

```bash
bash scripts/ci_dependencia.sh --publicado
```

Cria um projeto numa pasta vazia com os arquivos do README, sem trocar nada: o Lake baixa a biblioteca do GitHub pela tag. O script compara a saída com a do README e confere que uma coluna errada não compila. Leva o tempo de compilar a biblioteca e termina com `ok: projeto do README`.

Se falhar, não mova a tag: quem já baixou ficaria com outro código. Corrija e publique a 0.1.1.

## 5. Release

```bash
gh release create v0.1.0 -R lhcnetop/tabulean --verify-tag \
  --title "Tabulean 0.1.0" --notes-file docs/notas-v0.1.md
```

Abra a página e confira os links.

## 6. Depois

Num PR novo, abra a seção `## Unreleased` no `CHANGELOG.md`.
