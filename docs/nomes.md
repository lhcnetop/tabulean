# Nomes para a lib

> **Atualização (13/dez/2026):** o nome escolhido é **Tabulean** (*tabular* + Lean). O repositório, publicado primeiro como `narvalean`, agora é `lhcnetop/tabulean`. O namespace do código e o pacote Lake, antes `Frame`/`frame`, passaram a `Tabulean`/`tabulean`. O texto abaixo é o levantamento original, anterior à escolha.

Verificação rápida feita em 10/dez/2026 com a busca de repositórios do GitHub (`gh api search/repositories`). Não é uma busca de marca registrada. Antes de publicar, convém checar também o Reservoir (Lean), o PyPI e o crates.io.

| Nome | Ideia | Conflitos encontrados |
|---|---|---|
| **Fram** ⭐ | O *Fram* foi o navio polar de Nansen e Amundsen, cujo casco era feito para resistir à pressão do gelo. É um aceno ao polars (urso-polar) e à segurança: o casco resiste, as provas garantem. É também "frame" sem o "e": o namespace atual `Frame` vira `Fram` com uma letra a menos. | Não há projeto de dados conhecido com esse nome. A palavra aparece como prefixo de "framework" na busca, mas não há colisão de nome exato relevante. |
| **Narval** | Narval (narwhal), outro animal polar: a família polars/pandas fica completa e é inconfundível. Pronuncia-se igual em PT/EN/ES. | 170 repositórios, nenhum relevante (o maior tem 18★). |
| **Lince** | Lince (*lynx*) tem a "visão aguçada" de quem enxerga dentro dos dados. Curto e fácil em português. | Há o LinceBI (42★) e um editor "Lince" (35★), ambos pequenos. Lean já usa o nome "Lake", o que pode causar confusão com "Lin…". |
| **Skua** | Ave antártica: curta, polar e rara como nome de software. | Bots e jogos com poucas estrelas (~100★). Pronúncia menos óbvia ("skiúa"). |
| **Krill** | Polar, pequeno e "come dados" em grande volume. | Conflitos reais: NLnetLabs/krill (RPKI, 374★, Rust) e p-e-w/krill (798★). |
| **Quadro** | Em português, "quadro" é ao mesmo tempo *frame* e *tabela*. | O nome confunde com o Quarto (Posit, documentos científicos), e é grande o risco de leitura errada. |
| **Teorema** | Explicita o diferencial (provas sobre dados). | É genérico demais e difícil de buscar. |

**Favorito: Fram.** É curto, pronunciável em qualquer língua e conversa com o polars sem copiá-lo. Tem uma história que serve de slogan ("built to withstand the ice": dados corrompidos viram erro tratado, pipelines vêm com prova). A troca de nome no código também é mínima (`Frame` → `Fram`). Se a busca por marca acusar conflito, a segunda opção é **Narval**.
