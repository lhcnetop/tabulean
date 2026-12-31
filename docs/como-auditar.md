# Como auditar

O Tabulean promete que cada operação dá as linhas que a sua definição diz. As provas são conferidas pelo Lean. O que uma pessoa precisa conferir é outra coisa: **se o que foi provado é o que se queria**. Para isso não é preciso ler nenhuma prova, só a pasta [contratos/](../contratos/README.md).

## Por onde começar

1. [Nível 4, coluna](../contratos/4-coluna.md). É o centro: como os dados ficam na memória e o que é "o valor da linha `i`". Traz a tabela dos tipos.
2. [Nível 5, tabela](../contratos/5-tabela.md). Define `toRows`, as linhas de um frame. Quase todo enunciado dos níveis de cima é sobre ela.
3. [Nível 7, operações](../contratos/7-operacoes.md). `filter`, `join`, `group_by`, `sort`: o que cada um dá, em listas de linhas.
4. [Porta do Parquet](../contratos/porta-parquet.md). Gravar e ler de volta dá as mesmas linhas, e o que se supõe para isso.

Os outros se leem quando for preciso. O nível 6 (expressões) é o mais longo, porque tem um enunciado por função: serve de consulta.

## O que cada nível promete

| Nível | Promete |
|---|---|
| [1. Bytes](../contratos/1-bytes.md) | Ler o que se escreveu dá o que se escreveu, sem mexer no resto. |
| [2. Buffers](../contratos/2-buffers.md) | O mesmo para `n` números, `n` bits ou `n` textos. |
| [3. Tipos](../contratos/3-tipos.md) | Cada tipo cabe numa forma de memória, e guardar um valor não o muda. |
| [4. Coluna](../contratos/4-coluna.md) | Uma coluna são `n` valores, cada um presente ou nulo. |
| [5. Tabela](../contratos/5-tabela.md) | Um frame é uma lista de linhas, com nomes e tipos conhecidos ao compilar. |
| [6. Expressões](../contratos/6-expressoes.md) | Calcular a coluna inteira dá o mesmo que calcular linha por linha. |
| [7. Operações](../contratos/7-operacoes.md) | O resultado de cada operação, como lista de linhas. |
| [8. Plano lazy](../contratos/8-plano.md) | Otimizar o plano não muda o resultado. |
| [Parquet](../contratos/porta-parquet.md) | Ida e volta, para todo tipo. |
| [Casos esquecidos](../contratos/porta-casos-esquecidos.md) | "Completo" só é dito se nenhuma linha escapa; o exemplo que falta é real. |
| [Motor e Python](../contratos/porta-motor.md) | **Só testes.** Nada garante que o JSON vira a operação certa. |

## Como ler um enunciado

```lean
theorem Column.get_gather {t : DType} {n m : Nat} (c : Column t n) (idx : Fin m → Fin n) (h : m * 8 < USize.size)
  (i : Fin m) : (c.gather idx h).get i = c.get (idx i)
```

- Entre chaves e parênteses, antes do último `:`, está para quem vale: aqui, qualquer tipo, qualquer coluna e qualquer escolha de linhas.
- `h : …` é uma **hipótese**. Sem ela, nada é prometido. Aqui, a de que o resultado cabe na memória.
- Depois do último `:` está a promessa: a linha `i` do resultado é a linha `idx i` da original.
- `axiomas:` diz em que a prova se apoia. Só três são aceitos, os da própria lógica do Lean: `propext`, `Classical.choice` e `Quot.sound`.

Duas perguntas valem para todo enunciado. **As hipóteses são razoáveis?** Uma hipótese impossível torna a promessa vazia. **As palavras dele dizem o que parecem dizer?** Um teorema sobre `leRows` vale o que vale a definição de `leRows`; por isso ela está no mesmo arquivo.

## O que olhar num PR

O CI falha se algo em `contratos/` deixar de bater com o código. Então toda mudança de contrato aparece no diff do PR:

- **Nada em `contratos/` mudou.** As promessas são as mesmas. O PR só mexe em como cumpri-las, ou acrescenta provas internas.
- **Só entraram linhas.** Operação ou tipo novo. Leia o enunciado novo e veja se diz tudo que importa: a ordem das linhas, os nulos, o que acontece no caso vazio.
- **Mudou ou sumiu um enunciado.** Peça o motivo. São sinais de promessa mais fraca: uma hipótese a mais, `=` que virou `→` ou `Perm` (as mesmas linhas, em qualquer ordem), um tipo que ficou de fora.
- **Mudou uma definição e nenhum enunciado.** É o caso mais fácil de deixar passar. O teorema tem o mesmo texto, mas fala de outra coisa.
- **Só mudou `impressoes.txt`.** O texto é o mesmo e o significado compilado não é, ou algo que o texto não mostra mudou, como uma notação. Pergunte o que foi.
- **Entrou uma linha em `fonte/sem-contrato.txt`.** Uma operação pública sem teorema. O motivo está na linha de cima: veja se convence.
- **Mudou um modelo em `fonte/` ou o `scripts/Contratos.lean`.** Um contrato pode ter saído da lista, ou a guarda ficado mais frouxa. Leia com o mesmo cuidado.

## O que esta guarda não vê

- **O corpo das operações.** Ela congela o enunciado; que o corpo o cumpre é a prova, conferida ao compilar.
- **O que só tem testes**: o motor e o Python, o acesso a disco, a troca de arquivos com outros programas e as operações de [sem-contrato.md](../contratos/sem-contrato.md).
- **Os corpos marcados "só a assinatura"**, listados onde aparecem.
- **O compilador, o sistema e o próprio Lean.** São confiados.
- **Desempenho.** Nenhum contrato fala de tempo ou de memória.

## Comandos

Conferir, depois de `lake build`:

```
lake env lean scripts/Contratos.lean
```

Atualizar, depois de mudar um contrato de propósito (no PowerShell, `$env:CONTRATOS_ATUALIZA=1` antes do comando):

```
CONTRATOS_ATUALIZA=1 lake env lean scripts/Contratos.lean
```

Saber por que uma definição está num arquivo:

```
CONTRATOS_PORQUE="DataFrame.SortKey.leRows" lake env lean scripts/Contratos.lean
```
