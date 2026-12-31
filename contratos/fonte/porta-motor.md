# Porta: motor e Python

@modulos Tabulean.Dyn

O motor recebe um plano em JSON, confere nomes e tipos, monta a operação de `DataFrame` correspondente e a executa. O pacote Python só monta o JSON e troca colunas Arrow com ele.

**Esta porta só tem testes.** Nenhum teorema diz que a operação montada é a que o JSON pede, nem que os bytes Arrow recebidos viram a coluna certa. O que se pode afirmar:

- a operação que ele acaba chamando é uma das do [nível 7](7-operacoes.md), com o contrato dela;
- um erro de tradução, como trocar `left` por `inner`, passaria pelas provas. Quem o pega são os testes: `Tests/engine_diff.py`, que compara com o polars, e os do pacote Python;
- a memória é segura, porque o motor também é Lean, sem código nativo próprio.

Abaixo estão as peças que têm teorema. Elas ficam congeladas, mas não somam um contrato do motor. As funções do motor não entram na conta das operações sem contrato: nenhuma tem.

## Peças com teorema

Achar uma coluna pelo nome:

@contrato Dyn.find? := Dyn.name_find? Dyn.find?_eq_none

O esquema depois de `with_columns` e de `drop`:

@contrato Dyn.upsert := Dyn.schema_upsert
@contrato Dyn.dropCol := Dyn.schema_dropCol

Trocar nomes não muda as linhas:

@contrato Dyn.rename := Dyn.toRows_rename

O nome de um tipo volta ao tipo:

@contrato Dyn.typeName Dyn.typeOf? := Dyn.typeOf?_typeName

"Completo", na resposta sobre casos esquecidos, é o do motor provado:

@contrato Dyn.Cases.verdict := Dyn.Cases.verdict_complete
@fronteira Guarantees.answer

## Definições de apoio

@apoio
