# Porta: casos esquecidos

@modulos Tabulean.Guarantees

Dadas as hipóteses e a lista de casos de um `when`, acha uma linha que não cai em nenhum caso, ou prova que não há.

**O que promete**: as provas são campos da estrutura `CaseEngine`. `complete` quer dizer que nenhuma linha que cumpre as hipóteses fica de fora; `missing r` traz uma linha que de fato fica de fora. `possiblyMissing` não promete nada: é "não sei". Para as condições `Exact`, essa resposta nunca aparece.

**Só testado**: o texto que descreve a região suspeita e a escolha do exemplo mostrado.

## O que é

@def Guarantees.Pred Guarantees.Meets Guarantees.Covered Guarantees.Coverage

## O que promete, numa tabela

@def Guarantees.CaseEngine

O motor que cumpre a estrutura.

@fronteira Guarantees.caseEngineWith

O tipo já diz tudo, menos o que é `Exact` neste motor. Ele se define pelo funcionamento do motor, então o que interessa é o teorema: toda condição que `handled` aceita é `Exact`.

@contrato Guarantees.Exact := Guarantees.exact_of_handled
@fronteira Guarantees.handled

## O que promete, em várias tabelas

@def Guarantees.World Guarantees.Cond Guarantees.Cond.eval Guarantees.Cond.holds Guarantees.MeetsAll Guarantees.WorldCoverage Guarantees.WorldEngine
@fronteira Guarantees.worldEngine

## Definições de apoio

@apoio
