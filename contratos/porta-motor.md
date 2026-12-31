# Porta: motor e Python


O motor recebe um plano em JSON, confere nomes e tipos, monta a operação de `DataFrame` correspondente e a executa. O pacote Python só monta o JSON e troca colunas Arrow com ele.

**Esta porta só tem testes.** Nenhum teorema diz que a operação montada é a que o JSON pede, nem que os bytes Arrow recebidos viram a coluna certa. O que se pode afirmar:

- a operação que ele acaba chamando é uma das do [nível 7](7-operacoes.md), com o contrato dela;
- um erro de tradução, como trocar `left` por `inner`, passaria pelas provas. Quem o pega são os testes: `Tests/engine_diff.py`, que compara com o polars, e os do pacote Python;
- a memória é segura, porque o motor também é Lean, sem código nativo próprio.

Abaixo estão as peças que têm teorema. Elas ficam congeladas, mas não somam um contrato do motor. As funções do motor não entram na conta das operações sem contrato: nenhuma tem.

## Peças com teorema

Achar uma coluna pelo nome:

A primeira coluna de nome `nm`.

```lean
def Dyn.find? (σ : Schema) (nm : String) : Option ((t : DType) × Idx σ t)
```

**A coluna achada tem o nome pedido.**

```lean
theorem Dyn.name_find? {σ : Schema} {nm : String} {p : (t : DType) × Idx σ t} (h : Dyn.find? σ nm = some p) :
  p.snd.name = nm
  -- axiomas: propext, Quot.sound
```

**Uma coluna só não é achada se o nome não está no schema.**

```lean
theorem Dyn.find?_eq_none {σ : Schema} {nm : String} : Dyn.find? σ nm = none ↔ ¬nm ∈ List.map Prod.fst σ
  -- axiomas: propext, Quot.sound
```


O esquema depois de `with_columns` e de `drop`:

```lean
def Dyn.upsert (σ τ : Schema) : (ρ : Schema) × Upsert σ τ ρ
```

**O schema de `with_columns`**: cada coluna nova troca a de mesmo nome, ou vai para o fim.

```lean
theorem Dyn.schema_upsert (σ τ : Schema) :
  (Dyn.upsert σ τ).fst = List.foldl (fun ρ c => Dyn.set ρ c.fst c.snd) σ τ
  -- axiomas: propext, Classical.choice, Quot.sound

def Dyn.dropCol (σ : Schema) (nm : String) : Option ((ρ : Schema) × DropCol σ nm ρ)
```

**`drop` tira a primeira coluna de nome `nm`**, e só ela.

```lean
theorem Dyn.schema_dropCol {σ : Schema} {nm : String} {p : (ρ : Schema) × DropCol σ nm ρ}
  (h : Dyn.dropCol σ nm = some p) : p.fst = List.eraseP (fun c => decide (c.fst = nm)) σ
  -- axiomas: propext, Classical.choice, Quot.sound
```


Trocar nomes não muda as linhas:

`rename` de várias colunas.

```lean
def Dyn.rename {σ : Schema} (df : DataFrame σ) (f : String → String) : DataFrame (Dyn.renamed f σ)
```

**`rename` não mexe nos valores.**

```lean
theorem Dyn.toRows_rename {σ : Schema} (df : DataFrame σ) (f : String → String) :
  (Dyn.rename df f).toRows = List.map (Dyn.renameRow f) df.toRows
  -- axiomas: propext, Classical.choice, Quot.sound
```


O nome de um tipo volta ao tipo:

Nome de um tipo, o mesmo que se usa em Python.

```lean
def Dyn.typeName : DType → String

def Dyn.typeOf? (s : String) : Option DType
```

Todo tipo tem um nome, e o nome volta ao tipo.

```lean
theorem Dyn.typeOf?_typeName (t : DType) : Dyn.typeOf? (Dyn.typeName t) = some t
  -- axiomas: propext, Classical.choice, Quot.sound
```


"Completo", na resposta sobre casos esquecidos, é o do motor provado:

O nome da resposta. `possibly missing`: nada foi provado, nem achado.

```lean
def Dyn.Cases.verdict {σ : Schema} : Guarantees.Answer σ → String
```

**`complete` só é dito com prova.**

```lean
theorem Dyn.Cases.verdict_complete {σ : Schema} {as cs : List (Guarantees.Pred σ)}
  (h : Dyn.Cases.verdict (Guarantees.answer as cs) = "complete") (r : Row σ) (m : Guarantees.Meets as r) :
  Guarantees.Covered cs r
  -- axiomas: propext, Classical.choice, Quot.sound

def Guarantees.answer {σ : Schema} (as cs : List (Guarantees.Pred σ)) : Guarantees.Answer σ
  -- só a assinatura: o corpo não é congelado
```


## Definições de apoio

O schema esperado: troca o tipo da primeira coluna de nome `nm`, ou acrescenta uma ao fim.

```lean
def Dyn.set : Schema → String → DType → Schema
  | [], nm, t => [(nm, t)]
  | (k, u) :: σ, nm, t => if k = nm then (nm, t) :: σ else (k, u) :: set σ nm t
```

As mesmas colunas, com outros nomes. Os nomes trocam todos de uma vez (`{"a": "b", "b": "a"}` vale).

```lean
def Dyn.renamed (f : String → String) : Schema → Schema := List.map fun c => (f c.1, c.2)

def Dyn.renameRow (f : String → String) {σ : Schema} : Row σ → Row (Dyn.renamed f σ)
  | [], _ => ()
  | _ :: _, r => (r.1, renameRow f r.2)
```

