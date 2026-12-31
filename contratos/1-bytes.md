# Nível 1: bytes


Ler e escrever inteiros de 1, 2, 4 e 8 bytes numa sequência de bytes. Tudo acima lê a memória por aqui.

**O que promete**: ler a posição que acabou de ser escrita devolve o valor escrito; ler outra posição devolve o que havia antes; escrever não muda o tamanho.

**Fora do alcance**: `i` é uma posição em palavras, não em bytes. Fora dos limites, ler dá zero e escrever não faz nada: não há acesso inválido.

## O que é

Uma palavra de largura fixa armazenável em bytes, com as leis de leitura após escrita.

```lean
class Word (α : Type) where
  width : Nat
  width_pos : 0 < width
  zero : α
  read : ByteArray → Nat → α
  write : ByteArray → Nat → α → ByteArray
  size_write (a : ByteArray) (i : Nat) (v : α) : (write a i v).size = a.size
  read_write_self (a : ByteArray) (i : Nat) (v : α) :
    (i + 1) * width ≤ a.size → a.size < USize.size → read (write a i v) i = v
  read_write_ne (a : ByteArray) (i j : Nat) (v : α) : i ≠ j → read (write a i v) j = read a j
  /-- Versões rápidas (índice `USize`, sem teste de limites em runtime), iguais às de especificação. -/
  uread (a : ByteArray) (i : USize) : i.toNat * width + width ≤ a.size ∧ a.size < USize.size → α
  uwrite (a : ByteArray) (i : USize) (v : α) : i.toNat * width + width ≤ a.size ∧ a.size < USize.size → ByteArray
  uread_eq (a : ByteArray) (i : USize) (h) : uread a i h = read a i.toNat
  uwrite_eq (a : ByteArray) (i : USize) (v : α) (h) : uwrite a i v h = write a i.toNat v
```


## O que promete, por largura

Os três enunciados se repetem para cada largura. São eles que preenchem os campos de prova de `Word`.

```lean
def W8.read (a : ByteArray) (i : Nat) : UInt8

def W8.write (a : ByteArray) (i : Nat) (v : UInt8) : ByteArray

theorem W8.read_write_self (a : ByteArray) (i : Nat) (v : UInt8) (h1 : (i + 1) * 1 ≤ a.size) :
  a.size < USize.size → W8.read (W8.write a i v) i = v
  -- axiomas: propext, Classical.choice, Quot.sound

theorem W8.read_write_ne (a : ByteArray) (i j : Nat) (v : UInt8) (hij : i ≠ j) :
  W8.read (W8.write a i v) j = W8.read a j
  -- axiomas: propext, Classical.choice, Quot.sound

def W16.read (a : ByteArray) (i : Nat) : UInt16

def W16.write (a : ByteArray) (i : Nat) (v : UInt16) : ByteArray

theorem W16.read_write_self (a : ByteArray) (i : Nat) (v : UInt16) (h1 : (i + 1) * 2 ≤ a.size)
  (h2 : a.size < USize.size) : W16.read (W16.write a i v) i = v
  -- axiomas: propext, Classical.choice, Quot.sound

theorem W16.read_write_ne (a : ByteArray) (i j : Nat) (v : UInt16) (hij : i ≠ j) :
  W16.read (W16.write a i v) j = W16.read a j
  -- axiomas: propext, Classical.choice, Quot.sound

theorem W16.size_write (a : ByteArray) (i : Nat) (v : UInt16) : (W16.write a i v).size = a.size
  -- axiomas: propext, Classical.choice, Quot.sound

def W32.read (a : ByteArray) (i : Nat) : UInt32

def W32.write (a : ByteArray) (i : Nat) (v : UInt32) : ByteArray

theorem W32.read_write_self (a : ByteArray) (i : Nat) (v : UInt32) (h1 : (i + 1) * 4 ≤ a.size)
  (h2 : a.size < USize.size) : W32.read (W32.write a i v) i = v
  -- axiomas: propext, Classical.choice, Quot.sound

theorem W32.read_write_ne (a : ByteArray) (i j : Nat) (v : UInt32) (hij : i ≠ j) :
  W32.read (W32.write a i v) j = W32.read a j
  -- axiomas: propext, Classical.choice, Quot.sound

theorem W32.size_write (a : ByteArray) (i : Nat) (v : UInt32) : (W32.write a i v).size = a.size
  -- axiomas: propext, Classical.choice, Quot.sound

def W64.read (a : ByteArray) (i : Nat) : UInt64

def W64.write (a : ByteArray) (i : Nat) (v : UInt64) : ByteArray

theorem W64.read_write_self (a : ByteArray) (i : Nat) (v : UInt64) (h1 : (i + 1) * 8 ≤ a.size)
  (h2 : a.size < USize.size) : W64.read (W64.write a i v) i = v
  -- axiomas: propext, Classical.choice, Quot.sound

theorem W64.read_write_ne (a : ByteArray) (i j : Nat) (v : UInt64) (hij : i ≠ j) :
  W64.read (W64.write a i v) j = W64.read a j
  -- axiomas: propext, Classical.choice, Quot.sound

theorem W64.size_write (a : ByteArray) (i : Nat) (v : UInt64) : (W64.write a i v).size = a.size
  -- axiomas: propext, Classical.choice, Quot.sound
```


## Definições de apoio

Leitura rápida: índice de palavra `USize`, limites provados pelo chamador (sem teste em runtime).

```lean
def W16.uread (a : ByteArray) (i : USize) (h : i.toNat * 2 + 2 ≤ a.size ∧ a.size < USize.size) : UInt16 :=
  a.ugetUInt16LE (i * USize.ofNat 2) (‹prova›)

def W16.uwrite (a : ByteArray) (i : USize) (v : UInt16)
  (h : i.toNat * 2 + 2 ≤ a.size ∧ a.size < USize.size) : ByteArray :=
  a.usetUInt16LE (i * USize.ofNat 2) v (‹prova›)
```

Leitura rápida: índice de palavra `USize`, limites provados pelo chamador (sem teste em runtime).

```lean
def W32.uread (a : ByteArray) (i : USize) (h : i.toNat * 4 + 4 ≤ a.size ∧ a.size < USize.size) : UInt32 :=
  a.ugetUInt32LE (i * USize.ofNat 4) (‹prova›)

def W32.uwrite (a : ByteArray) (i : USize) (v : UInt32)
  (h : i.toNat * 4 + 4 ≤ a.size ∧ a.size < USize.size) : ByteArray :=
  a.usetUInt32LE (i * USize.ofNat 4) v (‹prova›)
```

Leitura rápida: índice de palavra `USize`, limites provados pelo chamador (sem teste em runtime).

```lean
def W64.uread (a : ByteArray) (i : USize) (h : i.toNat * 8 + 8 ≤ a.size ∧ a.size < USize.size) : UInt64 :=
  a.ugetUInt64LE (i * USize.ofNat 8) (‹prova›)

def W64.uwrite (a : ByteArray) (i : USize) (v : UInt64)
  (h : i.toNat * 8 + 8 ≤ a.size ∧ a.size < USize.size) : ByteArray :=
  a.usetUInt64LE (i * USize.ofNat 8) v (‹prova›)

instance instWordUInt16 : Word UInt16 where
  width := 2
  zero := 0
  read := W16.read
  write := W16.write
  uread := W16.uread
  uwrite := W16.uwrite
  -- de fora, provas e versões rápidas: width_pos, size_write, read_write_self, read_write_ne, uread_eq, uwrite_eq

instance instWordUInt32 : Word UInt32 where
  width := 4
  zero := 0
  read := W32.read
  write := W32.write
  uread := W32.uread
  uwrite := W32.uwrite
  -- de fora, provas e versões rápidas: width_pos, size_write, read_write_self, read_write_ne, uread_eq, uwrite_eq

instance instWordUInt64 : Word UInt64 where
  width := 8
  zero := 0
  read := W64.read
  write := W64.write
  uread := W64.uread
  uwrite := W64.uwrite
  -- de fora, provas e versões rápidas: width_pos, size_write, read_write_self, read_write_ne, uread_eq, uwrite_eq
```

