# Nível 2: buffers


Três formas de guardar `n` coisas em sequência: números de largura fixa (`Buf`), bits (`Bitmap`) e textos (`TextBuf`: as posições e os bytes, como no Arrow).

**Garantido pelo tipo**: um `Buf α n` tem exatamente os bytes de `n` valores, e só se lê uma posição menor que `n`.

**Não garantido pelo tipo**: um `TextBuf` pode ter posições fora de ordem ou bytes que não são UTF-8. Ler continua seguro: um texto inválido é consertado na leitura. Que os textos da biblioteca são bem formados é provado à parte, no [nível 4](4-coluna.md).

## Números

```lean
structure Buf (α : Type) [Word α] (n : Nat) where
  bytes : ByteArray
  size_eq : bytes.size = n * Word.width α
  lt_usize : bytes.size < USize.size

def Buf.get {α : Type} [Word α] {n : Nat} (b : Buf α n) (i : Fin n) : α := Word.read b.bytes i.val
```

Constrói um buffer a partir de uma função.

```lean
def Buf.ofFn {α : Type} [Word α] (n : Nat) (f : Fin n → α) (h : n * Word.width α < USize.size) : Buf α n

theorem Buf.get_ofFn {α : Type} [Word α] (n : Nat) (f : Fin n → α) (h : n * Word.width α < USize.size)
  (i : Fin n) : (Buf.ofFn n f h).get i = f i
  -- axiomas: propext, Classical.choice, Quot.sound
```

Leitura por índices (o `take` do Arrow / `gather` do polars).

```lean
def Buf.gather {α : Type} [Word α] {n m : Nat} (b : Buf α n) (idx : Fin m → Fin n)
  (h : m * Word.width α < USize.size) : Buf α m

theorem Buf.get_gather {α : Type} [Word α] {n m : Nat} (b : Buf α n) (idx : Fin m → Fin n)
  (h : m * Word.width α < USize.size) (i : Fin m) : (b.gather idx h).get i = b.get (idx i)
  -- axiomas: propext, Classical.choice, Quot.sound
```


## Bits

```lean
def bit8 (x : UInt8) (r : Nat) : Bool := (x >>> r.toUInt8) &&& 1 != 0

abbrev Bitmap (n : Nat) : Type := Buf UInt8 ((n + 7) / 8)

def Bitmap.get {n : Nat} (b : Bitmap n) (i : Fin n) : Bool :=
  bit8 (Buf.get b ⟨i.val / 8, ‹prova›⟩) (i.val % 8)

def Bitmap.ofFn (n : Nat) (f : Fin n → Bool) (h : n * 8 < USize.size) : Bitmap n

theorem Bitmap.get_ofFn (n : Nat) (f : Fin n → Bool) (h : n * 8 < USize.size) (i : Fin n) :
  (Bitmap.ofFn n f h).get i = f i
  -- axiomas: propext, Classical.choice, Quot.sound

def Bitmap.gather {n m : Nat} (b : Bitmap n) (idx : Fin m → Fin n) (h : m * 8 < USize.size) : Bitmap m

theorem Bitmap.get_gather {n m : Nat} (b : Bitmap n) (idx : Fin m → Fin n) (h : m * 8 < USize.size)
  (i : Fin m) : (b.gather idx h).get i = b.get (idx i)
  -- axiomas: propext, Classical.choice, Quot.sound
```


## Textos

Offsets e bytes no layout Arrow, e o que já se sabe dos bytes.

```lean
structure TextBuf (n : Nat) where
  offsets : Buf UInt32 (n + 1)
  data : ByteArray
  facts : TextFacts data := .unknown
```

**O que já se conferiu dos bytes `d`, com a prova.** Quem lê ou copia o texto guarda aqui o que sabe, e as funções de
texto não conferem de novo. `unknown` é sempre permitido: elas conferem na hora.

```lean
inductive TextFacts (d : ByteArray) where
  | unknown
  | utf8 (h : d.IsValidUTF8)
  | ascii (h : Utf8.Ascii d)
```

Todo byte é ASCII.

```lean
def Utf8.Ascii (d : ByteArray) : Prop := ∀ j (h : j < d.size), d[j] < 0x80

def TextBuf.start {n : Nat} (s : TextBuf n) (i : Fin n) : Nat := (s.offsets.get ⟨i.val, ‹prova›⟩).toNat

def TextBuf.stop {n : Nat} (s : TextBuf n) (i : Fin n) : Nat := (s.offsets.get ⟨i.val + 1, ‹prova›⟩).toNat

def TextBuf.load {n : Nat} (s : TextBuf n) (i : Fin n) : String := Utf8.decode s.data (s.start i) (s.stop i)
```

Texto de `b[start, stop)`; UTF-8 inválido é substituído por U+FFFD. Irredutível: um `rfl` entre textos não deve decodificar bytes.

```lean
def Utf8.decode (b : ByteArray) (start stop : Nat) : String :=
  match String.fromUTF8? (b.extract start stop) with
  | some s => s
  | none => lossyGo b (min stop b.size) start ""
```

Decodificação com substituição de `b[i, stop)`.

```lean
def Utf8.lossyGo (b : ByteArray) (stop i : Nat) (acc : String) : String :=
  if i < stop then
    let c0 := byteAt b i
    let c1 := byteAt b (i + 1)
    let c2 := byteAt b (i + 2)
    let c3 := byteAt b (i + 3)
    if c0 < 0x80 then lossyGo b stop (i + 1) (acc.push (Char.ofNat c0.toNat))
    else if c0 ≥ 0xC2 && c0 ≤ 0xDF && i + 1 < stop && isCont c1 then
      lossyGo b stop (i + 2) (acc.push (Char.ofNat (((c0 &&& 0x1F).toNat <<< 6) ||| (c1 &&& 0x3F).toNat)))
    else if c0 ≥ 0xE0 && c0 ≤ 0xEF && i + 2 < stop && isCont c1 && isCont c2 &&
        (let cp := ((c0 &&& 0x0F).toNat <<< 12) ||| ((c1 &&& 0x3F).toNat <<< 6) ||| (c2 &&& 0x3F).toNat
         cp ≥ 0x800 && (cp < 0xD800 || cp > 0xDFFF)) then
      lossyGo b stop (i + 3) (acc.push (Char.ofNat
        (((c0 &&& 0x0F).toNat <<< 12) ||| ((c1 &&& 0x3F).toNat <<< 6) ||| (c2 &&& 0x3F).toNat)))
    else if c0 ≥ 0xF0 && c0 ≤ 0xF4 && i + 3 < stop && isCont c1 && isCont c2 && isCont c3 &&
        (let cp := ((c0 &&& 0x07).toNat <<< 18) ||| ((c1 &&& 0x3F).toNat <<< 12) |||
                   ((c2 &&& 0x3F).toNat <<< 6) ||| (c3 &&& 0x3F).toNat
         cp ≥ 0x10000 && cp ≤ 0x10FFFF) then
      lossyGo b stop (i + 4) (acc.push (Char.ofNat (((c0 &&& 0x07).toNat <<< 18) ||| ((c1 &&& 0x3F).toNat <<< 12) |||
                   ((c2 &&& 0x3F).toNat <<< 6) ||| (c3 &&& 0x3F).toNat)))
    else lossyGo b stop (i + 1) (acc.push '\uFFFD')
  else acc
```


## Definições de apoio

```lean
def W8.uread (a : ByteArray) (i : USize) (h : i.toNat * 1 + 1 ≤ a.size ∧ a.size < USize.size) : UInt8 :=
  a.uget i (‹prova›)

def W8.uwrite (a : ByteArray) (i : USize) (v : UInt8)
  (h : i.toNat * 1 + 1 ≤ a.size ∧ a.size < USize.size) : ByteArray :=
  a.uset i v (‹prova›)

instance instWordUInt8 : Word UInt8 where
  width := 1
  zero := 0
  read := W8.read
  write := W8.write
  uread := W8.uread
  uwrite := W8.uwrite
  -- de fora, provas e versões rápidas: width_pos, size_write, read_write_self, read_write_ne, uread_eq, uwrite_eq

def Utf8.byteAt (b : ByteArray) (i : Nat) : UInt8 := if h : i < b.size then b[i] else 0

def Utf8.isCont (x : UInt8) : Bool := x &&& 0xC0 == 0x80
```

Laço `∀ i < n, p i` por recursão de cauda.

```lean
def Utf8.allFin (n : Nat) (p : Fin n → Bool) (k : Nat) : Bool :=
  if h : k < n then (if p ⟨k, h⟩ then allFin n p (k + 1) else false) else true
```

Offsets por somas prefixadas + bytes concatenados; `none` se não couber em int32.

```lean
def TextBuf.build? (n : Nat) (f : Fin n → String) : Option (TextBuf n) :=
  let total := (List.finRange n).foldl (fun a i => a + (f i).utf8ByteSize) 0
  if total ≥ 2 ^ 31 then none else
  let (data, offs, _) := (List.finRange n).foldl (fun (d, o, pos) i =>
      let b := (f i).toUTF8
      (b.copySlice 0 d pos b.size false, W32.write o (i.val + 1) (pos + b.size).toUInt32, pos + b.size))
    (ByteArray.replicate total 0, ByteArray.replicate ((n + 1) * 4) 0, 0)
  if h : offs.size = (n + 1) * Word.width UInt32 ∧ offs.size < USize.size then
    some { offsets := ⟨offs, h.1, h.2⟩, data }
  else none
```

