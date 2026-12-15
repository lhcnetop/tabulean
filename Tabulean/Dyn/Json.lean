/-! # JSON do motor dinâmico

Um leitor e um escritor de JSON pequenos. `Lean.Data.Json` faria o executável levar o compilador
junto (134 MB em vez de 11). Diferenças para o JSON geral:

* números são inteiros: frações e expoentes são recusados (o plano manda números como texto);
* uma chave repetida num objeto é erro;
* há um limite de profundidade (`maxDepth`), para um texto malicioso não estourar a pilha.

As mensagens são em inglês, porque chegam a quem usa a biblioteca em Python. -/

namespace Tabulean.Dyn

inductive Json where
  | null
  | bool (b : Bool)
  | int (n : Int)
  | str (s : String)
  | arr (xs : Array Json)
  | obj (kvs : List (String × Json))
  deriving Inhabited

namespace Json

/-- Profundidade máxima de listas e objetos. -/
def maxDepth : Nat := 1000

/-! ## Leitura -/

private abbrev R := Except String

@[inline] private def at' (b : ByteArray) (i : Nat) : UInt8 := if h : i < b.size then b[i] else 0

private partial def skip (b : ByteArray) (i : Nat) : Nat :=
  let c := at' b i
  if c == 32 || c == 10 || c == 13 || c == 9 then skip b (i + 1) else i

private def bad {α : Type} (i : Nat) (what : String) : Except String α := .error s!"invalid JSON at byte {i}: {what}"

private def hex (c : UInt8) : Option Nat :=
  if 48 ≤ c && c ≤ 57 then some (c.toNat - 48)
  else if 97 ≤ c && c ≤ 102 then some (c.toNat - 87)
  else if 65 ≤ c && c ≤ 70 then some (c.toNat - 55)
  else none

private def hex4 (b : ByteArray) (i : Nat) : R (Nat × Nat) := do
  let mut n := 0
  for k in [0:4] do
    let some d := hex (at' b (i + k)) | bad (i + k) "expected four hexadecimal digits"
    n := n * 16 + d
  pure (n, i + 4)

/-- Depois das aspas de abertura. `s` é o começo do trecho ainda não copiado. -/
private partial def string (b : ByteArray) (s i : Nat) (acc : ByteArray) : R (String × Nat) := do
  if i ≥ b.size then bad i "unterminated string"
  let c := at' b i
  if c == 34 then
    let some t := String.fromUTF8? (b.copySlice s acc acc.size (i - s)) | bad i "invalid UTF-8"
    return (t, i + 1)
  if c < 32 then bad i "control character in a string"
  if c != 92 then return ← string b s (i + 1) acc
  let acc := b.copySlice s acc acc.size (i - s)
  let lit (x : UInt8) := string b (i + 2) (i + 2) (acc.push x)
  match Char.ofNat (at' b (i + 1)).toNat with
  | '"' => lit 34 | '\\' => lit 92 | '/' => lit 47
  | 'b' => lit 8 | 'f' => lit 12 | 'n' => lit 10 | 'r' => lit 13 | 't' => lit 9
  | 'u' =>
    let (u, j) ← hex4 b (i + 2)
    let (u, j) ← if 0xD800 ≤ u && u < 0xDC00 then
        if at' b j == 92 && at' b (j + 1) == 117 then do
          let (v, j') ← hex4 b (j + 2)
          if 0xDC00 ≤ v && v < 0xE000 then pure (0x10000 + (u - 0xD800) * 1024 + (v - 0xDC00), j')
          else bad j "unpaired surrogate"
        else bad j "unpaired surrogate"
      else if 0xDC00 ≤ u && u < 0xE000 then bad i "unpaired surrogate"
      else pure (u, j)
    string b j j (acc ++ (String.singleton (Char.ofNat u)).toUTF8)
  | _ => bad i "unknown escape"

private partial def digits (b : ByteArray) (i n : Nat) : Nat × Nat :=
  let c := at' b i
  if 48 ≤ c && c ≤ 57 then digits b (i + 1) (n * 10 + (c.toNat - 48)) else (n, i)

private def word (b : ByteArray) (i : Nat) (w : String) (v : Json) : R (Json × Nat) :=
  let u := w.toUTF8
  if b.extract i (i + u.size) == u then .ok (v, i + u.size) else bad i "unexpected character"

mutual
private partial def value (b : ByteArray) (i depth : Nat) : R (Json × Nat) := do
  let i := skip b i
  if i ≥ b.size then bad i "unexpected end"
  let c := at' b i
  match Char.ofNat c.toNat with
  | '"' => let (s, j) ← string b (i + 1) (i + 1) .empty; pure (.str s, j)
  | '[' =>
    if depth == 0 then bad i s!"more than {maxDepth} nested levels"
    let j := skip b (i + 1)
    if at' b j == 93 then pure (.arr #[], j + 1) else items b j (depth - 1) #[]
  | '{' =>
    if depth == 0 then bad i s!"more than {maxDepth} nested levels"
    let j := skip b (i + 1)
    if at' b j == 125 then pure (.obj [], j + 1) else members b j (depth - 1) []
  | 't' => word b i "true" (.bool true)
  | 'f' => word b i "false" (.bool false)
  | 'n' => word b i "null" .null
  | _ =>
    let neg := c == 45
    let s := if neg then i + 1 else i
    let (n, j) := digits b s 0
    if j == s then bad i "unexpected character"
    let d := at' b j
    if d == 46 || d == 101 || d == 69 then bad j "only integers are accepted as numbers"
    pure (.int (if neg then -(n : Int) else n), j)

private partial def items (b : ByteArray) (i depth : Nat) (acc : Array Json) : R (Json × Nat) := do
  let (v, j) ← value b i depth
  let j := skip b j
  let acc := acc.push v
  if at' b j == 44 then items b (j + 1) depth acc
  else if at' b j == 93 then pure (.arr acc, j + 1)
  else bad j "expected ',' or ']'"

private partial def members (b : ByteArray) (i depth : Nat) (acc : List (String × Json)) : R (Json × Nat) := do
  let i := skip b i
  if at' b i != 34 then bad i "expected a key"
  let (k, j) ← string b (i + 1) (i + 1) .empty
  if acc.any (·.1 == k) then bad i s!"repeated key \"{k}\""
  let j := skip b j
  if at' b j != 58 then bad j "expected ':'"
  let (v, j) ← value b (j + 1) depth
  let j := skip b j
  let acc := (k, v) :: acc
  if at' b j == 44 then members b (j + 1) depth acc
  else if at' b j == 125 then pure (.obj acc.reverse, j + 1)
  else bad j "expected ',' or '}'"
end

/-- Lê um valor JSON; depois dele só pode haver espaços. -/
def parse (s : String) : Except String Json := do
  let b := s.toUTF8
  let (v, i) ← value b 0 maxDepth
  let i := skip b i
  if i != b.size then bad i "text after the value"
  pure v

/-! ## Escrita -/

private def quoteTo (acc s : String) : String :=
  let digit (n : Nat) : Char := "0123456789abcdef".toList.getD n '0'
  (s.foldl (fun (acc : String) c =>
    if c == '"' then acc ++ "\\\"" else if c == '\\' then acc ++ "\\\\"
    else if c.val < 32 then ((acc ++ "\\u00").push (digit (c.toNat / 16))).push (digit (c.toNat % 16))
    else acc.push c) (acc.push '"')).push '"'

private partial def render (acc : String) : Json → String
  | .null => acc ++ "null"
  | .bool b => acc ++ (if b then "true" else "false")
  | .int n => acc ++ toString n
  | .str s => quoteTo acc s
  | .arr xs => (xs.foldl (fun (a, first) x => (render (if first then a else a.push ',') x, false)) (acc.push '[', true)).1.push ']'
  | .obj kvs => (kvs.foldl (fun (a, first) (k, v) =>
      (render ((quoteTo (if first then a else a.push ',') k).push ':') v, false)) (acc.push '{', true)).1.push '}'

/-- O valor numa linha só. -/
def compress (j : Json) : String := render "" j

/-! ## Acesso -/

/-- Campo de um objeto. -/
def get? : Json → String → Option Json
  | .obj kvs, k => kvs.lookup k
  | _, _ => none

def str? : Json → Option String | .str s => some s | _ => none
def int? : Json → Option Int | .int n => some n | _ => none
def nat? : Json → Option Nat | .int n => n.toNat? | _ => none
def bool? : Json → Option Bool | .bool b => some b | _ => none
def arr? : Json → Option (Array Json) | .arr xs => some xs | _ => none

/-- O que é, para as mensagens de erro. -/
def kind : Json → String
  | .null => "null" | .bool _ => "a boolean" | .int _ => "a number" | .str _ => "a string" | .arr _ => "a list" | .obj _ => "an object"

end Json
end Tabulean.Dyn
