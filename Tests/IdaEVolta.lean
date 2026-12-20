import Tabulean
open Tabulean

/-! # Ida e volta do Parquet, tipo a tipo

`read_write_all` prova que gravar e ler devolve as mesmas linhas. Este teste roda o mesmo caminho no executável compilado:
para cada tipo de `DType`, colunas com nulos, sem nulos e só de nulos, com valores extremos, gravadas com cada codec, com e
sem dicionário (e com um dicionário pequeno que estoura), páginas V1 e V2, páginas e row groups pequenos, e lidas com e sem
paralelismo. Compara bit a bit (os floats pelos bits, NaN e -0 incluídos).

`amostras` e `igual` listam os construtores de `DType` sem caso genérico, e `tipos_completo` prova que `tipos` tem todos:
um tipo novo não compila sem entrar aqui. uso: ida-e-volta (os argumentos são ignorados) -/

namespace IdaEVolta

/-- Valores de cada tipo, com os extremos. -/
def amostras : (t : DType) → List t.Val
  | .bool => [true, false, false, true, true]
  | .int8 => [Int8.ofInt (-128), 127, 0, -1, 1]
  | .int16 => [Int16.ofInt (-32768), 32767, 0, -1, 255]
  | .int32 => [Int32.ofInt (-2147483648), 2147483647, 0, -1, 65536]
  | .int64 => [Int64.ofInt (-9223372036854775808), 9223372036854775807, 0, -1, 4294967296]
  | .uint8 => [0, 255, 1, 128, 127]
  | .uint16 => [0, 65535, 1, 32768, 255]
  | .uint32 => [0, 4294967295, 1, 2147483648, 65535]
  | .uint64 => [0, 18446744073709551615, 1, 9223372036854775808, 4294967295]
  | .float64 => [0x0000000000000000, 0x8000000000000000, 0x7FF0000000000000, 0xFFF0000000000000, 0x7FF8000000000000,
      0x7FF4000000000123, 0x0000000000000001, 0x7FEFFFFFFFFFFFFF, 0x3FF0000000000000, 0xBFB999999999999A].map Float.ofBits
  | .float32 => [0x00000000, 0x80000000, 0x7F800000, 0xFF800000, 0x7FC00000, 0x7FA00123, 0x00000001, 0x7F7FFFFF,
      0x3F800000, 0xBDCCCCCD].map Float32.ofBits
  | .utf8 => ["", "a", "ação 😀 漢字", "\x00\x01", String.ofList (List.replicate 700 'x'), "a", "", "Z"]
  | .timestamp => [⟨Int64.ofInt (-9223372036854775808)⟩, ⟨9223372036854775807⟩, ⟨0⟩, ⟨-1⟩, ⟨1702000000000000⟩]
  | .date => [⟨Int32.ofInt (-2147483648)⟩, ⟨2147483647⟩, ⟨0⟩, ⟨-1⟩, ⟨19700⟩]
  | .timestampMs => [⟨Int64.ofInt (-9223372036854775808)⟩, ⟨9223372036854775807⟩, ⟨0⟩, ⟨-1⟩, ⟨1702000000000⟩]
  | .timestampNs => [⟨Int64.ofInt (-9223372036854775808)⟩, ⟨9223372036854775807⟩, ⟨0⟩, ⟨-1⟩, ⟨1702000000000000000⟩]
  | .time => [⟨0⟩, ⟨86399999999999⟩, ⟨1⟩, ⟨43200000000000⟩, ⟨Int64.ofInt (-9223372036854775808)⟩, ⟨9223372036854775807⟩]
  | .decimal _ _ _ => [⟨0⟩, ⟨999999999999999999⟩, ⟨-999999999999999999⟩, ⟨1⟩, ⟨-1⟩, ⟨Int64.ofInt (-9223372036854775808)⟩,
      ⟨9223372036854775807⟩]
  | .decimal128 _ _ _ => ([0, 10 ^ 38 - 1, -(10 ^ 38 - 1), 1, -1, 2 ^ 127 - 1, -(2 ^ 127), 2 ^ 64, -(2 ^ 64), 2 ^ 64 - 1,
      2 ^ 63, -(2 ^ 63) - 1, 10 ^ 18] : List Int).map fun i => ⟨I128.ofInt i⟩

/-- Igualdade exata; os floats pelos bits. -/
def igual : (t : DType) → t.Val → t.Val → Bool
  | .bool, a, b => a == b
  | .int8, a, b => a == b
  | .int16, a, b => a == b
  | .int32, a, b => a == b
  | .int64, a, b => a == b
  | .uint8, a, b => a == b
  | .uint16, a, b => a == b
  | .uint32, a, b => a == b
  | .uint64, a, b => a == b
  | .float64, a, b => a.toBits == b.toBits
  | .float32, a, b => a.toBits == b.toBits
  | .utf8, a, b => a == b
  | .timestamp, a, b => a == b
  | .date, a, b => a == b
  | .timestampMs, a, b => a == b
  | .timestampNs, a, b => a == b
  | .time, a, b => a == b
  | .decimal _ _ _, a, b => a.units == b.units
  | .decimal128 _ _ _, a, b => a.units == b.units

/-- Os tipos testados: os de parâmetro fixo e decimais nos extremos de precisão e escala. -/
def tipos : List DType :=
  [.bool, .int8, .int16, .int32, .int64, .uint8, .uint16, .uint32, .uint64, .float64, .float32, .utf8, .timestamp, .date,
   .timestampMs, .timestampNs, .time, .decimal 1 0, .decimal 1 1, .decimal 9 2, .decimal 10 4, .decimal 18 0, .decimal 18 18,
   .decimal128 19 0, .decimal128 19 19, .decimal128 20 2, .decimal128 38 10, .decimal128 38 38]

/-- O mesmo construtor. -/
def mesmo : DType → DType → Bool
  | .decimal _ _ _, .decimal _ _ _ => true
  | .decimal128 _ _ _, .decimal128 _ _ _ => true
  | a, b => a == b

/-- Todo construtor de `DType` está em `tipos`. -/
theorem tipos_completo (t : DType) : tipos.any (mesmo t) = true := by
  cases t <;> simp [tipos, mesmo]

/-- O que cada linha recebe: `none` nas linhas nulas. -/
inductive Nulos where
  | alguns | nenhum | todos
  deriving Repr, BEq

def coluna (t : DType) (n : Nat) (h : n * 8 < USize.size) (nulos : Nulos) : Column t n :=
  let vs := (amostras t).toArray
  let v (i : Fin n) : t.Val := vs.getD ((i.val * 7 + i.val / 3) % vs.size) default
  match nulos with
  | .nenhum => Column.ofFnDense n v h
  | .alguns => Column.ofFn n (fun i => if i.val % 5 == 3 || i.val % 11 == 0 then none else some (v i)) h
  | .todos => Column.ofFn n (fun _ => none) h

abbrev Esquema (t : DType) : Schema := [("i", .int64), ("x", t), ("y", .utf8)]

def frame (t : DType) (n : Nat) (h : n * 8 < USize.size) (nulos : Nulos) : DataFrame (Esquema t) :=
  { nrows := n, small := h,
    cols := .cons "i" (Column.ofFnDense n (fun i => Int64.ofNat i.val) h)
      (.cons "x" (coluna t n h nulos) (.cons "y" (Column.ofFn n (fun i => if i.val % 4 == 1 then none else some s!"r{i.val}") h) .nil)) }

/-- As colunas de `a` e `b` são iguais, linha a linha. -/
def iguais {t : DType} (a b : DataFrame (Esquema t)) : Bool :=
  if hn : a.nrows = b.nrows then
    match a.cols, b.cols with
    | .cons _ ai (.cons _ ax (.cons _ ay .nil)), .cons _ bi (.cons _ bx (.cons _ by_ .nil)) =>
      (List.finRange a.nrows).all fun i =>
        let j : Fin b.nrows := ⟨i.val, hn ▸ i.isLt⟩
        ai.get i == bi.get j && ay.get i == by_.get j &&
          match ax.get i, bx.get j with
          | some u, some w => igual t u w
          | none, none => true
          | _, _ => false
  else false

def opcoes : List (String × Parquet.WriteOpts) := Id.run do
  let mut r := []
  for c in [Parquet.Codec.uncompressed, .snappy, .zstd] do
    for d in [true, false] do
      for v2 in [false, true] do
        for (nm, pr, rg, md) in [("padrão", 131072, 1048576, 1048576), ("pequeno", 16, 40, 48)] do
          r := r ++ [(s!"{repr c} dict={d} v2={v2} {nm}",
            { codec := c, dictionary := d, pageV2 := v2, pageRows := pr, rowGroupRows := rg, maxDictBytes := md })]
  return r

def main (_ : List String) : IO UInt32 := do
  let mut casos := 0
  let mut falhas := 0
  for t in tipos do
    for n in [0, 1, 9, 64, 1000] do
      if h : n * 8 < USize.size then
        for nulos in [Nulos.alguns, .nenhum, .todos] do
          let df := frame t n h nulos
          for (nm, o) in opcoes do
            for par in [true, false] do
              casos := casos + 1
              let erro : Option String :=
                match Parquet.writeBytes df o with
                | .error e => some s!"gravar: {e}"
                | .ok bs => match Parquet.readBytes (Esquema t) bs par with
                  | .error e => some s!"ler: {e}"
                  | .ok d => if iguais d df then none else some "linhas diferentes"
              if let some e := erro then
                falhas := falhas + 1
                if falhas ≤ 30 then IO.eprintln s!"FALHA {repr t} n={n} {repr nulos} {nm} paralelo={par}: {e}"
  IO.println s!"ida e volta: tipos={tipos.length} casos={casos} falhas={falhas}"
  return if falhas == 0 && casos > 0 then 0 else 1

end IdaEVolta

def main := IdaEVolta.main
