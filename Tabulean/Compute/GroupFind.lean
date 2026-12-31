import Tabulean.Compute.GroupBy

/-! # Número de grupo como função da chave

`GroupFind.build` acha as chaves de 64 bits diferentes, e `find` dá o número de uma chave: de `0` a `ng - 1`, um por chave.
A tarefa `t` cuida só das chaves da parte `t`, numa tabela dela, e depois todas as linhas procuram o seu número ao mesmo tempo.
Assim nada é fundido em série: com um grupo por linha, fundir levaria quase todo o tempo.

Que números iguais são de chaves iguais, e que todos ficam abaixo de `ng`, está em `build_spec` (`Proof/FindJoin.lean`). O contrário é imediato,
porque `find` é uma função: chaves iguais têm o mesmo número, qualquer que seja a tabela. -/

namespace Tabulean
open Raw

namespace GroupFind
open Hash (mix probe rehash ensure)

/-- Parte da chave `k`, de `P`. -/
@[inline] def part (P : UInt64) (k : UInt64) : UInt64 :=
  ((((k ^^^ (k >>> 32)) * 0xD6E8FEB86659FD93) >>> 32) * P) >>> 32

/-- A tabela de uma parte: posições (número local mais 1), chaves e a primeira linha de cada uma. -/
structure Tab where
  slots : ByteArray
  mask : USize
  keys : ByteArray
  first : ByteArray
  ng : USize
  deriving Inhabited

/-- Acrescenta as chaves de `[i, hi)` que são `mine`. `row i` é a linha que se guarda com a chave `i`. -/
@[specialize] def fill {n : Nat} (key : Fin n → UInt64) (mine : UInt64 → Bool) (row : USize → UInt32) (i hi : USize) (hhi : hi.toNat ≤ n)
    (slots : ByteArray) (mask : USize) (keys first : ByteArray) (ng : USize) : Tab :=
  if h : i < hi then
    let k := key ⟨i.toNat, Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hhi⟩
    if mine k then
      let p := probe slots keys k ((mix k).toUSize &&& mask) mask (mask.toNat + 1)
      if rd32 slots p == 0 then
        let (keys, first) := ensure keys first ng
        let keys := wr64 keys ng k
        let first := wr32 first ng (row i)
        let ng' := ng + 1
        if ng' * 2 > mask + 1 then
          let mask' := mask * 2 + 1
          fill key mine row (i + 1) hi hhi (rehash keys 0 ng' ng' mask' (zeros32 (mask'.toNat + 1))) mask' keys first ng'
        else fill key mine row (i + 1) hi hhi (wr32 slots p ng'.toUInt32) mask keys first ng'
      else fill key mine row (i + 1) hi hhi slots mask keys first ng
    else fill key mine row (i + 1) hi hhi slots mask keys first ng
  else { slots, mask, keys, first, ng }
termination_by n - i.toNat
decreasing_by all_goals (rw [usize_toNat_succ i hi h]; have := USize.lt_iff_toNat_lt.mp h; omega)

/-- A tabela das linhas `[lo, hi)`, só com as chaves que são `mine`. -/
@[inline] def rows {n : Nat} (key : Fin n → UInt64) (mine : UInt64 → Bool) (lo hi : Nat) : Tab :=
  let hiU := USize.ofNat hi
  if hhi : hiU.toNat ≤ n then
    fill key mine (·.toUInt32) (USize.ofNat lo) hiU hhi (zeros32 1024) 1023 (zeros64 64) (zeros32 64) 0
  else default

/-- Acrescenta à tabela `a` as chaves de `b`. -/
def merge (a b : Tab) : Tab :=
  let ⟨slots, mask, keys, first, ng⟩ := a
  fill (n := b.ng.toNat) (fun j => rd64 b.keys (USize.ofNat j.val)) (fun _ => true) (fun j => rd32 b.first j) 0 b.ng (Nat.le_refl _)
    slots mask keys first ng

/-- Numa amostra de até `size` linhas, espalhadas, cada chave aparece em média duas vezes ou mais? -/
@[specialize] def repeated {n : Nat} (key : Fin n → UInt64) (size : Nat) : Bool :=
  let m := min n size
  (rows (n := m) (fun j => key ⟨j.val * (n / m), by
    have h := j.isLt
    have : (j.val + 1) * (n / m) ≤ m * (n / m) := Nat.mul_le_mul_right _ h
    have h2 := Nat.mul_div_le n m
    have : 0 < n / m := Nat.div_pos (Nat.min_le_left ..) (by omega)
    rw [Nat.succ_mul] at *; omega⟩) (fun _ => true) 0 m).ng.toNat * 2 ≤ m

/-- Há poucos grupos para o número de linhas? A amostra pequena decide o caso comum; a grande, que leva alguns milissegundos, acha até
uns 150 mil grupos e só é feita com milhões de linhas. -/
@[inline] def few {n : Nat} (key : Fin n → UInt64) : Bool :=
  repeated key 4096 || (n ≥ 2097152 && repeated key 262144)

end GroupFind

/-- As tabelas das partes, uma depois da outra. `off`, `mask` e `base` têm uma palavra por parte: onde começam as posições dela, a
máscara e o número do seu primeiro grupo. -/
structure GroupFind where
  ng : Nat
  parts : UInt64
  off : ByteArray
  mask : ByteArray
  base : ByteArray
  slots : ByteArray
  keys : ByteArray
  first : ByteArray
  /-- O número final de cada grupo; vazio se for o próprio. -/
  num : ByteArray

namespace GroupFind

/-- Junta as tabelas. -/
def join (ts : Array Tab) : GroupFind :=
  let P := ts.size
  let nSlots := ts.foldl (fun a t => a + t.slots.size) 0
  let nKeys := ts.foldl (fun a t => a + t.ng.toNat) 0
  let z : GroupFind := ⟨0, UInt64.ofNat P, zeros64 P, zeros64 P, zeros64 P, .emptyWithCapacity nSlots, .emptyWithCapacity (nKeys * 8),
    .emptyWithCapacity (nKeys * 4), .empty⟩
  let r := ts.foldl (fun (s : GroupFind × USize) t =>
    let (⟨ng, parts, off, mask, base, slots, keys, first, num⟩, q) := s
    let o := (slots.size / 4).toUInt64
    let g := t.ng.toNat
    (⟨ng + g, parts, wr64 off q o, wr64 mask q (t.mask.toUInt64), wr64 base q (UInt64.ofNat ng),
      slots ++ t.slots, t.keys.copySlice 0 keys keys.size (g * 8) false, t.first.copySlice 0 first first.size (g * 4) false, num⟩, q + 1)) (z, 0)
  r.1

/-- `own[1ª linha do grupo g] = g + 1`. -/
def mark (first : ByteArray) (g ng : USize) (own : ByteArray) : ByteArray :=
  if h : g < ng then mark first (g + 1) ng (wr32 own (rd32 first g).toUSize (g + 1).toUInt32) else own
termination_by ng.toNat - g.toNat
decreasing_by rw [usize_toNat_succ g ng h]; have := USize.lt_iff_toNat_lt.mp h; omega

/-- Numera os grupos na ordem das linhas: `num[g]` é o número do grupo `g`, e `first`, as primeiras linhas nessa ordem. -/
def renum (own : ByteArray) (i n k : USize) (num first : ByteArray) : ByteArray × ByteArray :=
  if h : i < n then
    let v := rd32 own i
    if v == 0 then renum own (i + 1) n k num first
    else renum own (i + 1) n (k + 1) (wr32 num (v - 1).toUSize k.toUInt32) (wr32 first k i.toUInt32)
  else (num, first)
termination_by n.toNat - i.toNat
decreasing_by all_goals (rw [usize_toNat_succ i n h]; have := USize.lt_iff_toNat_lt.mp h; omega)

/-- Os mesmos grupos, numerados pela primeira linha, como nas outras duas formas de `build`: as janelas contam com essa ordem. -/
def inOrder (F : GroupFind) (n : Nat) : GroupFind :=
  let own := mark F.first 0 (USize.ofNat F.ng) (zeros32 n)
  let (num, first) := renum own 0 (USize.ofNat n) 0 (zeros32 F.ng) (zeros32 F.ng)
  { F with num, first }

/-- As chaves diferentes de `n` linhas, com `T` tarefas. Com muitas repetidas, cada tarefa lê só o seu bloco de linhas, e as tabelas,
pequenas, são fundidas em série. Senão, cada tarefa cuida de uma parte das chaves. A escolha só afeta o tempo. -/
@[specialize] def build {n : Nat} (key : Fin n → UInt64) (T : Nat) : GroupFind :=
  let P := max 1 (min T 256)
  if P ≤ 1 then join #[rows key (fun _ => true) 0 n]
  else if few key then
    let ts := (Array.ofFn (n := P) fun t => Task.spawn fun _ => rows key (fun _ => true) (t.val * n / P) ((t.val + 1) * n / P)).map (·.get)
    join #[ts.foldl merge { slots := zeros32 1024, mask := 1023, keys := zeros64 64, first := zeros32 64, ng := 0 }]
  else
    let pu := UInt64.ofNat P
    inOrder (join ((Array.ofFn (n := P) fun t =>
      let tu := UInt64.ofNat t.val
      Task.spawn fun _ => rows key (fun k => part pu k == tu) 0 n).map (·.get))) n

/-- Posição de `k` na sua parte, que começa em `o` e cujos grupos começam em `b`. -/
def look (slots keys : ByteArray) (k : UInt64) (o b h mask : USize) : Nat → UInt32
  | 0 => 0
  | fuel + 1 =>
    let s := rd32 slots (o + h)
    if s == 0 then 0
    else
      let g := b + s.toUSize - 1
      if rd64 keys g == k then g.toUInt32 else look slots keys k o b ((h + 1) &&& mask) mask fuel

/-- O número da chave `k`. -/
@[inline] def find (F : GroupFind) (k : UInt64) : UInt32 :=
  let t := (part F.parts k).toUSize
  let m := (rd64 F.mask t).toUSize
  let g := look F.slots F.keys k (rd64 F.off t).toUSize (rd64 F.base t).toUSize ((Hash.mix k).toUSize &&& m) m (m.toNat + 1)
  if F.num.isEmpty then g else rd32 F.num g.toUSize

end GroupFind
end Tabulean
