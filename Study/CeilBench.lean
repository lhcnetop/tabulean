import Study.CeilBits
import Tabulean

/-! `ceilB`, `floorB` e `truncB` contra `Float.ceil`, `Float.floor` e a `truncate` atual: os mesmos bits, e o tempo de cada laço. -/

open Tabulean CeilBits

abbrev S : Schema := [("x", .float64)]

def cru (w : UInt64 → UInt64) {n : Nat} (c : Buf UInt64 n) (h : n * 8 < USize.size) : Buf UInt64 n :=
  Buf.ofFnIx _ (fun k hk => w (Buf.getOff c 0 0 rfl k (by omega))) h

@[noinline] def laco (qual : Nat) {n : Nat} (c : Buf UInt64 n) (h : n * 8 < USize.size) : Buf UInt64 n :=
  match qual with
  | 0 => Buf.ofFnIx _ (fun k hk => (Float.ofBits (Buf.getOff c 0 0 rfl k (by omega))).ceil.toBits) h
  | 1 => Buf.ofFnIx _ (fun k hk => ceilB (Buf.getOff c 0 0 rfl k (by omega))) h
  | 2 => Buf.ofFnIx _ (fun k hk => (Float.ofBits (Buf.getOff c 0 0 rfl k (by omega))).floor.toBits) h
  | 3 => Buf.ofFnIx _ (fun k hk => floorB (Buf.getOff c 0 0 rfl k (by omega))) h
  | 4 => Buf.ofFnIx _ (fun k hk => (Expr.truncF (Float.ofBits (Buf.getOff c 0 0 rfl k (by omega)))).toBits) h
  | _ => Buf.ofFnIx _ (fun k hk => truncB (Buf.getOff c 0 0 rfl k (by omega))) h

def main : IO Unit := do
  let n := 3000000
  if h : n * 8 < USize.size then
    -- a primeira metade são valores comuns; a segunda, bits quaisquer, com todos os expoentes, `NaN` e infinitos
    let d64 : Array UInt64 := #[0, 0x8000000000000000, 1, 0x8000000000000001, 0x3FEFFFFFFFFFFFFF, 0xBFEFFFFFFFFFFFFF, 0x3FF0000000000000,
      0x3FF0000000000001, 0xBFF0000000000001, 0x432FFFFFFFFFFFFF, 0xC32FFFFFFFFFFFFF, 0x4330000000000000, 0x7FEFFFFFFFFFFFFF,
      0x7FF0000000000000, 0xFFF0000000000000, 0x7FF8000000000000, 0xFFF0000000000001]
    let mist := fun (i : Nat) => let x : UInt64 := UInt64.ofNat ((i + 1) * 0x9E3779B97F4A7C15 % 2 ^ 64)
      -- metade com expoente entre 1015 e 1078, onde a fração importa
      if i % 2 == 0 then x else (x &&& (0x800FFFFFFFFFFFFF : UInt64)) ||| (UInt64.ofNat (1015 + i / 2 % 64) <<< 52)
    let b := fun (i : Nat) => if i < d64.size then d64[i]! else if i < n / 2 then ((i * 7919 % 100003).toFloat / 100 - 300).toBits else mist i
    let todos : Buf UInt64 n := Buf.ofFn n (fun i => b i.val) h
    let comuns : Buf UInt64 n := Buf.ofFn n (fun i => ((i.val * 7919 % 100003).toFloat / 100 - 300).toBits) h
    for (nome, k) in [("ceil", 0), ("floor", 2), ("truncate", 4)] do
      let x := laco k todos h
      let y := laco (k + 1) todos h
      let mut dif := 0
      for i in List.finRange n do
        if (Float.ofBits (x.get i)).toBits != (Float.ofBits (y.get i)).toBits then dif := dif + 1
      let mut t := #[]
      for q in [k, k + 1] do
        let mut melhor := 1000000000
        for r in [0:25] do
          let t0 ← IO.monoNanosNow
          let o := laco q comuns h
          if o.get ⟨r % n, Nat.mod_lt _ (by decide)⟩ == 12345 then IO.println ""
          let t1 ← IO.monoNanosNow
          melhor := min melhor (t1 - t0)
        t := t.push ((melhor / 10000).toFloat / 100)
      IO.println s!"{nome}: diferentes={dif} de {n}; hoje {t[0]!} ms, nos bits {t[1]!} ms"
