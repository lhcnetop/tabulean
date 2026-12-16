import Tests.ApiBench.Comum

/-! Alocações de tamanho conhecido, para conferir `bench.py run --memoria`: `api-bench calibra - - [reps]`.
O lado do polars está em `scripts/bench_mem.py`. -/

namespace Calibra

/-- `mb` milhões de bytes, todos escritos. Depende de `k` para não ser calculado uma vez só. -/
@[noinline] def bloco (mb k : Nat) : ByteArray := ByteArray.replicate (mb * 1000000) (k + 1).toUInt8

/-- Fica com `b`; `a` tem de estar vivo até aqui. -/
@[noinline] def solta (a b : ByteArray) : ByteArray := if a.size == b.size then a else b

def dois (a b k : Nat) : ByteArray :=
  let x := bloco a k
  solta x (bloco b (k + x.size))

def main (args : List String) : IO UInt32 := do
  let reps := ((args.drop 2).head?.bind String.toNat?).getD 5
  let tam := fun (b : ByteArray) => (b.size, (0 : Float))
  medir "cal_fica" reps (fun k => bloco 400 k) tam
  medir "cal_temp" reps (fun k => dois 300 200 k) tam
  if ← pedida "cal_lixo" then
    let lixo ← IO.mkRef (bloco 600 args.length)
    if (← lixo.get).size == 1 then IO.println ""
    lixo.set .empty
    medir "cal_lixo" reps (fun k => bloco 400 k) tam
  medir "cal_curto" reps (fun k => dois 20 10 k) tam
  return 0

end Calibra
