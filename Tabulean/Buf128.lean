import Tabulean.Buf
import Tabulean.Int128

/-! # Buffer de inteiros de 128 bits

Dois buffers de 64 bits, um com as palavras baixas e outro com as altas: 16 bytes por valor, e cada buffer só precisa de
`n · 8 < USize.size`, a mesma condição das outras colunas. O Arrow e o Parquet guardam os 16 bytes de cada valor juntos; a cópia para
esse formato é feita na saída. -/

namespace Tabulean

structure Buf128 (n : Nat) where
  lo : Buf UInt64 n
  hi : Buf UInt64 n

namespace Buf128
variable {n : Nat}

@[inline] def get (b : Buf128 n) (i : Fin n) : I128 := ⟨b.lo.get i, (b.hi.get i).toInt64⟩

/-- Constrói a partir de uma função. -/
@[inline] def ofFn (n : Nat) (f : Fin n → I128) (h : n * 8 < USize.size) : Buf128 n :=
  ⟨Buf.ofFn n (fun i => (f i).lo) h, Buf.ofFn n (fun i => (f i).hi.toUInt64) h⟩

@[simp] theorem get_ofFn (n : Nat) (f : Fin n → I128) (h) (i : Fin n) : (ofFn n f h).get i = f i := by
  simp only [get, ofFn, Buf.get_ofFn, Int64.toInt64_toUInt64]

@[inline] def gather {m : Nat} (b : Buf128 n) (idx : Fin m → Fin n) (h : m * 8 < USize.size) : Buf128 m :=
  ⟨b.lo.gather idx h, b.hi.gather idx h⟩

@[simp] theorem get_gather {m : Nat} (b : Buf128 n) (idx : Fin m → Fin n) (h) (i : Fin m) :
    (b.gather idx h).get i = b.get (idx i) := by
  simp only [get, gather, Buf.get_gather]

end Buf128
end Tabulean
