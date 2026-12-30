import Estudo.Vistas

/-! `estudo-pedacos [n] [reps]`: uma conta que alimenta uma soma, com 1 e 16 tarefas:
junta (hoje: a conta vira uma coluna inteira), pedaços (a soma lê os blocos já calculados, sem juntar) e direto (a soma faz a conta: só o teto).
Depois os casos ruins: leitura fora de ordem, pedaços pequenos, vista contra cópia. -/
open Tabulean Tabulean.Estudo

abbrev B : Nat := blockSize

@[noinline] def col (n : Nat) (h : n * 8 < USize.size) (k : Nat) : Buf UInt64 n :=
  Buf.ofFn n (fun i => (Float.ofNat ((i.val * (2 * k + 3)) % 1000) * 0.25).toBits) h

@[inline] def conta (a b c : UInt64) : UInt64 := (Float.ofBits a * (1.0 - Float.ofBits b) + Float.ofBits c).toBits

/-- Soma de um bloco, na ordem. -/
@[specialize] def somaIx (m : Nat) (f : (k : USize) → k.toNat < m → UInt64) (mU : USize) (hm : mU.toNat = m) (k : USize) (s : Float) : Float :=
  if h : k < mU then somaIx m f mU hm (k + 1) (s + Float.ofBits (f k (hm ▸ USize.lt_iff_toNat_lt.mp h))) else s
termination_by m - k.toNat
decreasing_by have := USize.lt_iff_toNat_lt.mp h; rw [usize_toNat_succ k mU h]; omega

@[specialize] def soma (m : Nat) (hm : m < USize.size) (f : (k : USize) → k.toNat < m → UInt64) : Float :=
  somaIx m f (USize.ofNat m) (toNat_ofNat_lt hm) 0 0

theorem le {n : Nat} (b : Fin (nBlocks n)) : b.val * B + min B (n - b.val * B) ≤ n := by
  have := b.isLt; unfold nBlocks blockSize at this; unfold B blockSize; omega

@[noinline] def junta {n : Nat} (h : n * 8 < USize.size) (a b c : Buf UInt64 n) (T : Nat) : Float :=
  let r := Buf.ofFnT n (fun i => conta (a.get i) (b.get i) (c.get i)) h T
  ((lanes (nBlocks n) T) fun q => soma (min B (n - q.val * B)) (by omega) fun k hk =>
    r.getOff (q.val * B) (USize.ofNat (q.val * B)) rfl k (by have := le q; omega)).foldl (fun s t => s + t.get) 0

@[inline] def bloco {n : Nat} (h : n * 8 < USize.size) (a b c : Buf UInt64 n) (q : Fin (nBlocks n)) : (m : Nat) × Buf UInt64 m :=
  ⟨_, Buf.ofFnAt (fun i => conta (a.get i) (b.get i) (c.get i)) (q.val * B) (min B (n - q.val * B)) (le q) h⟩

@[inline] def somaB (p : (m : Nat) × Buf UInt64 m) : Float :=
  if hm : p.1 < USize.size then soma p.1 hm fun k hk => p.2.getOff 0 (USize.ofNat 0) rfl k (by omega) else 0

/-- Dois estágios: todos os pedaços, e depois a soma. -/
@[noinline] def pedacos {n : Nat} (h : n * 8 < USize.size) (a b c : Buf UInt64 n) (T : Nat) : Float :=
  let ps := lanes (nBlocks n) T (bloco h a b c)
  (ps.map fun t => t.map somaB).foldl (fun s t => s + t.get) 0

@[noinline] def direto {n : Nat} (h : n * 8 < USize.size) (a b c : Buf UInt64 n) (T : Nat) : Float :=
  ((lanes (nBlocks n) T) fun q => soma (min B (n - q.val * B)) (by omega) fun k hk =>
    have := le q
    let o := q.val * B
    conta (a.getOff o (USize.ofNat o) rfl k (by omega)) (b.getOff o (USize.ofNat o) rfl k (by omega)) (c.getOff o (USize.ofNat o) rfl k (by omega))).foldl
      (fun s t => s + t.get) 0

/-- Pedaços de tamanho `p`, para as leituras soltas. -/
@[noinline] def parte {n : Nat} (a : Buf UInt64 n) (p : Nat) : Array ((m : Nat) × Buf UInt64 m) :=
  (Array.range ((n + p - 1) / p)).map fun q => ⟨min p (n - q * p), if h : q * p + min p (n - q * p) ≤ n then a.slice (q * p) _ h else Buf.ofFn _ (fun _ => 0) (by
    have := a.lt_usize; rw [a.size_eq] at this; exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) this)⟩

@[noinline] def soltaJunta {n m : Nat} (hn : 0 < n) (a : Buf UInt64 n) (ix : Buf UInt32 m) (hm : m * 8 < USize.size) (T : Nat) : Buf UInt64 m :=
  Buf.ofFnBy 8192 m (fun j => a.get (selAt hn ix j)) hm T

@[noinline] def soltaPedacos {m : Nat} (ps : Array ((m : Nat) × Buf UInt64 m)) (p : Nat) (ix : Buf UInt32 m) (hm : m * 8 < USize.size) (T : Nat) : Buf UInt64 m :=
  let lg := USize.ofNat p.log2
  let msk := USize.ofNat (p - 1)
  Buf.ofFnBy 8192 m (fun j =>
    let i := (ix.get j).toUSize
    let q := i >>> lg
    if h : q.toNat < ps.size then
      let r := ps[q]
      let k := i &&& msk
      if h2 : k.toNat < r.1 then r.2.getOff 0 (USize.ofNat 0) rfl k (by omega) else 0
    else 0) hm T

/-- Pedaços de tamanhos diferentes: o começo de cada um num array, com busca binária. -/
@[noinline] def soltaBusca {m : Nat} (ps : Array ((m : Nat) × Buf UInt64 m)) (ini : Array UInt32) (ix : Buf UInt32 m) (hm : m * 8 < USize.size) (T : Nat) : Buf UInt64 m :=
  Buf.ofFnBy 8192 m (fun j =>
    let i := ix.get j
    let q := busca ini i 32 0 ini.size
    if h : q < ps.size then
      let r := ps[q]
      let k := (i - ini.getD q 0).toNat
      if h2 : k < r.1 then r.2.get ⟨k, h2⟩ else 0
    else 0) hm T
where
  busca (ini : Array UInt32) (i : UInt32) : Nat → Nat → Nat → Nat
    | 0, lo, _ => lo
    | f + 1, lo, hi => if lo + 1 < hi then let md := (lo + hi) / 2; if ini.getD md 0 ≤ i then busca ini i f md hi else busca ini i f lo md else lo

def mede (k : Nat) (f : Unit → UInt64) : IO (Float × UInt64) := do
  let mut best := 1e18
  let mut s := 0
  for _ in [0:k] do
    let t0 ← IO.monoNanosNow
    let x ← (fun _ => pure (f ()) : Unit → IO UInt64) ()
    let t1 ← IO.monoNanosNow
    s := x
    best := min best ((t1 - t0).toFloat / 1e6)
  return (best, s)

def olha {n : Nat} (b : Buf UInt64 n) : UInt64 := if h : 0 < n then b.get ⟨0, h⟩ + b.get ⟨n / 2, by omega⟩ + b.get ⟨n - 1, by omega⟩ else 0

def main (args : List String) : IO Unit := do
  let n := (args[0]?.bind String.toNat?).getD 10000000
  let reps := (args[1]?.bind String.toNat?).getD 7
  if h : n * 8 < USize.size ∧ 0 < n then
    let a := col n h.1 1; let b := col n h.1 2; let c := col n h.1 3
    for T in [1, 16] do
      let (t1, s1) ← mede reps fun _ => (junta h.1 a b c T).toBits
      let (t2, s2) ← mede reps fun _ => (pedacos h.1 a b c T).toBits
      let (t3, s3) ← mede reps fun _ => (direto h.1 a b c T).toBits
      if s1 != s2 || s1 != s3 then throw (IO.userError "somas diferentes")
      IO.println s!"conta e soma, {n} linhas, {T} tarefas: junta {t1}; pedacos {t2}; direto {t3}"
    let ix : Buf UInt32 n := Buf.ofFn n (fun i => UInt32.ofNat (i.val * 1000003 % n)) (by have := h.1; show n * 4 < _; omega)
    let seq : Buf UInt32 n := Buf.ofFn n (fun i => UInt32.ofNat i.val) (by have := h.1; show n * 4 < _; omega)
    for (nome, ix) in [("em ordem", seq), ("fora de ordem", ix)] do
      for T in [1, 16] do
        let (t1, s1) ← mede 3 fun _ => olha (soltaJunta h.2 a ix h.1 T)
        let mut linha := s!"leitura solta {nome}, {T} tarefas: inteira {t1}"
        for p in [1048576, 65536, 1024] do
          let ps := parte a p
          let ini := (Array.range ps.size).map fun q => UInt32.ofNat (q * p)
          let (t2, s2) ← mede 3 fun _ => olha (soltaPedacos ps p ix h.1 T)
          let (t3, s3) ← mede 3 fun _ => olha (soltaBusca ps ini ix h.1 T)
          if s1 != s2 || s1 != s3 then throw (IO.userError "leituras diferentes")
          linha := linha ++ s!"; pedacos de {p}: {t2}, com busca {t3}"
        IO.println linha
        (← IO.getStdout).flush
