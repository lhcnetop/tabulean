import Tabulean.Compute.GroupBy
import Tabulean.Compute.Filter

/-! # Tabela hash encadeada: pares do join e 1ª ocorrência de cada linha

Cada balde guarda uma lista ligada de entradas; a entrada `s` (`s ≥ 1`; `0` = fim) aponta para
uma entrada **menor** (`chainL`). Com isso a busca termina sem contador de passos e a prova só
precisa de um fato: a cadeia do balde `b` são as entradas cujo hash cai em `b`, da mais nova para
a mais velha (`Proof/Chain.lean`). Colisões custam comparações, nunca o resultado.

* **Join** (`Right`): as linhas da direita entram da última para a primeira, uma entrada por
  linha (a entrada `s` é a linha `n - s`). A cadeia percorre as linhas em ordem crescente, que é
  a ordem de saída do join, mesmo com chaves repetidas. A sondagem (`pairsGo`) é paralela.
* **1ª ocorrência** (`firstsGo`): só entram linhas ainda não vistas. Em paralelo, cada tarefa
  cuida das linhas de uma parte do espaço de hashes e as partes não se cruzam.

Custo do encadeamento: se uma chave muito repetida à direita divide o balde com outra chave,
cada busca da outra percorre as repetições. Com uma entrada ou mais de balde por linha isso é raro. -/

namespace Tabulean
open Raw

namespace Chain

/-- Espalha os bits de `k`. São duas multiplicações porque em `Hash.mix` os bits baixos se
cancelam (as duas metades da constante terminam em `01`), o que aqui alongaria as cadeias. -/
@[inline] def mix (k : UInt64) : UInt64 :=
  let h := k * 0x9E3779B97F4A7C15
  let h := (h ^^^ (h >>> 32)) * 0xD6E8FEB86659FD93
  h ^^^ (h >>> 32)

@[inline] def slot (mask : USize) (h : UInt64) : USize := (mix h).toUSize &&& mask

/-- Número de baldes para `n` entradas: potência de 2, entre 16 e 2^29. -/
def buckets (n : Nat) : Nat := max 1 (min (max n 16).nextPowerOfTwo (2 ^ 29))

theorem buckets_pos (n : Nat) : 0 < buckets n := by unfold buckets; omega

theorem buckets_lt (n : Nat) : buckets n * 4 < USize.size := by
  have := USize.le_size; unfold buckets; omega

/-! ## Join -/

/-- Lado direito: `head` (um `u32` por balde) e `next` (um `u32` por linha). -/
structure Right where
  head : ByteArray
  next : ByteArray
  mask : USize

/-- Insere as linhas `k-1, …, 0`. -/
@[specialize] def insertGo {n : Nat} (valid : Fin n → Bool) (hash : Fin n → UInt64) (mask nU : USize)
    (hn : nU.toNat ≤ n) (k : USize) (head next : ByteArray) : ByteArray × ByteArray :=
  if h : 0 < k ∧ k ≤ nU then
    have h1 : (k - 1).toNat = k.toNat - 1 := by
      have := USize.lt_iff_toNat_lt.mp h.1
      rw [USize.toNat_sub_of_le _ _ (USize.le_iff_toNat_le.mpr (by simp at this ⊢; omega))]; simp
    have h0 : 0 < k.toNat := by simpa using USize.lt_iff_toNat_lt.mp h.1
    have hr : (k - 1).toNat < n := by have := USize.le_iff_toNat_le.mp h.2; omega
    let r := k - 1
    let fr : Fin n := ⟨r.toNat, hr⟩
    if valid fr then
      let b := slot mask (hash fr)
      -- lê antes de escrever: senão `head` fica compartilhado e é copiado a cada linha
      let old := rd32 head b
      insertGo valid hash mask nU hn r (wr32 head b (nU - r).toUInt32) (wr32 next r old)
    else insertGo valid hash mask nU hn r head next
  else (head, next)
termination_by k.toNat
decreasing_by all_goals (show (k - 1).toNat < k.toNat; omega)

@[specialize] def build {n : Nat} (valid : Fin n → Bool) (hash : Fin n → UInt64) (M : Nat) (h : n < USize.size) : Right :=
  let mask := USize.ofNat (M - 1)
  let nU := USize.ofNat n
  let (head, next) := insertGo valid hash mask nU (Nat.le_of_eq (toNat_ofNat_lt h)) nU (zeros32 M) (zeros32 n)
  { head, next, mask }

/-- Próxima entrada da cadeia; sempre menor que `s`. -/
@[inline] def Right.step (R : Right) (r s : USize) : USize :=
  let s' := (rd32 R.next r).toUSize
  if s' < s then s' else 0

theorem Right.step_lt (R : Right) (r s : USize) (hs : 0 < s.toNat) : (R.step r s).toNat < s.toNat := by
  unfold Right.step
  simp only
  split
  · rename_i h; exact USize.lt_iff_toNat_lt.mp h
  · simpa using hs

theorem pos_of_sub_lt (nU s : USize) (h : nU - s < nU) : 0 < s.toNat := by
  rcases Nat.eq_zero_or_pos s.toNat with h0 | h0
  · have : s = 0 := USize.toNat_inj.mp (by simpa using h0)
    subst this; simp at h
  · exact h0

/-- Entrada inicial da linha esquerda de chave `k`. -/
@[inline] def Right.start (R : Right) (valid : Bool) (h : UInt64) : USize :=
  if valid then (rd32 R.head (slot R.mask h)).toUSize else 0

/-- Pares das linhas `[i, hi)`: a linha `i` está na entrada `s` da cadeia, com chave `k`; `hit` diz
se já teve par. Sem par, sai `(i, miss)`, se houver `miss` (left join). `valid` recebe o hash da chave: se o calculasse de
novo, o compilador criaria um objeto por linha. -/
@[specialize] def pairsGo {K E : Type} {nl nr : Nat} (R : Right) (valid : Fin nl → UInt64 → Bool) (key : Fin nl → K)
    (hash : K → UInt64) (same : K → Fin nr → Bool) (inj : Fin nr → E) (miss : Option E)
    (nU : USize) (hn : nU.toNat ≤ nr) (hi : USize) (hhi : hi.toNat ≤ nl) (i : USize) (h : i < hi) (k : K) (s : USize) (hit : Bool)
    (li : Array (Fin nl)) (ri : Array E) : Array (Fin nl) × Array E :=
  have hi' : i.toNat < nl := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hhi
  let r := nU - s
  if hr : r < nU then
    let fr : Fin nr := ⟨r.toNat, Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hr) hn⟩
    if same k fr then
      pairsGo R valid key hash same inj miss nU hn hi hhi i h k (R.step r s) true (li.push ⟨i.toNat, hi'⟩) (ri.push (inj fr))
    else pairsGo R valid key hash same inj miss nU hn hi hhi i h k (R.step r s) hit li ri
  else
    let j := i + 1
    match miss, hit with
    | some e, false =>
      if hj : j < hi then
        let fj : Fin nl := ⟨j.toNat, Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hj) hhi⟩
        let k := key fj
        let c := hash k
        pairsGo R valid key hash same inj miss nU hn hi hhi j hj k (R.start (valid fj c) c) false
          (li.push ⟨i.toNat, hi'⟩) (ri.push e)
      else (li.push ⟨i.toNat, hi'⟩, ri.push e)
    | _, _ =>
      if hj : j < hi then
        let fj : Fin nl := ⟨j.toNat, Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hj) hhi⟩
        let k := key fj
        let c := hash k
        pairsGo R valid key hash same inj miss nU hn hi hhi j hj k (R.start (valid fj c) c) false li ri
      else (li, ri)
termination_by (nl - i.toNat, s.toNat)
decreasing_by
  · exact Prod.Lex.right _ (R.step_lt _ _ (pos_of_sub_lt nU s hr))
  · exact Prod.Lex.right _ (R.step_lt _ _ (pos_of_sub_lt nU s hr))
  · exact Prod.Lex.left _ _ (by show nl - (i + 1).toNat < _; rw [usize_toNat_succ i hi h]; omega)
  · exact Prod.Lex.left _ _ (by show nl - (i + 1).toNat < _; rw [usize_toNat_succ i hi h]; omega)

/-- Pares das linhas `[lo, hi)`. -/
@[specialize] def pairsRange {K E : Type} {nl nr : Nat} (R : Right) (valid : Fin nl → UInt64 → Bool) (key : Fin nl → K)
    (hash : K → UInt64) (same : K → Fin nr → Bool) (inj : Fin nr → E) (miss : Option E)
    (hr : nr < USize.size) (hl : nl < USize.size) (lo hi : Nat) : Array (Fin nl) × Array E :=
  let hi := min hi nl
  if h : lo < hi then
    have hhi : (USize.ofNat hi).toNat = hi := toNat_ofNat_lt (by omega)
    have hlo : (USize.ofNat lo).toNat = lo := toNat_ofNat_lt (by omega)
    let f : Fin nl := ⟨lo, by omega⟩
    let k := key f
    let c := hash k
    pairsGo R valid key hash same inj miss (USize.ofNat nr) (Nat.le_of_eq (toNat_ofNat_lt hr)) (USize.ofNat hi)
      (by omega) (USize.ofNat lo) (USize.lt_iff_toNat_lt.mpr (by omega)) k (R.start (valid f c) c) false
      (Array.emptyWithCapacity (hi - lo)) (Array.emptyWithCapacity (hi - lo))
  else (#[], #[])

/-- Todos os pares: um intervalo só com uma tarefa, senão blocos em `T` tarefas. -/
@[specialize] def pairs {K E : Type} {nl nr : Nat} (R : Right) (valid : Fin nl → UInt64 → Bool) (key : Fin nl → K)
    (hash : K → UInt64) (same : K → Fin nr → Bool) (inj : Fin nr → E) (miss : Option E)
    (hr : nr < USize.size) (hl : nl < USize.size) (T : Nat) : Array (Fin nl) × Array E :=
  if T ≤ 1 then pairsRange R valid key hash same inj miss hr hl 0 nl
  else parCombine (nBlocks nl) (fun b => pairsRange R valid key hash same inj miss hr hl (b.val * blockSize) ((b.val + 1) * blockSize))
    (fun a b => (a.1 ++ b.1, a.2 ++ b.2)) (#[], #[]) T

/-- Alguma linha direita da cadeia `s` satisfaz `p`? -/
@[specialize] def anyGo {nr : Nat} (R : Right) (p : Fin nr → Bool) (nU : USize) (hn : nU.toNat ≤ nr) (s : USize) : Bool :=
  let r := nU - s
  if hr : r < nU then
    if p ⟨r.toNat, Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hr) hn⟩ then true
    else anyGo R p nU hn (R.step r s)
  else false
termination_by s.toNat
decreasing_by exact R.step_lt _ _ (pos_of_sub_lt nU s hr)

/-! ## 1ª ocorrência -/

/-- Alguma entrada da cadeia `s` satisfaz `p`? A entrada `s` é a linha `firsts[s-1]`. -/
@[specialize] def seen {n : Nat} (p : Fin n → Bool) (firsts : Array (Fin n)) (next : Array Nat) (s : Nat) : Bool :=
  if h : 0 < s ∧ s - 1 < firsts.size then
    if p (firsts[s - 1]'h.2) then true
    else
      if hs : next.getD (s - 1) 0 < s then seen p firsts next (next.getD (s - 1) 0) else false
  else false
termination_by s
decreasing_by simpa using hs

/-- Linhas de `[i, hi)` que passam em `mine` e não são iguais a nenhuma anterior. -/
@[specialize] def firstsGo {n : Nat} (hash : Fin n → UInt64) (mine : Fin n → Bool) (same : Fin n → Fin n → Bool)
    (mask : USize) (hi : USize) (hhi : hi.toNat ≤ n) (i : USize) (head : ByteArray) (firsts : Array (Fin n)) (next : Array Nat) :
    Array (Fin n) :=
  if h : i < hi then
    let fi : Fin n := ⟨i.toNat, Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hhi⟩
    if mine fi then
      let b := slot mask (hash fi)
      let s := (rd32 head b).toNat
      if seen (fun r => same r fi) firsts next s then
        firstsGo hash mine same mask hi hhi (i + 1) head firsts next
      else
        firstsGo hash mine same mask hi hhi (i + 1) (wr32 head b (UInt32.ofNat (firsts.size + 1))) (firsts.push fi) (next.push s)
    else firstsGo hash mine same mask hi hhi (i + 1) head firsts next
  else firsts
termination_by n - i.toNat
decreasing_by all_goals (rw [usize_toNat_succ i hi h]; have := USize.lt_iff_toNat_lt.mp h; omega)

/-- Parte `t` de `T` do espaço de hashes (usa bits que `slot` não usa). -/
@[inline] def part (T : UInt64) (h : UInt64) : UInt64 := (mix h >>> 33) % T

@[specialize] def firstsPart {n : Nat} (hash : Fin n → UInt64) (same : Fin n → Fin n → Bool) (M : Nat) (h : n < USize.size)
    (T t : Nat) : Array (Fin n) :=
  firstsGo hash (fun i => part (UInt64.ofNat T) (hash i) == UInt64.ofNat t) same (USize.ofNat (M - 1)) (USize.ofNat n)
    (Nat.le_of_eq (toNat_ofNat_lt h)) 0 (zeros32 M) #[] #[]

/-- Marca com `1` as posições de `xs`. -/
def mark {n : Nat} (xs : Array (Fin n)) (a : ByteArray) : ByteArray := xs.foldl (fun a i => W8.write a i.val 1) a

/-- Linhas que são a 1ª ocorrência, em ordem. -/
@[specialize] def firsts {n : Nat} (hash : Fin n → UInt64) (same : Fin n → Fin n → Bool) (h : n < USize.size) (T : Nat) :
    Array (Fin n) :=
  if T ≤ 1 then
    firstsGo hash (fun _ => true) same (USize.ofNat (buckets n - 1)) (USize.ofNat n)
      (Nat.le_of_eq (toNat_ofNat_lt h)) 0 (zeros32 (buckets n)) #[] #[]
  else
    let T := min T 1024
    let M := buckets (n / T)
    let ts : Array (Task (Array (Fin n))) := Array.ofFn (n := T) fun t => Task.spawn fun _ => firstsPart hash same M h T t.val
    let m := ts.foldl (fun a t => mark t.get a) (ByteArray.replicate n 0)
    DataFrame.selIdxT n (fun i => W8.read m i.val == 1) T

end Chain
end Tabulean
