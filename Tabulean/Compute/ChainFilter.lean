import Tabulean.Compute.ChainOne

/-! # Um mapa de bits dos hashes, para descartar linhas sem par

`marcas` liga um bit por hash, com ao menos 16 bits por linha. Um bit ligado por engano custa uma busca; o contrário não acontece
(`tem_marcas`). Serve aos dois lados do join: `ChainSide.lean` marca a esquerda, quando ela é bem menor, e aqui se marca a direita.

**Por que marcar a direita.** Na tabela (`Chain.build`), cerca de metade dos baldes tem alguma linha. Quando quase nenhuma linha esquerda tem
par, saber se o balde está vazio é um desvio que o processador erra a toda hora, e isso custa mais que o hash e a leitura juntos. O mapa
responde antes, e quase sempre a mesma coisa: o desvio fica previsível.

Ele só vale quando poucas linhas têm par. `poucas` olha 1024 linhas, espalhadas, e decide. A decisão não muda o resultado: tirar da busca
linhas sem par não muda os pares de ninguém (`matchesOf_and`). -/

namespace Tabulean
open Raw

namespace Chain
variable {K : Type} {nl nr : Nat}

/-! ## O mapa de bits -/

/-- O bit de um hash na palavra dele. Os 6 bits usados não entram em `slot`. -/
@[inline] def bit (h : UInt64) : UInt64 := (1 : UInt64) <<< (mix h >>> 58)

/-- Marca o hash `h`. -/
@[inline] def marca (mask : USize) (a : ByteArray) (h : UInt64) : ByteArray :=
  let w := slot mask h
  let x := rd64 a w
  wr64 a w (x ||| bit h)

/-- O hash `h` está marcado? -/
@[inline] def tem (mask : USize) (a : ByteArray) (h : UInt64) : Bool := rd64 a (slot mask h) &&& bit h == bit h

/-- Palavras do mapa: ao menos 16 bits por linha, até 2^30 bits. -/
def palavras (n : Nat) : Nat := min (buckets (n / 4)) (2 ^ 24)

/-- O mapa dos hashes das linhas em que `valid` vale. -/
@[specialize] def marcas {n : Nat} (valid : Fin n → Bool) (hash : Fin n → UInt64) : ByteArray :=
  -- fora do laço: calcular a potência de 2 custa mais que marcar uma linha
  let mask := USize.ofNat (palavras n - 1)
  foldR (fun a i => if valid i then marca mask a (hash i) else a) 0 n (zeros64 (palavras n))

theorem or_tem (x b : UInt64) : (x ||| b) &&& b = b := by
  apply UInt64.eq_of_toBitVec_eq
  ext i
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, BitVec.getElem_and, BitVec.getElem_or]
  cases x.toBitVec[i] <;> cases b.toBitVec[i] <;> rfl

theorem or_mantem (x b c : UInt64) (h : x &&& c = c) : (x ||| b) &&& c = c := by
  have h := congrArg UInt64.toBitVec h
  apply UInt64.eq_of_toBitVec_eq
  ext i hi
  have h := congrArg (fun v : BitVec 64 => v[i]) h
  simp only [UInt64.toBitVec_and, UInt64.toBitVec_or, BitVec.getElem_and, BitVec.getElem_or] at h ⊢
  revert h
  cases x.toBitVec[i] <;> cases b.toBitVec[i] <;> cases c.toBitVec[i] <;> simp

theorem palavras_pos (n : Nat) : 0 < palavras n := by have := buckets_pos (n / 4); unfold palavras; omega

theorem palavras_lt (n : Nat) : palavras n * 8 < USize.size := by have := USize.le_size; unfold palavras; omega

theorem slot_palavras (n : Nat) (h : UInt64) : (slot (USize.ofNat (palavras n - 1)) h).toNat * 8 + 8 ≤ palavras n * 8 := by
  have := palavras_lt n
  have := slot_lt (palavras n) (palavras_pos n) (by omega) h
  omega

/-- **Toda linha marcada é achada.** -/
theorem tem_marcas {n : Nat} (valid : Fin n → Bool) (hash : Fin n → UInt64) (i : Fin n) (hi : valid i = true) :
    tem (USize.ofNat (palavras n - 1)) (marcas valid hash) (hash i) = true := by
  have hp := palavras_lt n
  have key : ∀ (l : List (Fin n)) (a : ByteArray), a.size = palavras n * 8 →
      ∀ h, (tem (USize.ofNat (palavras n - 1)) a h = true ∨ ∃ j ∈ l, valid j = true ∧ hash j = h) →
        tem (USize.ofNat (palavras n - 1)) (l.foldl (fun a i => if valid i then marca (USize.ofNat (palavras n - 1)) a (hash i) else a) a) h = true := by
    intro l
    induction l with
    | nil =>
      intro a _ h hh
      rcases hh with hh | ⟨_, hj, _⟩
      · exact hh
      · cases hj
    | cons x l ih =>
      intro a ha h hh
      rw [List.foldl_cons]
      have hx := slot_palavras n (hash x)
      refine ih _ (by split <;> simp [marca, ha]) h ?_
      by_cases hv : valid x = true
      · rw [ite_eq_left hv]
        have velho : tem (USize.ofNat (palavras n - 1)) a h = true → tem (USize.ofNat (palavras n - 1)) (marca (USize.ofNat (palavras n - 1)) a (hash x)) h = true := by
          intro h1
          unfold tem marca at *
          rw [beq_iff_eq] at h1 ⊢
          by_cases e : slot (USize.ofNat (palavras n - 1)) (hash x) = slot (USize.ofNat (palavras n - 1)) h
          · rw [← e] at h1 ⊢
            rw [rd64_wr64_self _ _ _ (by omega) (by omega)]
            exact or_mantem _ _ _ h1
          · rw [rd64_wr64_ne _ _ _ _ (by omega) e]; exact h1
        rcases hh with hh | ⟨j, hj, hvj, e⟩
        · exact .inl (velho hh)
        · rcases List.mem_cons.mp hj with rfl | hj
          · refine .inl ?_
            rw [← e]
            unfold tem marca
            rw [beq_iff_eq, rd64_wr64_self _ _ _ (by omega) (by omega)]
            exact or_tem _ _
          · exact .inr ⟨j, hj, hvj, e⟩
      · rw [ite_eq_right hv]
        rcases hh with hh | ⟨j, hj, hvj, e⟩
        · exact .inl hh
        · rcases List.mem_cons.mp hj with rfl | hj
          · exact absurd hvj hv
          · exact .inr ⟨j, hj, hvj, e⟩
  unfold marcas
  simp only
  rw [foldR_full]
  exact key _ _ (by simp) _ (.inr ⟨i, List.mem_finRange i, hi, rfl⟩)

/-! ## Quando poucas linhas têm par -/

/-- `p` vale em menos de um quarto de 1024 linhas espalhadas? -/
@[specialize] def poucas (p : Fin nl → Bool) : Bool :=
  let step := nl / 1024
  -- o desvio dentro do passo evita que uma repetição regular das chaves engane a amostra
  foldR (n := 1024) (fun (a : UInt32) j =>
    let i := j.val * step + j.val * 7919 % max step 1
    if h : i < nl then (if p ⟨i, h⟩ then a + 1 else a) else a) 0 1024 0 < 256

/-- **Tirar linhas sem par não muda os pares.** -/
theorem matchesOf_and (validL p : Fin nl → Bool) (key : Fin nl → K) (validR : Fin nr → Bool) (same : K → Fin nr → Bool)
    (h : ∀ i r, validL i = true → validR r = true → same (key i) r = true → p i = true) (i : Fin nl) :
    matchesOf (fun i => validL i && p i) key validR same i = matchesOf validL key validR same i := by
  unfold matchesOf
  show (if (validL i && p i) = true then _ else _) = _
  cases hv : validL i with
  | false => rfl
  | true =>
    cases hp : p i with
    | true => rfl
    | false =>
      show [] = List.filter _ _
      refine (List.filter_eq_nil_iff.mpr fun r _ hr => ?_).symm
      rw [Bool.and_eq_true] at hr
      rw [h i r hv hr.1 hr.2] at hp; cases hp

/-- O mapa dos hashes da direita, ou vazio se ele não compensa: a esquerda é pequena, ou muitas linhas dela têm par (`par`). -/
@[inline] def filtro (quer : Bool) (par : Fin nl → Bool) (validR : Fin nr → Bool) (hashR : Fin nr → UInt64) : ByteArray :=
  if quer && 65536 ≤ nl && decide (2 * nr ≤ nl) then
    if poucas par then marcas validR hashR else .empty
  else .empty

/-- A linha de hash `h` pode ter par? Sem mapa, sempre. -/
@[inline] def pode (usa : Bool) (mask : USize) (a : ByteArray) (h : UInt64) : Bool := !usa || tem mask a h

/-- **O mapa não descarta linha com par.** -/
theorem matchesOf_pode (quer : Bool) (par : Fin nl → Bool) (validL : Fin nl → Bool) (key : Fin nl → K) {hash : K → UInt64} {validR : Fin nr → Bool}
    {hashR : Fin nr → UInt64} {same : K → Fin nr → Bool} (S : Sides validR hashR hash same) (i : Fin nl) :
    matchesOf (fun i => validL i && pode ((filtro quer par validR hashR).size != 0) (USize.ofNat (palavras nr - 1)) (filtro quer par validR hashR)
      (hash (key i))) key validR same i = matchesOf validL key validR same i := by
  refine matchesOf_and validL _ key validR same (fun i r _ hr hs => ?_) i
  unfold filtro pode
  split
  · split
    · have := tem_marcas validR hashR r hr
      rw [S.hash_eq _ _ hs] at this
      rw [this, Bool.or_true]
    · rfl
  · rfl

end Chain
end Tabulean
