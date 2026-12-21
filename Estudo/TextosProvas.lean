/-! # Estudo C: textos comprimidos, o que está provado

Tudo aqui é sobre listas de bytes. Os laços de `Estudo/Textos.lean`, que são os medidos, não estão ligados a estas definições por prova:
`Estudo/BenchTextos.lean` confere os resultados deles com os da biblioteca. -/

namespace Estudo.Txt

/-! ## Qualquer codificação que se desfaz -/

structure Codec (α β : Type) where
  enc : α → β
  dec : β → α
  dec_enc : ∀ s, dec (enc s) = s

/-- Toda função serve: basta abrir antes. -/
theorem Codec.lift {α β γ : Type} (c : Codec α β) (f : α → γ) (s : α) : (f ∘ c.dec) (c.enc s) = f s := by simp [c.dec_enc]

/-- **Chaves nos códigos**: com a mesma tabela, códigos iguais são textos iguais. Basta para `group_by`, `join` e igualdade. -/
theorem Codec.eq_iff {α β : Type} (c : Codec α β) (s t : α) : c.enc s = c.enc t ↔ s = t :=
  ⟨fun h => by have := congrArg c.dec h; simpa [c.dec_enc] using this, fun h => h ▸ rfl⟩

/-! ## C0 e C1: o texto como número

Cada byte vira um código de `1` a `B - 1`, e o texto, um número de `L` algarismos na base `B`, alinhado à esquerda e completado com zeros.
Com `B = 2 ^ w` são `w` bits por byte; nada exige que `B` seja potência de 2. -/

def num (B : Nat) : (L : Nat) → List Nat → Nat
  | 0, _ => 0
  | _ + 1, [] => 0
  | L + 1, c :: cs => c * B ^ L + num B L cs

/-- Os algarismos até o primeiro zero. -/
def alg (B : Nat) : (L : Nat) → Nat → List Nat
  | 0, _ => []
  | L + 1, x => if x / B ^ L = 0 then [] else x / B ^ L :: alg B L (x % B ^ L)

/-- Os códigos servem: nenhum é zero, todos são menores que `B` e cabem em `L` algarismos. -/
def Serve (B L : Nat) (cs : List Nat) : Prop := cs.length ≤ L ∧ ∀ c ∈ cs, 0 < c ∧ c < B

theorem Serve.tail {B L c cs} (h : Serve B (L + 1) (c :: cs)) : Serve B L cs :=
  ⟨by have := h.1; simp only [List.length_cons] at this; omega, fun x hx => h.2 x (List.mem_cons_of_mem _ hx)⟩

theorem num_lt {B : Nat} (hB : 0 < B) : ∀ {L : Nat} {cs : List Nat}, Serve B L cs → num B L cs < B ^ L := by
  intro L
  induction L with
  | zero => intro cs _; simp [num]
  | succ L ih =>
    intro cs h
    cases cs with
    | nil => exact Nat.pow_pos hB
    | cons c cs =>
      have h1 := ih h.tail
      have h2 := (h.2 c List.mem_cons_self).2
      have h3 : (c + 1) * B ^ L ≤ B * B ^ L := Nat.mul_le_mul_right _ h2
      rw [Nat.succ_mul] at h3
      rw [num, Nat.pow_succ, Nat.mul_comm (B ^ L) B]; omega

/-- **O número volta a ser o texto.** -/
theorem alg_num {B : Nat} (hB : 0 < B) : ∀ {L : Nat} {cs : List Nat}, Serve B L cs → alg B L (num B L cs) = cs := by
  intro L
  induction L with
  | zero => intro cs h; have := h.1; cases cs with | nil => rfl | cons => simp at this
  | succ L ih =>
    intro cs h
    have hp : 0 < B ^ L := Nat.pow_pos hB
    cases cs with
    | nil => simp [num, alg]
    | cons c cs =>
      have h1 := num_lt hB h.tail
      have h2 := (h.2 c List.mem_cons_self).1
      have e : (c * B ^ L + num B L cs) / B ^ L = c := by
        rw [Nat.mul_comm, Nat.mul_add_div hp, Nat.div_eq_of_lt h1, Nat.add_zero]
      have m : (c * B ^ L + num B L cs) % B ^ L = num B L cs := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
      rw [num, alg, e, m, ite_eq_right (by omega), ih h.tail]

theorem num_inj {B L : Nat} (hB : 0 < B) {a b : List Nat} (ha : Serve B L a) (hb : Serve B L b) : num B L a = num B L b ↔ a = b :=
  ⟨fun h => by rw [← alg_num hB ha, h, alg_num hB hb], fun h => h ▸ rfl⟩

/-- **A ordem dos números é a dos textos**: serve para `sort`, `<`, `min` e `max`. -/
theorem num_lt_iff {B : Nat} (hB : 0 < B) : ∀ {L : Nat} {a b : List Nat}, Serve B L a → Serve B L b → (num B L a < num B L b ↔ a < b) := by
  intro L
  induction L with
  | zero =>
    intro a b ha hb
    have h1 := ha.1; have h2 := hb.1
    cases a with
    | cons => simp at h1
    | nil => cases b with | cons => simp at h2 | nil => simp [num]
  | succ L ih =>
    intro a b ha hb
    have hp : 0 < B ^ L := Nat.pow_pos hB
    cases b with
    | nil => cases a <;> simp [num]
    | cons d ds =>
      have hd := (hb.2 d List.mem_cons_self).1
      have k1 : 1 * B ^ L ≤ d * B ^ L := Nat.mul_le_mul_right _ hd
      cases a with
      | nil => simp only [num, List.nil_lt_cons, iff_true]; omega
      | cons c cs =>
        have h1 := num_lt hB ha.tail
        have h2 := num_lt hB hb.tail
        rw [num, num, List.cons_lt_cons_iff, ← ih ha.tail hb.tail]
        rcases Nat.lt_trichotomy c d with h | h | h
        · have : (c + 1) * B ^ L ≤ d * B ^ L := Nat.mul_le_mul_right _ h
          rw [Nat.succ_mul] at this
          exact ⟨fun _ => .inl h, fun _ => by omega⟩
        · subst h
          exact ⟨fun k => .inr ⟨rfl, by omega⟩, fun k => by rcases k with k | ⟨_, k⟩ <;> omega⟩
        · have : (d + 1) * B ^ L ≤ c * B ^ L := Nat.mul_le_mul_right _ h
          rw [Nat.succ_mul] at this
          exact ⟨fun k => by omega, fun k => by rcases k with k | ⟨k, _⟩ <;> omega⟩

/-- O laço, que acumula os algarismos e no fim alinha à esquerda, calcula `num`. -/
theorem horner {B : Nat} : ∀ (cs : List Nat) (L a : Nat), cs.length ≤ L →
    cs.foldl (fun a c => a * B + c) a * B ^ (L - cs.length) = a * B ^ L + num B L cs := by
  intro cs
  induction cs with
  | nil => intro L a _; cases L <;> simp [num]
  | cons c cs ih =>
    intro L a h
    cases L with
    | zero => simp at h
    | succ L =>
      simp only [List.length_cons] at h ⊢
      rw [List.foldl_cons, show L + 1 - (cs.length + 1) = L - cs.length by omega, ih L _ (by omega), num, Nat.add_mul, Nat.pow_succ,
        Nat.mul_comm (B ^ L) B, Nat.mul_assoc, Nat.add_assoc]

/-- Uma tabela crescente nos bytes preserva a ordem das listas; crescente implica injetiva. -/
theorem map_lt_iff {f : UInt8 → Nat} (hf : ∀ a b, f a < f b ↔ a < b) : ∀ (s t : List UInt8), s.map f < t.map f ↔ s < t := by
  have inj : ∀ a b, f a = f b ↔ a = b := fun a b => ⟨fun h => by
    have h1 := hf a b; have h2 := hf b a
    rw [UInt8.lt_iff_toNat_lt] at h1 h2
    exact UInt8.toNat_inj.mp (by omega), fun h => h ▸ rfl⟩
  intro s
  induction s with
  | nil => intro t; cases t <;> simp
  | cons a s ih =>
    intro t
    cases t with
    | nil => simp
    | cons b t => simp only [List.map_cons, List.cons_lt_cons_iff, hf, inj, ih]

/-- **C0 e C1**: a chave de um texto tem a ordem dos seus bytes, que é a ordem de `String`. -/
theorem chave_lt_iff {B L : Nat} (hB : 0 < B) {f : UInt8 → Nat} (hf : ∀ a b, f a < f b ↔ a < b) {s t : List UInt8}
    (hs : Serve B L (s.map f)) (ht : Serve B L (t.map f)) : num B L (s.map f) < num B L (t.map f) ↔ s < t := by
  rw [num_lt_iff hB hs ht, map_lt_iff hf]

/-! ## Funções direto nos códigos -/

/-- **`contains` nos códigos**: com um código por byte, procurar o texto é procurar os códigos dele. -/
theorem infix_iff {α κ : Type} (e : α → κ) (h : ∀ a b, e a = e b → a = b) (p s : List α) : p.map e <:+: s.map e ↔ p <:+: s := by
  constructor
  · rintro ⟨u, v, huv⟩
    obtain ⟨x, y, hxy, hx, _⟩ := List.map_eq_append_iff.mp huv.symm
    obtain ⟨a, b, hab, _, hb⟩ := List.map_eq_append_iff.mp hx
    have : b = p := (List.map_inj_right h).mp hb
    exact ⟨a, y, by rw [hxy, hab, this]⟩
  · rintro ⟨u, v, rfl⟩
    exact ⟨u.map e, v.map e, by simp⟩

/-- Abrir: cada código vira os seus bytes. Vale para C1 (um byte por código), C2 (até 8) e C3. -/
def abreL {κ β : Type} (tab : κ → List β) (cs : List κ) : List β := cs.flatMap tab

/-- **Função byte a byte**: os mesmos códigos com outra tabela. Maiúscula em ASCII não toca nas linhas. -/
theorem abre_map {κ β γ : Type} (tab : κ → List β) (g : β → γ) (cs : List κ) : (abreL tab cs).map g = abreL (fun c => (tab c).map g) cs :=
  List.map_flatMap

/-- **Autômato nos códigos**: um autômato que lê bytes anda um código por vez, com a tabela de transições composta. Serve para `contains`,
prefixo, sufixo e expressão regular, em qualquer codificação por símbolos: o estado final é o mesmo, sem abrir o texto. -/
theorem automato {κ β Q : Type} (tab : κ → List β) (passo : Q → β → Q) : ∀ (cs : List κ) (q : Q),
    (abreL tab cs).foldl passo q = cs.foldl (fun q c => (tab c).foldl passo q) q := by
  intro cs
  induction cs with
  | nil => intro q; rfl
  | cons c cs ih => intro q; rw [abreL, List.flatMap_cons, List.foldl_append, List.foldl_cons]; exact ih _

/-! ## C2: trechos trocados por um byte -/

/-- Um código: um símbolo da tabela ou um byte solto, depois do escape. -/
inductive Cod where
  | sim (k : Nat)
  | solto (b : UInt8)

def Cod.bytes (tab : Nat → List UInt8) : Cod → List UInt8
  | .sim k => tab k
  | .solto b => [b]

/-- Comprime da esquerda para a direita. `escolhe` diz que símbolo tentar; se ele não for um começo não vazio do texto, o byte sai solto. -/
def fecha (tab : Nat → List UInt8) (escolhe : List UInt8 → Nat) : List UInt8 → List Cod
  | [] => []
  | b :: s =>
    if h : tab (escolhe (b :: s)) <+: b :: s ∧ 0 < (tab (escolhe (b :: s))).length then
      .sim (escolhe (b :: s)) :: fecha tab escolhe ((b :: s).drop (tab (escolhe (b :: s))).length)
    else .solto b :: fecha tab escolhe s
termination_by s => s.length
decreasing_by
  · have := h.2; simp only [List.length_drop, List.length_cons]; omega
  · simp

/-- **Comprimir e abrir devolve o texto**, com qualquer tabela e qualquer regra de escolha: a tabela pode vir de uma amostra. -/
theorem abre_fecha (tab : Nat → List UInt8) (escolhe : List UInt8 → Nat) (s : List UInt8) : abreL (Cod.bytes tab) (fecha tab escolhe s) = s := by
  induction s using fecha.induct (tab := tab) (escolhe := escolhe) with
  | case1 => simp [fecha, abreL]
  | case2 b s h ih =>
    rw [fecha, dite_eq_left h]
    show tab (escolhe (b :: s)) ++ abreL _ _ = _
    rw [ih]
    exact List.prefix_iff_eq_append.mp h.1
  | case3 b s h ih =>
    rw [fecha, dite_eq_right h]
    show [b] ++ abreL _ _ = _
    rw [ih]; rfl

def fsst (tab : Nat → List UInt8) (escolhe : List UInt8 → Nat) : Codec (List UInt8) (List Cod) :=
  ⟨fecha tab escolhe, abreL (Cod.bytes tab), abre_fecha tab escolhe⟩

/-- Em C2, igualdade e chaves valem nos códigos quando os dois lados usam a mesma tabela e a mesma regra. A ordem não vale. -/
theorem fecha_inj (tab : Nat → List UInt8) (escolhe : List UInt8 → Nat) (s t : List UInt8) : fecha tab escolhe s = fecha tab escolhe t ↔ s = t :=
  (fsst tab escolhe).eq_iff s t

end Estudo.Txt
