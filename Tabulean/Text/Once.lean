import Tabulean.Api.TakeFrame
import Tabulean.Compute.TextHash

/-! # Uma coluna de textos contra um texto fixo, uma vez por texto distinto

`Kern2.once K` é `K`, com um atalho: se um lado é um texto fixo e a coluna repete bastante, `K` só é calculado nos textos distintos e o
resultado é copiado para as linhas. Com muitos distintos a procura para no limite (`Distinct.cap`) e vale o caminho de sempre.

**Prova:** `Distinct.ok` diz que cada linha tem o mesmo texto que a linha escolhida para ela. O hash e a tabela não entram na prova: uma
colisão custa uma comparação, nunca o resultado. -/

namespace Tabulean

/-- Os textos distintos de uma coluna: uma linha de cada um, e o número do texto de cada linha. -/
structure Distinct {n : Nat} (s : TextBuf n) where
  rows : Array (Fin n)
  id : Array Nat
  size : id.size = n
  ok : ∀ j : Fin n, ∃ h : id[j.val]'(size ▸ j.isLt) < rows.size, s.load (rows[id[j.val]'(size ▸ j.isLt)]'h) = s.load j

namespace Distinct
variable {n : Nat} {s : TextBuf n}

/-- Procura o texto da linha `i` a partir da casa `p`. Dá o número dele ou, se é novo, `rows.size` mais a casa vazia.

Cada casa guarda os 32 bits altos do hash e, nos baixos, o número do texto mais 1. -/
def probe (hc : s.clean = true) (i : Fin n) (rows : Array (Fin n)) (tab : ByteArray) (mask : USize) (h : UInt64) :
    Nat → USize → {k : Nat // ∀ hk : k < rows.size, s.load (rows[k]'hk) = s.load i}
  | 0, p => ⟨rows.size + p.toNat, fun hk => by omega⟩
  | f + 1, p =>
    let w := Raw.rd64 tab p
    if w == 0 then ⟨rows.size + p.toNat, fun hk => by omega⟩
    else
      let k := w.toUInt32.toNat - 1
      if hk : (w >>> 32 == h >>> 32) = true ∧ k < rows.size then
        if e : s.eqRow s i (rows[k]'hk.2) = true then ⟨k, fun _ => by rw [TextBuf.eqRow_eq hc hc] at e; exact beq_iff_eq.mp e⟩
        else probe hc i rows tab mask h f ((p + 1) &&& mask)
      else probe hc i rows tab mask h f ((p + 1) &&& mask)

/-- As linhas a partir de `i`. Para se houver mais de `cap` textos distintos. -/
def go (hc : s.clean = true) (cap : Nat) (mask : USize) (i : Nat) (rows : Array (Fin n)) (id : Array Nat) (tab : ByteArray) (hi : i ≤ n)
    (hs : id.size = i) (ok : ∀ j (hj : j < i), ∃ h : id[j]'(hs ▸ hj) < rows.size, s.load (rows[id[j]'(hs ▸ hj)]'h) = s.load ⟨j, by omega⟩) :
    Option (Distinct s) :=
  if h : i < n then
    let r : Fin n := ⟨i, h⟩
    let x := Chain.mix (s.hashRow r)
    let k := probe hc r rows tab mask x (mask.toNat + 1) (x.toUSize &&& mask)
    if hk : k.1 < rows.size then
      go hc cap mask (i + 1) rows (id.push k.1) tab h (by rw [Array.size_push, hs]) fun j hj => by
        by_cases e : j < i
        · simp only [Array.getElem_push, hs, e, dite_true]; exact ok j e
        · have : j = i := by omega
          subst this
          simp only [Array.getElem_push, hs, Nat.lt_irrefl, dite_false]
          exact ⟨hk, k.2 hk⟩
    else if rows.size < cap then
      let p := USize.ofNat (k.1 - rows.size)
      let w := (x >>> 32) <<< 32 ||| UInt64.ofNat (rows.size + 1)
      go hc cap mask (i + 1) (rows.push r) (id.push rows.size) (Raw.wr64 tab p w) h (by rw [Array.size_push, hs]) fun j hj => by
        by_cases e : j < i
        · obtain ⟨a, b⟩ := ok j e
          simp only [Array.getElem_push, hs, e, dite_true, Array.size_push, a]
          exact ⟨by omega, b⟩
        · have : j = i := by omega
          subst this
          simp only [Array.getElem_push, hs, Nat.lt_irrefl, dite_false, Array.size_push]
          exact ⟨by omega, rfl⟩
    else none
  else
    have e : i = n := by omega
    some ⟨rows, id, hs.trans e, fun j => ok j.val (by omega)⟩
termination_by n - i

/-- Os textos têm em média 64 bytes ou mais? -/
def isLong (s : TextBuf n) : Bool :=
  if h : 0 < n then n * 64 ≤ s.stop ⟨n - 1, by omega⟩ - s.start ⟨0, h⟩ else false

/-- Até quantos textos distintos vale a pena. A conta é pelo tamanho dos textos: achar os distintos custa pouco perto de uma comparação de
textos longos. Neles o limite é `long` oitavos das linhas, menor para as funções mais rápidas. `len` é o número de linhas do bloco. -/
def cap (s : TextBuf n) (long len : Nat) : Nat := if isLong s then len * long / 8 else len / 8

/-- A casa do hash `h`, ou uma vazia. -/
def slotOf (tab : ByteArray) (mask : USize) (h : UInt64) : Nat → USize → USize
  | 0, p => p
  | f + 1, p =>
    let w := Raw.rd64 tab p
    if w == 0 || w == h then p else slotOf tab mask h f ((p + 1) &&& mask)

/-- Quantas das linhas sorteadas `0, …, k - 1` repetem o hash de outra; `r` é a conta até aqui e `r2`, a conta quando faltavam `half`. -/
def repeatsGo (s : TextBuf n) (step half : Nat) (mask : USize) : Nat → ByteArray → Nat → Nat → Nat × Nat
  | 0, _, r, r2 => (r, r2)
  | k + 1, tab, r, r2 =>
    let r2 := if k + 1 = half then r else r2
    let i := k * step + (Chain.mix (UInt64.ofNat (k + 1)) % UInt64.ofNat (max step 1)).toNat
    if h : i < n then
      let x := Chain.mix (s.hashRow ⟨i, h⟩) ||| 1
      let p := slotOf tab mask x 64 (x.toUSize &&& mask)
      if Raw.rd64 tab p == x then repeatsGo s step half mask k tab (r + 1) r2 else repeatsGo s step half mask k (Raw.wr64 tab p x) r r2
    else repeatsGo s step half mask k tab r r2

/-- Quantos textos de uma amostra de `m` linhas repetem outro da amostra, e quantos na primeira metade dela. As linhas são uma de cada
`n / m`, em lugar sorteado: assim uma coluna que repete em ciclos não engana a conta. -/
def repeats (s : TextBuf n) (m : Nat) : Nat × Nat :=
  let M := (2 * m).nextPowerOfTwo
  repeatsGo s (n / m) (m / 2) (USize.ofNat (M - 1)) m (Raw.zeros64 M) 0 0

/-- O número `d` de textos, igualmente comuns, com que se esperam `r` repetidos em `m` linhas: `m - r = d * (1 - exp (-m / d))`. -/
def guess (m r : Nat) : Float :=
  let m := m.toFloat
  let u := m - r.toFloat
  let rec go : Nat → Float → Float → Float
    | 0, _, hi => hi
    | k + 1, lo, hi =>
      let d := (lo + hi) / 2
      if d * (1 - Float.exp (-m / d)) < u then go k d hi else go k lo d
  go 20 u (m * m / (2 * r.toFloat))

/-- A amostra de `m` linhas diz que um bloco de `len` tem poucos distintos para o limite `c`? Se a estimativa cresce da metade da amostra
para ela inteira, há muitos textos raros, como em nomes de pessoas, e o crescimento é levado até `len`. Amostra pequena não diz nada, e a
resposta é sim. Isto só muda o tempo, não o resultado. -/
def few (s : TextBuf n) (m len c : Nat) : Bool :=
  if m < 64 then true
  else
    let (r, r2) := repeats s m
    if r = 0 then false
    else
      let d := guess m r
      let g := if m < 2048 || r2 = 0 then 1 else max 1 (d / guess (m / 2) r2)
      d * Float.pow g (Float.log2 (len.toFloat / m.toFloat)) ≤ 1.25 * c.toFloat

/-- Valem blocos de `len` linhas? -/
def worth (s : TextBuf n) (long len : Nat) : Bool :=
  let len := min len n
  let c := cap s long len
  c != 0 && few s (min (if isLong s then 1024 else 4096) (n / 16)) len c

/-- Os textos distintos, se forem poucos (`cap`, com folga de metade). -/
def find (s : TextBuf n) (long : Nat := 6) : Option (Distinct s) :=
  let c := cap s long n
  if c = 0 then none
  else if !few s (n / 16) n c then none
  else if hc : s.clean = true then
    -- a amostra aceita até 25% acima de `c`: a folga evita desistir no fim
    let c := c + c / 2
    let M := (2 * c).nextPowerOfTwo
    go hc c (USize.ofNat (M - 1)) 0 #[] (Array.emptyWithCapacity n) (Raw.zeros64 M) (Nat.zero_le _) rfl fun j hj => absurd hj (Nat.not_lt_zero j)
  else none

end Distinct

namespace Column
variable {n : Nat} {v : DType}

/-- `R` nos textos distintos de `c`, e o resultado copiado para cada linha. `none`: não vale a pena. -/
@[inline] def once (c : Column .utf8 n) (long : Nat) (h : n * 8 < USize.size) (R : {m : Nat} → m * 8 < USize.size → Column .utf8 m → Column v m) :
    Option (Column v n) :=
  match StrBuf.text? c.data with
  | none => none
  | some s =>
  match Distinct.find s long with
  | none => none
  | some d =>
    if hd : d.rows.size * 8 < USize.size then
      let r := (R hd (Column.takeIx { data := c.data, valid := none } d.rows rfl hd 1)).takeFn (m := n)
        (fun j => ⟨d.id[j.val]'(by rw [d.size]; exact j.isLt), (d.ok j).1⟩) h 1
      some { data := r.data, valid := andValid h r.valid c.valid }
    else none

theorem get_once {c : Column .utf8 n} {long : Nat} {h : n * 8 < USize.size} {R : {m : Nat} → m * 8 < USize.size → Column .utf8 m → Column v m}
    (f : String → Option v.Val) (hR : ∀ {m : Nat} (h : m * 8 < USize.size) (a : Column .utf8 m) (i : Fin m), (R h a).get i = (a.get i).bind f)
    {o : Column v n} (e : c.once long h R = some o) (i : Fin n) : o.get i = (c.get i).bind f := by
  unfold once at e
  split at e
  · cases e
  · rename_i s hs
    split at e
    · cases e
    rename_i d _
    split at e
    · rename_i hd
      cases e
      have key := Column.get_takeFn (m := n) (R hd (Column.takeIx { data := c.data, valid := none } d.rows rfl hd 1))
        (fun j => ⟨d.id[j.val]'(by rw [d.size]; exact j.isLt), (d.ok j).1⟩) h 1 i
      rw [hR, Column.get_takeIx] at key
      have e1 : ∀ j : Fin n, (Column.mk (t := .utf8) c.data none).get j = some (StrBuf.load c.data j) := fun j => Column.get_eq_vget _ j
      rw [e1] at key
      have e2 := (StrBuf.load_text? hs _).symm.trans ((d.ok i).2.trans (StrBuf.load_text? hs i))
      simp only [e2] at key
      rw [Column.get_eq_vget] at key
      rw [Column.get_eq_vget, Column.get_eq_vget c]
      simp only [vget_andValid]
      cases vget c.valid i with
      | false => simp
      | true => simp only [Bool.and_true, ite_true, Option.bind_some]; exact key
    · cases e

end Column

/-- **`K`, uma vez por texto distinto** quando um lado é um texto fixo e a coluna repete bastante. O resultado é o de `K`. `long` é o limite dos
textos longos (`Distinct.cap`); com 0, o atalho fica só para os curtos. -/
def Kern2.once {v : DType} {f : String → String → Option v.Val} (K : Kern2 (t := .utf8) (u := .utf8) (v := v) f) (long : Nat := 6) :
    Kern2 (t := .utf8) (u := .utf8) (v := v) f where
  run {n} h a b := match a, b with
    | .win a q ha, .lit (some y) =>
      let c := Opd.winCol a q ha
      (c.once long h fun h c => K.run h (.col c) (.lit (some y))).getD (K.run h (.col c) (.lit (some y)))
    | .lit (some x), .win b q hb =>
      let c := Opd.winCol b q hb
      (c.once long h fun h c => K.run h (.lit (some x)) (.col c)).getD (K.run h (.lit (some x)) (.col c))
    | a, b => K.run h a b
  ok {n} h a b i := by
    split
    · rename_i N a q ha y
      rw [← Opd.get_winCol a q ha i]
      generalize Opd.winCol a q ha = c
      have hR : ∀ {m : Nat} (h : m * 8 < USize.size) (a : Column .utf8 m) (i : Fin m),
          (K.run h (.col a) (.lit (some y))).get i = (a.get i).bind (f · y) := fun h a i => by
        rw [K.ok, Opd.get_col]; cases a.get i <;> rfl
      simp only
      cases e : c.once long h fun h c => K.run h (.col c) (.lit (some y)) with
      | none => rw [Option.getD_none, hR]; cases c.get i <;> rfl
      | some o => rw [Option.getD_some, Column.get_once _ hR e]; cases c.get i <;> rfl
    · rename_i x N b q hb
      rw [← Opd.get_winCol b q hb i]
      generalize Opd.winCol b q hb = c
      have hR : ∀ {m : Nat} (h : m * 8 < USize.size) (a : Column .utf8 m) (i : Fin m),
          (K.run h (.lit (some x)) (.col a)).get i = (a.get i).bind (f x) := fun h a i => by
        rw [K.ok, Opd.get_col]; cases a.get i <;> rfl
      simp only
      cases e : c.once long h fun h c => K.run h (.lit (some x)) (.col c) with
      | none => rw [Option.getD_none, hR]; cases c.get i <;> rfl
      | some o => rw [Option.getD_some, Column.get_once _ hR e]; cases c.get i <;> rfl
    · exact K.ok h _ _ i
  wide c len := match StrBuf.text? c.data with
    | some s => Distinct.worth s long len
    | none => false

end Tabulean
