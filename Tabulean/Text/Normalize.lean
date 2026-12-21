import Tabulean.Api.StrCut

/-! # Textos sem acentos e com espaços simples

Três funções sobre as listas de caracteres, e as versões que leem bytes UTF-8 (`squeezeGo`):

* `unaccentList` tira os acentos. Uma letra que o Unicode decompõe em uma letra e acentos (a forma canônica, NFD) vira a letra; os
  acentos soltos, de U+0300 a U+036F, somem. Assim `é` num code point só e `e` com o acento separado dão o mesmo texto
  (`unaccent_decomposed`). Letras sem decomposição ficam: `ø`, `ł`, `ß`, `æ`. Vale para todo alfabeto com esses acentos: `й` vira
  `и`, e `ά` vira `α`. Símbolos ficam como estão: `≠` não vira `=`.
* `collapseList` tira os espaços das pontas e troca cada sequência de espaços por um só. Espaços são os `White_Space` do Unicode,
  que incluem tabulação, quebra de linha e o espaço inseparável (U+00A0), mas não o de largura zero (U+200B).
* `normalizeList` faz as duas coisas e passa para minúsculas (`lowerChar`).

**De onde vem a tabela.** Do NFD de `unicodedata` do Python 3 (Unicode 15.0): os 789 caracteres das categorias `L*` cuja
decomposição é uma letra seguida só de U+0300 a U+036F. `Tests/Texts.lean` confere todos por uma soma de verificação. -/

namespace Tabulean

/-! ## Acentos -/

/-- Letras com acento, em sequências: (código da primeira, letras sem acento). -/
def accentRuns : List (Nat × List Nat) := [
  (192,[65,65,65,65,65,65]), (199,[67,69,69,69,69,73,73,73,73]), (209,[78,79,79,79,79,79]), (217,[85,85,85,85,89]), (224,[97,97,
   97,97,97,97]), (231,[99,101,101,101,101,105,105,105,105]), (241,[110,111,111,111,111,111]), (249,[117,117,117,117,121]), (255,
   [121,65,97,65,97,65,97,67,99,67,99,67,99,67,99,68,100]), (274,[69,101,69,101,69,101,69,101,69,101,71,103,71,103,71,103,71,103,
   72,104]), (296,[73,105,73,105,73,105,73,105,73]), (308,[74,106,75,107]), (313,[76,108,76,108,76,108]), (323,[78,110,78,110,78,
   110]), (332,[79,111,79,111,79,111]), (340,[82,114,82,114,82,114,83,115,83,115,83,115,83,115,84,116,84,116]), (360,[85,117,85,
   117,85,117,85,117,85,117,85,117,87,119,89,121,89,90,122,90,122,90,122]), (416,[79,111]), (431,[85,117]), (461,[65,97,73,105,79,
   111,85,117,85,117,85,117,85,117,85,117]), (478,[65,97,65,97,198,230]), (486,[71,103,75,107,79,111,79,111,439,658,106]), (500,
   [71,103]), (504,[78,110,65,97,198,230,216,248,65,97,65,97,69,101,69,101,73,105,73,105,79,111,79,111,82,114,82,114,85,117,85,
   117,83,115,84,116]), (542,[72,104]), (550,[65,97,69,101,79,111,79,111,79,111,79,111,89,121]), (902,[913]), (904,[917,919,921]),
   (908,[927]), (910,[933,937,953]), (938,[921,933,945,949,951,953,965]), (970,[953,965,959,965,969]), (979,[978,978]), (1024,
   [1045,1045]), (1027,[1043]), (1031,[1030]), (1036,[1050,1048,1059]), (1049,[1048]), (1081,[1080]), (1104,[1077,1077]), (1107,
   [1075]), (1111,[1110]), (1116,[1082,1080,1091]), (1142,[1140,1141]), (1217,[1046,1078]), (1232,[1040,1072,1040,1072]), (1238,
   [1045,1077]), (1242,[1240,1241,1046,1078,1047,1079]), (1250,[1048,1080,1048,1080,1054,1086]), (1258,[1256,1257,1069,1101,1059,
   1091,1059,1091,1059,1091,1063,1095]), (1272,[1067,1099]), (7680,[65,97,66,98,66,98,66,98,67,99,68,100,68,100,68,100,68,100,68,
   100,69,101,69,101,69,101,69,101,69,101,70,102,71,103,72,104,72,104,72,104,72,104,72,104,73,105,73,105,75,107,75,107,75,107,76,
   108,76,108,76,108,76,108,77,109,77,109,77,109,78,110,78,110,78,110,78,110,79,111,79,111,79,111,79,111,80,112,80,112,82,114,82,
   114,82,114,82,114,83,115,83,115,83,115,83,115,83,115,84,116,84,116,84,116,84,116,85,117,85,117,85,117,85,117,85,117,86,118,86,
   118,87,119,87,119,87,119,87,119,87,119,88,120,88,120,89,121,90,122,90,122,90,122,104,116,119,121]), (7835,[383]), (7840,[65,97,
   65,97,65,97,65,97,65,97,65,97,65,97,65,97,65,97,65,97,65,97,65,97,69,101,69,101,69,101,69,101,69,101,69,101,69,101,69,101,73,
   105,73,105,79,111,79,111,79,111,79,111,79,111,79,111,79,111,79,111,79,111,79,111,79,111,79,111,85,117,85,117,85,117,85,117,85,
   117,85,117,85,117,89,121,89,121,89,121,89,121]), (7936,[945,945,945,945,945,945,945,945,913,913,913,913,913,913,913,913,949,
   949,949,949,949,949]), (7960,[917,917,917,917,917,917]), (7968,[951,951,951,951,951,951,951,951,919,919,919,919,919,919,919,
   919,953,953,953,953,953,953,953,953,921,921,921,921,921,921,921,921,959,959,959,959,959,959]), (8008,[927,927,927,927,927,
   927]), (8016,[965,965,965,965,965,965,965,965]), (8025,[933]), (8027,[933]), (8029,[933]), (8031,[933,969,969,969,969,969,969,
   969,969,937,937,937,937,937,937,937,937,945,945,949,949,951,951,953,953,959,959,965,965,969,969]), (8064,[945,945,945,945,945,
   945,945,945,913,913,913,913,913,913,913,913,951,951,951,951,951,951,951,951,919,919,919,919,919,919,919,919,969,969,969,969,
   969,969,969,969,937,937,937,937,937,937,937,937,945,945,945,945,945]), (8118,[945,945,913,913,913,913,913]), (8130,[951,951,
   951]), (8134,[951,951,917,917,919,919,919]), (8144,[953,953,953,953]), (8150,[953,953,921,921,921,921]), (8160,[965,965,965,
   965,961,961,965,965,933,933,933,933,929]), (8178,[969,969,969]), (8182,[969,969,927,927,937,937,937]), (8491,[65])]

/-- O código `n` está na sequência? -/
def runHas (r : Nat × List Nat) (n : Nat) : Bool := r.1 ≤ n && n < r.1 + r.2.length

def unaccentWith (rs : List (Nat × List Nat)) (c : Char) : Option Char :=
  if 0x300 ≤ c.toNat ∧ c.toNat ≤ 0x36F then none
  else match rs.find? (runHas · c.toNat) with
    | some r => some (Char.ofNat (r.2.getD (c.toNat - r.1) 0))
    | none => some c

/-- O caractere sem acento, ou `none` se ele é só um acento. -/
def unaccent (c : Char) : Option Char := unaccentWith accentRuns c

/-- O texto sem acentos. -/
def unaccentList (l : List Char) : List Char := l.filterMap unaccent

/-- As letras da tabela, com a letra sem acento de cada uma. -/
def accentPairs : List (Nat × Nat) := accentRuns.flatMap fun r => r.2.zipIdx.map fun (b, i) => (r.1 + i, b)

/-- `unaccent` só muda as letras da tabela. -/
theorem unaccent_cases (c : Char) : unaccent c = none ∨ unaccent c = some c ∨ ∃ b, (c.toNat, b) ∈ accentPairs ∧ unaccent c = some (Char.ofNat b) := by
  unfold unaccent unaccentWith
  split
  · exact .inl rfl
  · split
    · rename_i r h
      have hr := List.mem_of_find?_eq_some h
      have hh := List.find?_some h
      simp only [runHas, Bool.and_eq_true, decide_eq_true_eq] at hh
      refine .inr (.inr ⟨r.2.getD (c.toNat - r.1) 0, ?_, rfl⟩)
      refine List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨(r.2.getD (c.toNat - r.1) 0, c.toNat - r.1), ?_, ?_⟩⟩
      · rw [List.mem_zipIdx_iff_getElem?, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      · simp only [Prod.mk.injEq, and_true]; omega
    · exact .inr (.inl rfl)

theorem accentPairs_fixed : ∀ p ∈ accentPairs, unaccent (Char.ofNat p.2) = some (Char.ofNat p.2) := by decide +kernel

/-- Uma letra sem acento fica como está. -/
theorem unaccent_fixed {c b : Char} (h : unaccent c = some b) : unaccent b = some b := by
  rcases unaccent_cases c with k | k | ⟨x, hx, k⟩ <;> rw [k] at h <;> cases h
  · exact k
  · exact accentPairs_fixed _ hx

/-- **A letra com acento e a letra seguida dos acentos separados dão o mesmo texto.** -/
theorem unaccent_decomposed {c b : Char} (h : unaccent c = some b) (ms : List Char) (hm : ∀ m ∈ ms, 0x300 ≤ m.toNat ∧ m.toNat ≤ 0x36F) :
    unaccentList (b :: ms) = unaccentList [c] := by
  have : ms.filterMap unaccent = [] := by
    rw [List.filterMap_eq_nil_iff]; intro m k; unfold unaccent unaccentWith; rw [ite_eq_left (hm m k)]
  simp [unaccentList, h, unaccent_fixed h, this]

/-- As sequências que tocam a página `k`. -/
def accentPage (k : Nat) : List (Nat × List Nat) := accentRuns.filter fun r => r.1 / 256 ≤ k && k ≤ (r.1 + r.2.length - 1) / 256

theorem find?_accentPage (n : Nat) : (accentPage (n / 256)).find? (runHas · n) = accentRuns.find? (runHas · n) := by
  unfold accentPage
  rw [List.find?_filter]
  congr 1; funext r
  cases h : runHas r n with
  | false => simp
  | true =>
    simp only [runHas, Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 := Nat.div_le_div_right (c := 256) h.1
    have h2 : n / 256 ≤ (r.1 + r.2.length - 1) / 256 := Nat.div_le_div_right (by omega)
    simp [h1, h2]

/-- Depois de U+2200 não há letra com acento. -/
theorem accentRuns_lt (n : Nat) (h : 8704 ≤ n) : accentRuns.find? (runHas · n) = none := by
  rw [List.find?_eq_none]
  intro r hr hh
  have hb : accentRuns.all (fun r => decide (r.1 + r.2.length ≤ 8704)) = true := by decide +kernel
  have := of_decide_eq_true (List.all_eq_true.mp hb r hr)
  simp only [runHas, Bool.and_eq_true, decide_eq_true_eq] at hh
  omega

/-- Uma função de `unaccent`, calculada uma vez para os caracteres até U+21FF. -/
def accentTab (f : Char → Char) : Array (Option Char) :=
  let pages := Array.ofFn (n := 34) fun k => accentPage k
  Array.ofFn (n := 8704) fun k => (unaccentWith (pages.getD (k / 256) []) (Char.ofNat k)).map f

@[inline] def accentAt (f : Char → Char) (tab : Array (Option Char)) (c : Char) : Option Char :=
  if h : c.toNat < tab.size then tab[c.toNat] else some (f c)

theorem accentAt_eq (f : Char → Char) (c : Char) : accentAt f (accentTab f) c = (unaccent c).map f := by
  have hs : (accentTab f).size = 8704 := by simp [accentTab]
  unfold accentAt
  split
  · rename_i h
    rw [hs] at h
    have hk : c.toNat / 256 < 34 := by omega
    have hp : (Array.ofFn (n := 34) fun k => accentPage k).getD (c.toNat / 256) [] = accentPage (c.toNat / 256) := by simp [Array.getD, hk]
    have e : unaccentWith (accentPage (c.toNat / 256)) c = unaccent c := by unfold unaccent unaccentWith; rw [find?_accentPage]
    refine (Array.getElem_ofFn (n := 8704) ..).trans ?_
    show (unaccentWith ((Array.ofFn (n := 34) fun k => accentPage k).getD (c.toNat / 256) []) (Char.ofNat c.toNat)).map f = _
    rw [hp, Char.ofNat_toNat, e]
  · rename_i h
    rw [hs] at h
    unfold unaccent unaccentWith
    rw [ite_eq_right (by omega), accentRuns_lt _ (by omega)]; rfl

/-! ## Espaços -/

/-- É um espaço em branco do Unicode? -/
@[inline] def isSpace (c : Char) : Bool :=
  let n := c.val
  if n < 0x1680 then n == 32 || (9 ≤ n && n ≤ 13) || n == 0x85 || n == 0xA0
  else n == 0x1680 || (0x2000 ≤ n && n ≤ 0x200A) || n == 0x2028 || n == 0x2029 || n == 0x202F || n == 0x205F || n == 0x3000

/-- `started`: já saiu algum caractere; `gap`: há um espaço a pôr antes do próximo. -/
def squeeze (started gap : Bool) : List Char → List Char
  | [] => []
  | c :: l => if isSpace c then squeeze started started l else if gap then ' ' :: c :: squeeze true false l else c :: squeeze true false l

/-- Sem espaços nas pontas, e com um só espaço onde havia um ou mais. -/
def collapseList (l : List Char) : List Char := squeeze false false l

theorem squeeze_filter (a b : Bool) (l : List Char) : (squeeze a b l).filter (!isSpace ·) = l.filter (!isSpace ·) := by
  have sp : isSpace ' ' = true := by decide
  induction l generalizing a b with
  | nil => rfl
  | cons c l ih =>
    unfold squeeze
    by_cases h : isSpace c = true
    · simp [h, ih]
    · cases b <;> simp [h, ih, sp]

/-- **Só os espaços mudam.** -/
theorem collapse_filter (l : List Char) : (collapseList l).filter (!isSpace ·) = l.filter (!isSpace ·) := squeeze_filter _ _ l

theorem squeeze_mem {a b : Bool} {l : List Char} {c : Char} (h : c ∈ squeeze a b l) : c = ' ' ∨ c ∈ l ∧ isSpace c = false := by
  induction l generalizing a b with
  | nil => cases h
  | cons x l ih =>
    unfold squeeze at h
    by_cases hx : isSpace x = true
    · rw [ite_eq_left hx] at h
      rcases ih h with k | k
      · exact .inl k
      · exact .inr ⟨List.mem_cons_of_mem _ k.1, k.2⟩
    · rw [ite_eq_right hx] at h
      have hx : isSpace x = false := by simpa using hx
      have tail : c ∈ squeeze true false l → c = ' ' ∨ c ∈ x :: l ∧ isSpace c = false := fun h => by
        rcases ih h with k | k
        · exact .inl k
        · exact .inr ⟨List.mem_cons_of_mem _ k.1, k.2⟩
      cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at h
      · rcases h with rfl | h
        · exact .inr ⟨List.mem_cons_self .., hx⟩
        · exact tail h
      · rcases h with rfl | rfl | h
        · exact .inl rfl
        · exact .inr ⟨List.mem_cons_self .., hx⟩
        · exact tail h

/-- **O único espaço que resta é `' '`.** -/
theorem collapse_space {l : List Char} {c : Char} (h : c ∈ collapseList l) (hc : isSpace c = true) : c = ' ' := by
  rcases squeeze_mem h with k | k
  · exact k
  · rw [k.2] at hc; cases hc

/-- **Não começa com espaço.** -/
theorem collapse_head (l : List Char) (c : Char) (h : (collapseList l).head? = some c) : isSpace c = false := by
  unfold collapseList at h
  induction l with
  | nil => cases h
  | cons x l ih =>
    unfold squeeze at h
    by_cases hx : isSpace x = true
    · rw [ite_eq_left hx] at h; exact ih h
    · simp only [hx, Bool.false_eq_true, ite_false, List.head?_cons, Option.some.injEq] at h
      rw [← h]; simpa using hx

/-- Todo espaço do resultado vem antes de um caractere que não é espaço. -/
theorem squeeze_next (a b : Bool) (l p q : List Char) (c : Char) (h : squeeze a b l = p ++ c :: q) (hc : isSpace c = true) :
    ∃ y r, q = y :: r ∧ isSpace y = false := by
  induction l generalizing a b p with
  | nil => simp [squeeze] at h
  | cons x l ih =>
    unfold squeeze at h
    by_cases hx : isSpace x = true
    · rw [ite_eq_left hx] at h; exact ih _ _ _ h
    · rw [ite_eq_right hx] at h
      have hx : isSpace x = false := by simpa using hx
      have one : ∀ p, x :: squeeze true false l = p ++ c :: q → ∃ y r, q = y :: r ∧ isSpace y = false := by
        intro p h
        cases p with
        | nil => simp only [List.nil_append, List.cons.injEq] at h; rw [h.1, hc] at hx; cases hx
        | cons y p => simp only [List.cons_append, List.cons.injEq] at h; exact ih _ _ _ h.2
      cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h
      · exact one p h
      · cases p with
        | nil => simp only [List.nil_append, List.cons.injEq] at h; exact ⟨x, _, h.2.symm, hx⟩
        | cons y p => simp only [List.cons_append, List.cons.injEq] at h; exact one p h.2

/-- **Depois de um espaço vem sempre um caractere que não é espaço**: não há dois seguidos, nem um no fim. -/
theorem collapse_next {l p q : List Char} {c : Char} (h : collapseList l = p ++ c :: q) (hc : isSpace c = true) :
    ∃ y r, q = y :: r ∧ isSpace y = false := squeeze_next _ _ _ _ _ _ h hc

theorem squeeze_squeeze (b : Bool) (l : List Char) : squeeze true false (squeeze true b l) = squeeze true b l := by
  have sp : isSpace ' ' = true := by decide
  induction l generalizing b with
  | nil => rfl
  | cons c l ih =>
    by_cases h : isSpace c = true
    · simp only [squeeze, h, ite_true, ih]
    · cases b <;> simp [squeeze, h, ih, sp]

/-- **Repetir não muda nada.** -/
theorem collapse_collapse (l : List Char) : collapseList (collapseList l) = collapseList l := by
  unfold collapseList
  induction l with
  | nil => rfl
  | cons c l ih =>
    by_cases h : isSpace c = true
    · simp only [squeeze, h, ite_true, ih]
    · simp [squeeze, h, squeeze_squeeze]

/-! ## As duas coisas, em minúsculas -/

/-- O caractere em minúscula e sem acento, ou `none` se ele é só um acento. -/
def plain (c : Char) : Option Char := (unaccent c).map lowerChar

/-- Minúsculas, sem acentos, sem espaços nas pontas e sem espaços repetidos. -/
def normalizeList (l : List Char) : List Char := collapseList (l.filterMap plain)

/-- **`normalize` são as três funções, uma depois da outra.** -/
theorem normalizeList_eq (l : List Char) : normalizeList l = collapseList ((unaccentList l).map lowerSpec) := by
  unfold normalizeList unaccentList
  rw [List.map_filterMap, ← funext lowerChar_eq]; rfl

/-- As maiúsculas que são letras sem acento dão minúsculas sem acento, que não mudam mais. -/
theorem lower_fixed : ∀ r ∈ lowerRanges, ∀ i ∈ List.range ((r.fim - r.ini) / r.passo + 1),
    (unaccent (Char.ofNat (r.ini + i * r.passo)) == some (Char.ofNat (r.ini + i * r.passo))) = true →
      plain (Char.ofNat (r.para + i * r.passo)) = some (Char.ofNat (r.para + i * r.passo)) := by decide +kernel

theorem plain_fixed {c b : Char} (h : plain c = some b) : plain b = some b := by
  unfold plain at h
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
  have hx := unaccent_fixed hx
  rw [lowerChar_eq]
  unfold lowerSpec lowerWith
  split
  · rename_i r hr
    have hm := List.mem_of_find?_eq_some hr
    have hh := List.find?_some hr
    simp only [LowerRange.has, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hh
    obtain ⟨⟨h1, h2⟩, h3⟩ := hh
    have e := Nat.div_add_mod (x.toNat - r.ini) r.passo
    rw [h3, Nat.add_zero, Nat.mul_comm] at e
    have ex : Char.ofNat (r.ini + (x.toNat - r.ini) / r.passo * r.passo) = x := by
      rw [e, Nat.add_sub_cancel' h1, Char.ofNat_toNat]
    have := lower_fixed r hm ((x.toNat - r.ini) / r.passo) (List.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))))
      (by rw [ex, hx]; exact beq_self_eq_true _)
    rwa [e] at this
  · rename_i hr
    have : lowerChar x = x := by rw [lowerChar_eq]; unfold lowerSpec lowerWith; rw [hr]
    unfold plain; rw [hx, Option.map_some, this]

/-- **Normalizar de novo não muda nada.** -/
theorem normalize_normalize (l : List Char) : normalizeList (normalizeList l) = normalizeList l := by
  have : (normalizeList l).filterMap plain = normalizeList l := by
    have key : ∀ m : List Char, (∀ c ∈ m, plain c = some c) → m.filterMap plain = m := by
      intro m h
      induction m with
      | nil => rfl
      | cons c m ih => rw [List.filterMap_cons, h c (List.mem_cons_self ..)]; simp only [ih fun c k => h c (List.mem_cons_of_mem _ k)]
    refine key _ fun c hc => ?_
    rcases squeeze_mem hc with rfl | ⟨k, _⟩
    · decide +kernel
    · obtain ⟨x, _, hx⟩ := List.mem_filterMap.mp k; exact plain_fixed hx
  show collapseList ((normalizeList l).filterMap plain) = _
  rw [this]; exact collapse_collapse _

/-! ## O laço, nos bytes -/

namespace Utf8

/-- É um dos espaços de um byte? -/
@[inline] def spaceByte (z : UInt8) : Bool := z == 32 || z - 9 < 5

/-- `asc` e `g` dizem o mesmo dos caracteres de um byte. -/
def PlainOk (asc : UInt8 → UInt8) (g : Char → Option Char) : Prop :=
  ∀ k : Fin 128, ∃ c : Fin 128, g (Char.ofNat k.val) = some (Char.ofNat c.val) ∧ asc (UInt8.ofNat k.val) = UInt8.ofNat c.val

/-- `squeeze` sobre os bytes, com os caracteres trocados por `g`. -/
def squeezeL (asc : UInt8 → UInt8) (g : Char → Option Char) (a b : Bool) : List UInt8 → List UInt8
  | [] => []
  | z :: t =>
    if z < 0x80 then
      if spaceByte (asc z) then squeezeL asc g a a t
      else (if b then [32, asc z] else [asc z]) ++ squeezeL asc g true false t
    else if first z then
      match g (decChar z (t.getD 0 0) (t.getD 1 0) (t.getD 2 0)) with
      | none => squeezeL asc g a b t
      | some c =>
        if isSpace c then squeezeL asc g a a t
        else (if b then 32 :: String.utf8EncodeChar c else String.utf8EncodeChar c) ++ squeezeL asc g true false t
    else squeezeL asc g a b t

variable {asc : UInt8 → UInt8} {g : Char → Option Char}

theorem squeezeL_skip (a b : Bool) (t r : List UInt8) (h : ∀ y ∈ t, first y = false) : squeezeL asc g a b (t ++ r) = squeezeL asc g a b r := by
  induction t with
  | nil => rfl
  | cons y t ih =>
    have hy := h y (List.mem_cons_self ..)
    rw [List.cons_append, squeezeL, ite_eq_right (fun k => by rw [first_of_lt k] at hy; cases hy), hy]
    exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem squeezeL_enc (H : PlainOk asc g) (a b : Bool) (l : List Char) : squeezeL asc g a b (enc l) = enc (squeeze a b (l.filterMap g)) := by
  have sp : enc [' '] = [32] := by decide
  induction l generalizing a b with
  | nil => rfl
  | cons c l ih =>
    obtain ⟨z, t, e, hz, ht⟩ := char_bytes c
    rw [enc_cons, e, List.cons_append, squeezeL]
    by_cases h : z < 0x80
    · obtain ⟨rfl, k, rfl⟩ := enc_ascii c z t e h
      obtain ⟨c, h1, h2⟩ := H k
      have ez : z = UInt8.ofNat k.val := by
        have : ∀ k : Fin 128, String.utf8EncodeChar (Char.ofNat k.val) = [UInt8.ofNat k.val] := by decide +kernel
        rw [this] at e; cases e; rfl
      have q : ∀ c : Fin 128, spaceByte (UInt8.ofNat c.val) = isSpace (Char.ofNat c.val) ∧ enc [Char.ofNat c.val] = [UInt8.ofNat c.val] := by decide +kernel
      rw [ite_eq_left h, List.filterMap_cons, h1, ez, h2, (q c).1]
      simp only [squeeze, List.nil_append, ih]
      split
      · rfl
      · cases b
        · simp only [Bool.false_eq_true, ite_false]
          rw [← (q c).2, ← enc_append]; rfl
        · simp only [ite_true]
          rw [show ∀ m, ' ' :: Char.ofNat c.val :: m = [' '] ++ [Char.ofNat c.val] ++ m from fun _ => rfl, enc_append, enc_append, sp, (q c).2]; rfl
    · rw [ite_eq_right h, ite_eq_left hz, decChar_enc c z t _ e h, List.filterMap_cons]
      simp only [squeezeL_skip _ _ t _ ht]
      cases g c with
      | none => exact ih a b
      | some c =>
        simp only [squeeze, ih]
        split
        · rfl
        · cases b
          · simp only [Bool.false_eq_true, ite_false, enc_cons]
          · simp only [ite_true, enc_cons]
            rw [show String.utf8EncodeChar ' ' = [32] by decide]; rfl

/-- Acrescenta a `o` o texto `d[p, e)` com os caracteres trocados por `g` e os espaços simples. -/
@[specialize] def squeezeGo (asc : UInt8 → UInt8) (g : Char → Option Char) (d : ByteArray) (e : USize) (he : e.toNat ≤ d.size)
    (p : USize) (o : ByteArray) (a b : Bool) : ByteArray :=
  if h : p < e then
    let z := d.uget p (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) he)
    if z < 0x80 then
      let y := asc z
      if spaceByte y then squeezeGo asc g d e he (p + 1) o a a
      else squeezeGo asc g d e he (p + 1) ((if b then o.push 32 else o).push y) true false
    else if first z then
      let q := p.toNat
      match g (decChar z (byteOr0 d e he (q + 1)) (byteOr0 d e he (q + 2)) (byteOr0 d e he (q + 3))) with
      | none => squeezeGo asc g d e he (p + 1) o a b
      | some c =>
        if isSpace c then squeezeGo asc g d e he (p + 1) o a a
        else squeezeGo asc g d e he (p + 1) (putChar (if b then o.push 32 else o) c) true false
    else squeezeGo asc g d e he (p + 1) o a b
  else o
termination_by e.toNat - p.toNat
decreasing_by all_goals (have := USize.lt_iff_toNat_lt.mp h; rw [usize_toNat_succ p e h]; omega)

theorem toList_squeezeGo (d : ByteArray) (e : USize) (he : e.toNat ≤ d.size) (p : USize) (o : ByteArray) (a b : Bool) :
    (squeezeGo asc g d e he p o a b).data.toList = o.data.toList ++ squeezeL asc g a b (bs d p.toNat e.toNat) := by
  have hb : ∀ p : USize, ∀ h : p < e, bs d p.toNat e.toNat = d.uget p (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) he) :: bs d (p + 1).toNat e.toNat := by
    intro p h; rw [usize_toNat_succ p e h]; exact bs_cons (USize.lt_iff_toNat_lt.mp h) he
  have q : ∀ p : USize, ∀ h : p < e, ∀ k, byteOr0 d e he (p.toNat + (k + 1)) = (bs d (p + 1).toNat e.toNat).getD k 0 := by
    intro p h k
    rw [← byteOr0_eq d e he, usize_toNat_succ p e h]; congr 1; omega
  have pb : ∀ (o : ByteArray) (b : Bool), (if b then o.push 32 else o).data.toList = o.data.toList ++ (if b then [32] else []) := by
    intro o b; cases b <;> simp
  induction p, o, a, b using squeezeGo.induct (asc := asc) (g := g) (d := d) (e := e) (he := he) with
  | case1 p o a b h z hz y hs ih =>
    rw [squeezeGo, dite_eq_left h]; simp only
    rw [ite_eq_left hz, ite_eq_left hs, ih, hb p h, squeezeL, ite_eq_left hz, ite_eq_left hs]
  | case2 p o a b h z hz y hs ih =>
    rw [squeezeGo, dite_eq_left h]; simp only
    simp only [dite_eq_ite] at ih
    rw [ite_eq_left hz, ite_eq_right hs, ih, hb p h, squeezeL, ite_eq_left hz, ite_eq_right hs, toList_push, pb]
    cases b <;> simp [y, z]
  | case3 p o a b h z hz hf r hg ih =>
    rw [squeezeGo, dite_eq_left h]; simp only
    rw [ite_eq_right hz, ite_eq_left hf, hb p h, squeezeL, ite_eq_right hz, ite_eq_left hf, ← q p h 0, ← q p h 1, ← q p h 2]
    simp only [r, z] at hg
    simp only [Nat.zero_add, hg, ih]
  | case4 p o a b h z hz hf r c hg hs ih =>
    rw [squeezeGo, dite_eq_left h]; simp only
    rw [ite_eq_right hz, ite_eq_left hf, hb p h, squeezeL, ite_eq_right hz, ite_eq_left hf, ← q p h 0, ← q p h 1, ← q p h 2]
    simp only [r, z] at hg
    simp only [Nat.zero_add, hg, hs, ite_true, ih]
  | case5 p o a b h z hz hf r c hg hs ih =>
    rw [squeezeGo, dite_eq_left h]; simp only
    simp only [dite_eq_ite] at ih
    rw [ite_eq_right hz, ite_eq_left hf, hb p h, squeezeL, ite_eq_right hz, ite_eq_left hf, ← q p h 0, ← q p h 1, ← q p h 2]
    simp only [r, z] at hg
    simp only [Nat.zero_add, hg]
    rw [ite_eq_right hs, ite_eq_right hs, ih, toList_putChar, pb]
    cases b <;> simp
  | case6 p o a b h z hz hf ih =>
    rw [squeezeGo, dite_eq_left h]; simp only
    rw [ite_eq_right hz, ite_eq_right hf, ih, hb p h, squeezeL, ite_eq_right hz, ite_eq_right hf]
  | case7 p o a b h =>
    rw [squeezeGo, dite_eq_right h, bs_nil (by have := mt USize.lt_iff_toNat_lt.mpr h; omega)]; simp [squeezeL]

end Utf8

/-! ## Por coluna -/

namespace StrKern
open Utf8
variable {n : Nat}

/-- Troca de caracteres e espaços simples, por coluna. -/
@[inline] def squeeze? (asc : UInt8 → UInt8) (g : Char → Option Char) (s : TextBuf n) (hn : n * 8 < USize.size) : Option (TextBuf n) :=
  if s.mode.isSome then
    if hk : allOk s = true then
      TextBuf.put? (fun i o =>
        squeezeGo asc g s.data (USize.ofNat (s.stop i)) (by
          have big := USize.le_size
          have h2 := (TextBuf.rowOk_iff (allOk_spec hk i)).2.1
          have h3 := s.stop_lt i
          rw [toNat_ofNat_lt (by omega)]; exact h2) (USize.ofNat (s.start i)) o false false) hn
    else none
  else none

/-- O que cada linha acrescenta. -/
theorem squeeze_row {asc : UInt8 → UInt8} {g : Char → Option Char} (H : PlainOk asc g) {s : TextBuf n} (hm : s.mode.isSome = true) {i : Fin n}
    (hi : s.rowOk i = true) (o : ByteArray) (he) :
    (squeezeGo asc g s.data (USize.ofNat (s.stop i)) he (USize.ofNat (s.start i)) o false false).data.toList =
      o.data.toList ++ enc (collapseList ((s.load i).toList.filterMap g)) := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hm
  obtain ⟨h1, h2, _⟩ := TextBuf.rowOk_iff hi
  have h3 := s.stop_lt i
  have big := USize.le_size
  rw [toList_squeezeGo, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), ← TextBuf.enc_load (TextBuf.mode_spec ha).1 hi, squeezeL_enc H]; rfl

theorem load_squeeze? {asc : UInt8 → UInt8} {g : Char → Option Char} (H : PlainOk asc g) (s r : TextBuf n) (h : n * 8 < USize.size) (i : Fin n)
    (e : squeeze? asc g s h = some r) : r.load i = String.ofList (collapseList ((s.load i).toList.filterMap g)) := by
  unfold squeeze? at e
  split at e
  · rename_i hm
    split at e
    · rename_i hk
      exact TextBuf.load_put?_enc (fun i => collapseList ((s.load i).toList.filterMap g)) (fun j o => squeeze_row H hm (allOk_spec hk j) o _) e i
    · cases e
  · cases e

/-- `unaccent`, com os caracteres até U+21FF numa tabela. -/
@[irreducible] def unaccentTab : Array (Option Char) := accentTab id
/-- `plain`, com os caracteres até U+21FF numa tabela. -/
@[irreducible] def plainTab : Array (Option Char) := accentTab lowerChar

theorem unaccentAt_eq : accentAt id unaccentTab = unaccent := by
  funext c; unfold unaccentTab; rw [accentAt_eq]; cases unaccent c <;> rfl

theorem plainAt_eq : accentAt lowerChar plainTab = plain := by
  funext c; unfold plainTab; rw [accentAt_eq]; rfl

theorem collapse_ok : PlainOk (fun z => z) some := fun k => ⟨k, rfl, rfl⟩

theorem plain_ok : PlainOk lowerByte (accentAt lowerChar plainTab) := by
  rw [plainAt_eq]; unfold PlainOk; decide +kernel

/-- Acrescenta o caractere, se houver. -/
@[inline] def putOpt (o : ByteArray) (m : Option Char) : ByteArray := match m with | none => o | some c => putChar o c

theorem toList_putOpt (o : ByteArray) (m : Option Char) : (putOpt o m).data.toList = o.data.toList ++ enc m.toList := by
  cases m with
  | none => simp [putOpt]
  | some c => simp only [putOpt]; rw [toList_putChar, Option.toList_some, enc_cons, enc_nil, List.append_nil]

/-- Acrescenta o caractere sem acento, se sobrar algum. -/
@[inline] def putUnaccent (o : ByteArray) (c : Char) : ByteArray := putOpt o (accentAt id unaccentTab c)

theorem unaccent_ascii (k : Fin 128) : unaccent (Char.ofNat k.val) = some (Char.ofNat k.val) := by revert k; decide +kernel

theorem toList_putWith (f : Char → Option Char) (h : f = unaccent) (o : ByteArray) (c : Char) :
    (putOpt o (f c)).data.toList = o.data.toList ++ enc (unaccent c).toList := by rw [h, toList_putOpt]

theorem toList_putUnaccent (o : ByteArray) (c : Char) : (putUnaccent o c).data.toList = o.data.toList ++ enc (unaccent c).toList := by
  unfold putUnaccent; exact toList_putWith _ unaccentAt_eq o c

theorem unaccent_ok : CaseOk (fun c => (unaccent c).toList) (fun z => z) putUnaccent where
  asc k := by rw [unaccent_ascii, Option.toList_some, enc_cons, enc_nil, List.append_nil, List.map_id']
  emit := toList_putUnaccent

def unaccentK : Kern1 (t := .utf8) (u := .utf8) (fun x => some (String.ofList (unaccentList (x : String).toList))) :=
  .textCol (fun x => String.ofList (unaccentList x.toList)) (case? (fun z => z) putUnaccent) (fun s r h i e => by
    rw [load_case? unaccent_ok s r h i e]; congr 1
    generalize (s.load i).toList = l
    unfold unaccentList
    induction l with
    | nil => rfl
    | cons c l ih => rw [List.flatMap_cons, List.filterMap_cons, ih]; cases unaccent c <;> rfl)

def collapseK : Kern1 (t := .utf8) (u := .utf8) (fun x => some (String.ofList (collapseList (x : String).toList))) :=
  .textCol (fun x => String.ofList (collapseList x.toList)) (squeeze? (fun z => z) some) (fun s r h i e => by
    rw [load_squeeze? collapse_ok s r h i e, List.filterMap_some])

def normalizeK : Kern1 (t := .utf8) (u := .utf8) (fun x => some (String.ofList (normalizeList (x : String).toList))) :=
  .textCol (fun x => String.ofList (normalizeList x.toList)) (squeeze? lowerByte (accentAt lowerChar plainTab)) (fun s r h i e => by
    rw [load_squeeze? plain_ok s r h i e, plainAt_eq]; rfl)

end StrKern

end Tabulean
