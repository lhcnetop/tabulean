/-! # Minúsculas do Unicode, caractere a caractere

`Tabulean.lowerChar` é a minúscula **simples** do Unicode 17 (a versão do polars 2.2.0): cada
caractere vira exatamente um caractere. O Lean só traz `Char.toLower`, que muda de `A` a `Z`.

A definição de referência é `lowerSpec`, uma busca na tabela `lowerRanges`. A que executa é
`lowerChar`, que só olha as linhas da página (256 códigos) do caractere; `lowerChar_eq` prova que
são iguais.

**De onde vem a tabela.** Do `str.to_lowercase` do polars 2.2.0 aplicado a cada um dos 1 112 064
caracteres, com as mudanças agrupadas em intervalos. A única exceção é `İ` (U+0130), que lá vira
dois caracteres (`i` e um ponto combinante) e aqui vira `i`, a minúscula simples dele.
`Tests/Interfaces.lean` confere todos os caracteres por uma soma de verificação. -/

namespace Tabulean

/-- Um intervalo de maiúsculas: `ini`, `ini + passo`, …, `fim`. `ini` vira `para`, e os outros
seguem com a mesma distância. -/
structure LowerRange where
  ini : Nat
  fim : Nat
  passo : Nat
  para : Nat

/-- O código `n` está no intervalo? -/
def LowerRange.has (r : LowerRange) (n : Nat) : Bool :=
  r.ini ≤ n && n ≤ r.fim && (n - r.ini) % r.passo == 0

/-- Maiúsculas do Unicode 17, como (início, fim, passo, minúscula do início). -/
def lowerRanges : List LowerRange := ([
  (65,90,1,97), (192,214,1,224), (216,222,1,248), (256,302,2,257), (304,304,1,105), (306,310,2,307),
  (313,327,2,314), (330,374,2,331), (376,376,1,255), (377,381,2,378), (385,385,1,595), (386,388,2,387),
  (390,390,1,596), (391,391,1,392), (393,394,1,598), (395,395,1,396), (398,398,1,477), (399,399,1,601),
  (400,400,1,603), (401,401,1,402), (403,403,1,608), (404,404,1,611), (406,406,1,617), (407,407,1,616),
  (408,408,1,409), (412,412,1,623), (413,413,1,626), (415,415,1,629), (416,420,2,417), (422,422,1,640),
  (423,423,1,424), (425,425,1,643), (428,428,1,429), (430,430,1,648), (431,431,1,432), (433,434,1,650),
  (435,437,2,436), (439,439,1,658), (440,440,1,441), (444,444,1,445), (452,452,1,454), (453,453,1,454),
  (455,455,1,457), (456,456,1,457), (458,458,1,460), (459,475,2,460), (478,494,2,479), (497,497,1,499),
  (498,500,2,499), (502,502,1,405), (503,503,1,447), (504,542,2,505), (544,544,1,414), (546,562,2,547),
  (570,570,1,11365), (571,571,1,572), (573,573,1,410), (574,574,1,11366), (577,577,1,578),
  (579,579,1,384), (580,580,1,649), (581,581,1,652), (582,590,2,583), (880,882,2,881), (886,886,1,887),
  (895,895,1,1011), (902,902,1,940), (904,906,1,941), (908,908,1,972), (910,911,1,973),
  (913,929,1,945), (931,939,1,963), (975,975,1,983), (984,1006,2,985), (1012,1012,1,952),
  (1015,1015,1,1016), (1017,1017,1,1010), (1018,1018,1,1019), (1021,1023,1,891), (1024,1039,1,1104),
  (1040,1071,1,1072), (1120,1152,2,1121), (1162,1214,2,1163), (1216,1216,1,1231), (1217,1229,2,1218),
  (1232,1326,2,1233), (1329,1366,1,1377), (4256,4293,1,11520), (4295,4295,1,11559),
  (4301,4301,1,11565), (5024,5103,1,43888), (5104,5109,1,5112), (7305,7305,1,7306), (7312,7354,1,4304),
  (7357,7359,1,4349), (7680,7828,2,7681), (7838,7838,1,223), (7840,7934,2,7841), (7944,7951,1,7936),
  (7960,7965,1,7952), (7976,7983,1,7968), (7992,7999,1,7984), (8008,8013,1,8000), (8025,8031,2,8017),
  (8040,8047,1,8032), (8072,8079,1,8064), (8088,8095,1,8080), (8104,8111,1,8096), (8120,8121,1,8112),
  (8122,8123,1,8048), (8124,8124,1,8115), (8136,8139,1,8050), (8140,8140,1,8131), (8152,8153,1,8144),
  (8154,8155,1,8054), (8168,8169,1,8160), (8170,8171,1,8058), (8172,8172,1,8165), (8184,8185,1,8056),
  (8186,8187,1,8060), (8188,8188,1,8179), (8486,8486,1,969), (8490,8490,1,107), (8491,8491,1,229),
  (8498,8498,1,8526), (8544,8559,1,8560), (8579,8579,1,8580), (9398,9423,1,9424),
  (11264,11311,1,11312), (11360,11360,1,11361), (11362,11362,1,619), (11363,11363,1,7549),
  (11364,11364,1,637), (11367,11371,2,11368), (11373,11373,1,593), (11374,11374,1,625),
  (11375,11375,1,592), (11376,11376,1,594), (11378,11378,1,11379), (11381,11381,1,11382),
  (11390,11391,1,575), (11392,11490,2,11393), (11499,11501,2,11500), (11506,11506,1,11507),
  (42560,42604,2,42561), (42624,42650,2,42625), (42786,42798,2,42787), (42802,42862,2,42803),
  (42873,42875,2,42874), (42877,42877,1,7545), (42878,42886,2,42879), (42891,42891,1,42892),
  (42893,42893,1,613), (42896,42898,2,42897), (42902,42920,2,42903), (42922,42922,1,614),
  (42923,42923,1,604), (42924,42924,1,609), (42925,42925,1,620), (42926,42926,1,618),
  (42928,42928,1,670), (42929,42929,1,647), (42930,42930,1,669), (42931,42931,1,43859),
  (42932,42946,2,42933), (42948,42948,1,42900), (42949,42949,1,642), (42950,42950,1,7566),
  (42951,42953,2,42952), (42955,42955,1,612), (42956,42970,2,42957), (42972,42972,1,411),
  (42997,42997,1,42998), (65313,65338,1,65345), (66560,66599,1,66600), (66736,66771,1,66776),
  (66928,66938,1,66967), (66940,66954,1,66979), (66956,66962,1,66995), (66964,66965,1,67003),
  (68736,68786,1,68800), (68944,68965,1,68976), (71840,71871,1,71872), (93760,93791,1,93792),
  (93856,93880,1,93883), (125184,125217,1,125218)
  ] : List (Nat × Nat × Nat × Nat)).map fun (a, b, s, p) => ⟨a, b, s, p⟩

/-- Minúscula de `c` segundo os intervalos `rs`. -/
def lowerWith (rs : List LowerRange) (c : Char) : Char :=
  match rs.find? (·.has c.toNat) with
  | some r => Char.ofNat (r.para + (c.toNat - r.ini))
  | none => c

/-- **Referência**: a minúscula simples do Unicode. -/
def lowerSpec (c : Char) : Char := lowerWith lowerRanges c

/-- Os intervalos que tocam a página `k` (códigos de `256 k` a `256 k + 255`). -/
def lowerPage (k : Nat) : List LowerRange :=
  lowerRanges.filter fun r => r.ini / 256 ≤ k && k ≤ r.fim / 256

/-- As páginas até a última que tem maiúsculas (U+1E9xx). -/
def lowerPages : Array (List LowerRange) := Array.ofFn (n := 490) fun k => lowerPage k

/-- Minúscula simples do Unicode. -/
def lowerChar (c : Char) : Char :=
  if c.val < 128 then c.toLower else lowerWith (lowerPages.getD (c.toNat / 256) []) c

theorem find?_lowerPage (n : Nat) :
    (lowerPage (n / 256)).find? (·.has n) = lowerRanges.find? (·.has n) := by
  unfold lowerPage
  rw [List.find?_filter]
  congr 1; funext r
  cases h : r.has n with
  | false => simp
  | true =>
    simp only [LowerRange.has, Bool.and_eq_true, decide_eq_true_eq] at h
    have h1 := Nat.div_le_div_right (c := 256) h.1.1
    have h2 := Nat.div_le_div_right (c := 256) h.1.2
    simp [h1, h2]

/-- **A versão que executa é a de referência.** -/
theorem lowerChar_eq (c : Char) : lowerChar c = lowerSpec c := by
  unfold lowerChar
  split
  next h =>
    have hn : c.toNat < 128 := h
    have key : ∀ i : Fin 128, (Char.ofNat i.val).toLower = lowerSpec (Char.ofNat i.val) := by decide +kernel
    simpa using key ⟨c.toNat, hn⟩
  next =>
    unfold lowerSpec lowerWith
    have hp : (lowerPages.getD (c.toNat / 256) []).find? (·.has c.toNat) = lowerRanges.find? (·.has c.toNat) := by
      by_cases hk : c.toNat / 256 < 490
      · have : lowerPages.getD (c.toNat / 256) [] = lowerPage (c.toNat / 256) := by
          simp [lowerPages, Array.getD, hk]
        rw [this, find?_lowerPage]
      · have : lowerPages.getD (c.toNat / 256) [] = [] := by simp [lowerPages, Array.getD, hk]
        rw [this, List.find?_nil]
        have hb : lowerRanges.all (fun r => r.fim < 490 * 256) = true := by decide +kernel
        symm; rw [List.find?_eq_none]
        intro r hr hh
        have := of_decide_eq_true (List.all_eq_true.mp hb r hr)
        simp only [LowerRange.has, Bool.and_eq_true, decide_eq_true_eq] at hh
        omega
    rw [hp]

end Tabulean
