import Tabulean.Proof.ParquetNulls
import Tabulean.Proof.ParquetRoundtrip

/-! # Ida e volta de colunas com nulos

`read_write_fixed`: gravar um dataframe de colunas de largura fixa, com ou sem nulos, e ler o resultado devolve
as mesmas linhas. O conteúdo de uma linha nula no buffer pode mudar (o escritor não o grava), e um bitmap sem
nenhum nulo volta como `none`; por isso a conclusão é sobre as linhas (`toRows`), não sobre os buffers. -/

namespace Tabulean.Parquet
open Tabulean.IO Tabulean.Thrift
open IO.K

/-! ## Da cadeia de páginas à coluna -/

/-- Uma coluna de largura fixa de `n` linhas, com ou sem bitmap. -/
structure Fixed (c : RawCol) (n w : Nat) (src : ByteArray) : Prop where
  width : width c.t = w
  pos : 0 < w
  valid : ValidOK c.valid n
  vals : c.vals = .fixed w src
  size : src.size = n * w
  small : n * 8 < USize.size
  wide : n * w < USize.size

/-- O que vale em toda página gravada: começa num múltiplo de 8 e tem menos de 2³² linhas. -/
def PageOK (s e : Nat) : Prop := s % 8 = 0 ∧ e - s < 2 ^ 32

theorem size_defLevels_lt {valid : Option ByteArray} {n s e : Nat} (hv : ValidOK valid n) (hse : s < e) (hen : e ≤ n)
    (hp : PageOK s e) (c : Nat) : (E.defLevels valid s e c).size < 2 ^ 32 := by
  obtain ⟨h1, h2⟩ := hp
  have hd : (E.defLevels none s e c).size < 2 ^ 32 := by
    rw [defLevels_none]
    have := length_venc 10 ((e - s) * 2)
    simp only [← ByteArray.size_data, denseLevels, List.size_toArray, List.length_append, List.length_singleton]; omega
  cases valid with
  | none => exact hd
  | some bm =>
    by_cases hc : c = e - s
    · have : E.defLevels (some bm) s e c = E.defLevels none s e c := by
        simp only [E.defLevels, hc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      rw [this]; exact hd
    · have := (defLevels_some (bm := bm) h1 hse (by have := (hv bm rfl).1; omega) hc).1
      have := length_venc 10 ((e - s + 7) / 8 * 2 + 1)
      omega

/-- `pb` aponta para os níveis `L` e os valores `V` de uma página, no próprio arquivo ou na página descomprimida. -/
structure Located (pb : PageBuf) (L V : ByteArray) : Prop where
  lsmall : pb.lb.size < USize.size
  vsmall : pb.vb.size < USize.size
  le : pb.le = pb.ls + L.size
  ve : pb.ve = pb.vs + V.size
  lfit : pb.le ≤ pb.lb.size
  vfit : pb.ve ≤ pb.vb.size
  levels : ∀ i < L.size, gb pb.lb (pb.ls + i) = gb L i
  vals : ∀ i < V.size, gb pb.vb (pb.vs + i) = gb V i

/-- O que a leitura pede do codec, para páginas com `P`: o leitor acha níveis e valores de cada página, e o tamanho
descomprimido declarado cabe em 64 bits. -/
structure CodecOK (o : WriteOpts) (n : Nat) (P : Nat → Nat → Prop) : Prop where
  page : ∀ s e, s % 8 = 0 → e ≤ s + max 8 (o.pageRows / 8 * 8) → P s e
  aligned : ∀ s e, P s e → PageOK s e
  usize : ∀ {c : RawCol} {w : Nat} {src : ByteArray}, Fixed c n w src → ∀ s e, P s e → s < e → e ≤ n →
    (plainPage o c s e).body.size < 2 ^ 64 → (plainPage o c s e).usize < 2 ^ 64
  read : ∀ {c : RawCol} {w : Nat} {src : ByteArray}, Fixed c n w src → ∀ s e (pre suf : ByteArray) (row : Nat), P s e → s < e → e ≤ n →
    (pre ++ (plainPage o c s e).bytes ++ suf).size < USize.size →
    ∃ pb, pageBuf true (pre ++ (plainPage o c s e).bytes ++ suf) o.codec.id (plainRec o c s e pre.size row (physOf c.t)) = .ok pb ∧
      Located pb (E.defLevels c.valid s e (E.countValid c.valid s e)) (E.compactFixed w src c.valid s e (E.countValid c.valid s e))

/-- Gravação sem compressão. -/
theorem codecOK_plain {o : WriteOpts} (n : Nat) (hc : o.codec = .uncompressed) (hpg : o.pageRows < 2 ^ 32) : CodecOK o n PageOK where
  page s e h1 h2 := ⟨h1, by omega⟩
  aligned _ _ h := h
  usize _ s e h1 h2 h3 := usizeOK_plain hc s e h1 h2 h3
  read := by
    intro c w src hF s e pre suf row hP hse hen hbu
    obtain ⟨A, B, e1, e2⟩ := pageBuf_plain hc hF.vals s e pre suf hbu row (physOf c.t) (size_defLevels_lt hF.valid hse hen hP _)
    refine ⟨_, e2, ?_⟩
    generalize pre ++ (plainPage o c s e).bytes ++ suf = bs at *
    generalize E.defLevels c.valid s e (E.countValid c.valid s e) = L at *
    generalize E.compactFixed w src c.valid s e (E.countValid c.valid s e) = V at *
    have hz : bs.size = A.size + L.size + V.size + B.size := by rw [e1]; simp only [ByteArray.size_append]
    refine ⟨hbu, hbu, rfl, rfl, by dsimp only; omega, by dsimp only; omega, fun i hi => ?_, fun i hi => ?_⟩
    · dsimp only
      rw [e1, gb_append, gb_append, gb_append]; simp only [ByteArray.size_append]
      rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]; congr 1; omega
    · dsimp only
      rw [e1, gb_append, gb_append]; simp only [ByteArray.size_append]
      rw [ite_eq_left (by omega), ite_eq_right (by omega)]; congr 1; omega

/-- Uma página da cadeia leva o estado das linhas `[0, s)` ao das linhas `[0, e)`. -/
theorem decodeStep_page {P : Nat → Nat → Prop} {o : WriteOpts} {c : RawCol} {n w : Nat} {src : ByteArray} (hC : CodecOK o n P)
    (hF : Fixed c n w src) {s e : Nat} {j : Job} (pre suf : ByteArray) (hse : s < e) (hen : e ≤ n) (hPs : P s e)
    (hbu : (pre ++ (plainPage o c s e).bytes ++ suf).size < USize.size) (hd : j.1.get = .ok none)
    (hp : j.2.1 = plainRec o c s e pre.size s (physOf c.t))
    (ht : j.2.2.get = pageBuf true (pre ++ (plainPage o c s e).bytes ++ suf) o.codec.id j.2.1) {st : ColState}
    (hG : Got (vbit c.valid) src n w s st) : ∃ st', decodeStep c.t j st = .ok (.yield st') ∧ Got (vbit c.valid) src n w e st' := by
  have hU := usize_big
  have hn := hF.small
  have hP := hC.aligned s e hPs
  have hw48 : w = 4 ∨ w = 8 ∨ w = 16 := by
    have h1 := hF.width; have h2 := hF.pos; subst h1; cases h : c.t <;> simp [width, h] at h2 ⊢
  have hcv := countValid_eq hF.valid (Nat.le_of_lt hse) hen hP.1 (by omega)
  obtain ⟨pb, e2, hloc⟩ := hC.read hF s e pre suf s hPs hse hen hbu
  obtain ⟨v1, v2⟩ := compactFixed_page hw48 hF.valid hF.size (Nat.le_of_lt hse) hen hP.1 hn hF.wide
  have hlv := defLevels_page (b := pb.lb) (p := pb.ls) hF.valid hse hen hP.1 hn hloc.lsmall
  rw [← hcv] at v1 v2 hlv
  rw [← hp, ← ht] at e2
  dsimp only at hlv
  have hrow : j.2.1.row = s := by rw [hp]; rfl
  have henc : j.2.1.enc = pageEnc (physOf c.t) 0 := by rw [hp]; rfl
  have hnv : j.2.1.nv = e - s := by rw [hp]; rfl
  generalize pre ++ (plainPage o c s e).bytes ++ suf = bs at *
  generalize E.defLevels c.valid s e (E.countValid c.valid s e) = L at *
  generalize E.compactFixed w src c.valid s e (E.countValid c.valid s e) = V at *
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8⟩ := hloc
  obtain ⟨pv, k1, k2⟩ := hlv (by omega) x7
  rw [← x3] at k1
  have hb := decodeInto_page (t := c.t) (p := vbit c.valid) (src := src) (pv := pv) (n := n) hF.width hF.pos hse hen hP.1 hn hF.wide j.2.1
    pb st none henc hnv x2 (by rw [← hcv]; exact k1) (by rw [← hcv]; exact k2) (by rw [← hcv]; omega) x6 (by
      intro i h1 h2 h3 k hk
      have hlt : cnt (vbit c.valid) s (i - s) * w + w ≤ V.size := by
        have := cnt_mono (vbit c.valid) s (show i + 1 - s ≤ e - s by omega)
        rw [cnt_succ _ h1, h3, ite_eq_left rfl] at this
        rw [v1, hcv, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ this
      rw [← v2 i h1 h2 h3 k hk, Nat.add_assoc]
      exact x8 _ (by omega)) hG
  obtain ⟨st', g1, g2⟩ := hb
  refine ⟨st', ?_, g2⟩
  unfold decodeStep
  rw [hd, e2, hrow]
  simp only [bind, Except.bind]
  rw [g1]; rfl

/-- Percorrer a cadeia preenche valores, bitmap e contagem de nulos. -/
theorem finish_fixed {P : Nat → Nat → Prop} {o : WriteOpts} {c : RawCol} {bs : ByteArray} {n w : Nat} {src : ByteArray} (hC : CodecOK o n P)
    (hF : Fixed c n w src) (hbu : bs.size < USize.size) {s r : Nat} {js : List Job} (h : ChainP P o c bs s js r) :
    r ≤ n → ∀ st, Got (vbit c.valid) src n w s st →
      ∃ st', forIn js st (decodeStep c.t) = .ok st' ∧ Got (vbit c.valid) src n w r st' := by
  induction h with
  | nil s => intro _ st h; exact ⟨st, rfl, h⟩
  | @cons s e r j js pre suf hse hP hb hd hp ht h ih =>
    intro hr st hG
    have her := h.chain.le
    subst hb
    obtain ⟨st1, i1, i2⟩ := decodeStep_page hC hF pre suf hse (by omega) hP hbu hd hp ht hG
    obtain ⟨st2, j1, j2⟩ := ih hr st1 i2
    exact ⟨st2, by rw [List.forIn_cons, i1]; exact j1, j2⟩

theorem got_init {c : RawCol} {n w : Nat} {src : ByteArray} (hw : width c.t = w) (p : Nat → Bool) :
    Got p src n w 0 (initState c.t n) := by
  refine ⟨?_, Buf.size_replicate _ _, fun i => ?_, fun i hi => absurd hi (by omega), by simp [initState, cnt]⟩
  · simp only [initState, hw]; exact Buf.size_replicate _ _
  · simp only [Nat.not_lt_zero, decide_false, Bool.false_and]; exact bitAt_zero (gb_replicate _ _)

/-- **A coluna com nulos volta:** a tarefa devolve um estado com a validade, os valores das linhas válidas e a contagem
de nulos da coluna gravada. -/
theorem columnTask_fixed {P : Nat → Nat → Prop} {o : WriteOpts} {cols : Array RawCol} {c : RawCol} {l1 l2 : List RawCol} {n w : Nat} {src : ByteArray}
    (hC : CodecOK o n P) (hd : o.dictionary = false) (hcols : cols.toList = l1 ++ c :: l2)
    (h1 : ∀ x ∈ l1, x.name ≠ c.name) (h2 : ∀ x ∈ l2, x.name ≠ c.name) (hF : Fixed c n w src) (tail : ByteArray)
    {bs : ByteArray} (hbs : bs = magic ++ joined (allPieces (chunksOf cols n o)) ++ tail) (hus : bs.size < USize.size)
    {fm : FileMeta} (hfm : fm.leaves = cols.map leafOf) (par : Bool) :
    ∃ tk, columnTask bs fm (groupSpec cols o.codec (layoutOf cols n o) 4).toArray n par c.name c.t = .ok tk ∧
      ∃ st, Got (vbit c.valid) src n w n st ∧
        tk.get = .ok { vals := st.vals, offs := .empty, valid := if st.nulls == 0 then none else some st.valid } :=
  columnTask_loop (P := P) (I := fun s => s % 8 = 0) (R := Got (vbit c.valid) src n w n) hd hcols h1 h2
    (by rw [hF.width]; exact hF.pos) hF.small (by rw [hF.width]; exact hF.wide) tail hbs hus hfm par rfl
    (fun s (hs : s % 8 = 0) => by show (s + _) % 8 = 0; omega) (fun s (hs : s % 8 = 0) => by show (s + _) % 8 = 0; omega)
    hC.page (hC.usize hF)
    (fun _ hch => finish_fixed hC hF hus hch (Nat.le_refl n) _ (got_init hF.width _))

/-! ## Da coluna lida às linhas -/

theorem buf32_get {n : Nat} (a b : Buf UInt32 n) (i : Fin n)
    (h : ∀ k < 4, gb a.bytes (i.val * 4 + k) = gb b.bytes (i.val * 4 + k)) : a.get i = b.get i := by
  have ha : a.bytes.size = n * 4 := a.size_eq
  have hb : b.bytes.size = n * 4 := b.size_eq
  have hu := a.lt_usize
  have hi := i.isLt
  show W32.read a.bytes i.val = W32.read b.bytes i.val
  unfold W32.read
  rw [dite_eq_left ⟨by omega, by omega⟩, dite_eq_left ⟨by omega, by omega⟩]
  apply W32.uget_congr
  intro k hka hkb h1 h2
  rw [toNat_ofNat_lt (by omega)] at h1 h2
  have := h (k - i.val * 4) (by omega)
  rw [show i.val * 4 + (k - i.val * 4) = k by omega, gb_lt hka, gb_lt hkb] at this
  exact this

theorem buf64_get {n : Nat} (a b : Buf UInt64 n) (i : Fin n)
    (h : ∀ k < 8, gb a.bytes (i.val * 8 + k) = gb b.bytes (i.val * 8 + k)) : a.get i = b.get i := by
  have ha : a.bytes.size = n * 8 := a.size_eq
  have hb : b.bytes.size = n * 8 := b.size_eq
  have hu := a.lt_usize
  have hi := i.isLt
  show W64.read a.bytes i.val = W64.read b.bytes i.val
  unfold W64.read
  rw [dite_eq_left ⟨by omega, by omega⟩, dite_eq_left ⟨by omega, by omega⟩]
  apply W64.uget_congr
  intro k hka hkb h1 h2
  rw [toNat_ofNat_lt (by omega)] at h1 h2
  have := h (k - i.val * 8) (by omega)
  rw [show i.val * 8 + (k - i.val * 8) = k by omega, gb_lt hka, gb_lt hkb] at this
  exact this

theorem bitmap_get {n : Nat} (b : Bitmap n) (i : Fin n) : b.get i = bitAt b.bytes i.val := by
  have hb : b.bytes.size = (n + 7) / 8 := b.size_eq.trans (Nat.mul_one _)
  have hi := i.isLt
  unfold Bitmap.get bitAt bit8
  congr 3

/-- O bitmap e os bytes de uma coluna do dataframe, vistos pelo escritor. -/
theorem fixed_rawOf {t : DType} {n : Nat} (nm : String) (c : Column t n) (hw : 0 < width t) (hn : n * 16 < USize.size) :
    Fixed (rawOf nm c) n (width t) (srcOf (rawOf nm c)) := by
  have := Nat.mul_le_mul_left n (width_le_16 t)
  refine ⟨rfl, hw, ?_, ?_, ?_, by omega, by omega⟩
  · intro bm hbm
    simp only [rawOf, Option.mem_def, Option.map_eq_some_iff] at hbm
    obtain ⟨v, _, rfl⟩ := hbm
    have : v.bytes.size = (n + 7) / 8 := v.size_eq.trans (Nat.mul_one _)
    exact ⟨by omega, v.lt_usize⟩
  · cases t <;> first | rfl | (simp [width] at hw)
  · cases t <;> first | exact c.data.size_eq | exact size_widen (by omega) _ _ | exact size_bigEndian128 c.data | (simp [width] at hw)

theorem vbit_rawOf {t : DType} {n : Nat} (nm : String) (c : Column t n) (i : Fin n) : vbit (rawOf nm c).valid i.val = c.validAt i := by
  obtain ⟨d, v⟩ := c
  cases v with
  | none => rfl
  | some v => exact (bitmap_get v i).symm

/-- Um buffer com os mesmos bytes nas linhas válidas dá uma coluna com as mesmas linhas. -/
theorem mkColumn_got {t : DType} {n : Nat} (nm : String) (c : Column t n) (hw : 0 < width t) (hn16 : n * 16 < USize.size) {st : ColState}
    (h : Got (vbit (rawOf nm c).valid) (srcOf (rawOf nm c)) n (width t) n st) :
    ∃ c', mkColumn t n { vals := st.vals, offs := .empty, valid := if st.nulls == 0 then none else some st.valid } = .ok c' ∧
      ∀ i, c'.get i = c.get i := by
  have hU := usize_big
  obtain ⟨z1, z2, z3, z4, z5⟩ := h
  have hn : n * 8 < USize.size := by omega
  have hwn : n * width t ≤ n * 16 := Nat.mul_le_mul_left _ (width_le_16 t)
  obtain ⟨vd, hv1, hv2⟩ : ∃ vd : Option (Bitmap n), (∀ (d : t.Store n) i, Column.validAt ⟨d, vd⟩ i = c.validAt i) ∧
      ∀ d : t.Store n, mkStore t n { vals := st.vals, offs := .empty, valid := if st.nulls == 0 then none else some st.valid } = .ok d →
        mkColumn t n { vals := st.vals, offs := .empty, valid := if st.nulls == 0 then none else some st.valid } = .ok ⟨d, vd⟩ := by
    by_cases h0 : st.nulls = 0
    · refine ⟨none, fun d i => ?_, fun d hd => ?_⟩
      · have hall := cnt_all.1 (show cnt (vbit (rawOf nm c).valid) 0 n = n by have := cnt_le (vbit (rawOf nm c).valid) 0 n; omega)
        have := hall i.val i.isLt
        rw [Nat.zero_add, vbit_rawOf] at this
        exact this.symm
      · unfold mkColumn; rw [hd]; simp only [h0, beq_self_eq_true, ↓reduceIte]; rfl
    · have hz : st.valid.size = (n + 7) / 8 * 1 := by omega
      have hl : st.valid.size < USize.size := by omega
      refine ⟨some ⟨st.valid, hz, hl⟩, fun d i => ?_, fun d hd => ?_⟩
      · show Bitmap.get _ i = _
        rw [bitmap_get]
        show bitAt st.valid i.val = _
        rw [z3, vbit_rawOf]; simp [i.isLt]
      · unfold mkColumn; rw [hd]
        simp only [show (st.nulls == 0) = false by simpa using h0, Bool.false_eq_true, ↓reduceIte]
        rw [dite_eq_left (show st.valid.size = (n + 7) / 8 * 1 ∧ st.valid.size < USize.size from ⟨hz, hl⟩)]; rfl
  obtain ⟨d, hd1, hd2⟩ : ∃ d : t.Store n,
      mkStore t n { vals := st.vals, offs := .empty, valid := if st.nulls == 0 then none else some st.valid } = .ok d ∧
      ∀ i, c.validAt i = true → t.load d i = t.load c.data i := by
    have hl2 : st.vals.size < USize.size := by omega
    have key : ∀ i : Fin n, c.validAt i = true → ∀ k < width t, gb st.vals (i.val * width t + k) = gb (srcOf (rawOf nm c)) (i.val * width t + k) :=
      fun i hi k hk => z4 i.val i.isLt (by rw [vbit_rawOf]; exact hi) k hk
    cases t <;> first
      | (simp [width] at hw; done)
      | (refine ⟨_, dite_eq_left (show st.vals.size = n * 4 ∧ n * 8 < USize.size from ⟨z1, hn⟩), fun i hi => ?_⟩
         refine congrArg UInt8.toInt8 ((Buf.get_ofFn (α := UInt8) ..).trans ?_)
         refine (congrArg UInt32.toUInt8 ((rd32_rowEq (key i hi)).trans (rd32_widen (by omega) _ c.data i))).trans ?_
         exact narrow_wide8 _ _)
      | (refine ⟨_, dite_eq_left (show st.vals.size = n * 4 ∧ n * 8 < USize.size from ⟨z1, hn⟩), fun i hi => ?_⟩
         refine congrArg UInt16.toInt16 ((Buf.get_ofFn (α := UInt16) ..).trans ?_)
         refine (congrArg UInt32.toUInt16 ((rd32_rowEq (key i hi)).trans (rd32_widen (by omega) _ c.data i))).trans ?_
         exact narrow_wide16 _ _)
      | (refine ⟨_, dite_eq_left (show st.vals.size = n * 4 ∧ n * 8 < USize.size from ⟨z1, hn⟩), fun i hi => ?_⟩
         refine ((Buf.get_ofFn (α := UInt8) ..).trans ?_)
         refine (congrArg UInt32.toUInt8 ((rd32_rowEq (key i hi)).trans (rd32_widen (by omega) _ c.data i))).trans ?_
         exact narrow_wide8 _ _)
      | (refine ⟨_, dite_eq_left (show st.vals.size = n * 4 ∧ n * 8 < USize.size from ⟨z1, hn⟩), fun i hi => ?_⟩
         refine ((Buf.get_ofFn (α := UInt16) ..).trans ?_)
         refine (congrArg UInt32.toUInt16 ((rd32_rowEq (key i hi)).trans (rd32_widen (by omega) _ c.data i))).trans ?_
         exact narrow_wide16 _ _)
      | (refine ⟨⟨st.vals, z1, hl2⟩, ?_, fun i hi => ?_⟩
         · exact dite_eq_left (show st.vals.size = n * _ ∧ _ from ⟨z1, hl2⟩)
         · simp only [DType.load, DType.splitMap, DType.ofRaw, Layout.load]
           rw [buf32_get (⟨st.vals, z1, hl2⟩ : Buf UInt32 n) c.data i (key i hi)])
      | (refine ⟨⟨st.vals, z1, hl2⟩, ?_, fun i hi => ?_⟩
         · exact dite_eq_left (show st.vals.size = n * _ ∧ _ from ⟨z1, hl2⟩)
         · simp only [DType.load, DType.splitMap, DType.ofRaw, Layout.load]
           rw [buf64_get (⟨st.vals, z1, hl2⟩ : Buf UInt64 n) c.data i (key i hi)])
      | (refine ⟨_, dite_eq_left (show st.vals.size = n * 16 ∧ n * 8 < USize.size from ⟨z1, hn⟩), fun i hi => ?_⟩
         have k' : ∀ k < 16, gb st.vals (i.val * 16 + k) = gb (bigEndian128 c.data) (i.val * 16 + k) := fun k hk => key i hi k hk
         have e1 := half128_get (bigEndian128 c.data) 15 hn i
         have e2 := half128_get (bigEndian128 c.data) 7 hn i
         rw [half128_lo] at e1; rw [half128_hi] at e2
         simp only [DType.load, DType.splitMap, DType.ofRaw, Layout.load, Buf128.get, half128_get]
         rw [be8_congr k' (by omega) (by omega), be8_congr k' (o := 7) (by omega) (by omega), ← e1, ← e2])
  refine ⟨⟨d, vd⟩, hv2 d hd1, fun i => ?_⟩
  rw [Column.get_eq_validAt, Column.get_eq_validAt, hv1]
  split
  · rename_i hi; rw [hd2 i hi]
  · rfl

/-! ## O arquivo inteiro -/

/-- A tarefa de cada coluna de largura fixa do arquivo `bs` devolve a validade, os valores das linhas válidas e a contagem
de nulos da coluna gravada. -/
def ColsRead (o : WriteOpts) (cols : Array RawCol) (n : Nat) (bs : ByteArray) (fm : FileMeta) (par : Bool) : Prop :=
  ∀ {c : RawCol} {l1 l2 : List RawCol} {w : Nat} {src : ByteArray}, cols.toList = l1 ++ c :: l2 → (∀ x ∈ l1, x.name ≠ c.name) →
    (∀ x ∈ l2, x.name ≠ c.name) → Fixed c n w src →
    ∃ tk, columnTask bs fm (groupSpec cols o.codec (layoutOf cols n o) 4).toArray n par c.name c.t = .ok tk ∧
      ∃ st, Got (vbit c.valid) src n w n st ∧
        tk.get = .ok { vals := st.vals, offs := .empty, valid := if st.nulls == 0 then none else some st.valid }

/-- As colunas do arquivo, lidas na ordem do schema, têm as mesmas linhas. `l1` são as já vistas. -/
theorem buildCols_of {o : WriteOpts} {cols : Array RawCol} {n : Nat} {bs : ByteArray} {fm : FileMeta} {par : Bool}
    (hR : ColsRead o cols n bs fm par) (hnd : (cols.toList.map (·.name)).Nodup) (hn : n * 16 < USize.size) {σ : Schema} (cs : Cols σ n) :
    ∀ l1, cols.toList = l1 ++ rawList cs → (∀ p ∈ σ, 0 < width p.2) →
      ∃ tks, (σ.mapM fun (nm, t) => columnTask bs fm (groupSpec cols o.codec (layoutOf cols n o) 4).toArray n par nm t) =
          .ok tks ∧ ∃ cs', buildCols.go n σ tks = .ok cs' ∧ ∀ i, cs'.row i = cs.row i := by
  induction cs with
  | nil => intro l1 _ _; exact ⟨[], rfl, .nil, rfl, fun _ => rfl⟩
  | @cons n σ nm t c rest ih =>
    intro l1 hl hD
    have d1 := hD _ List.mem_cons_self
    rw [hl] at hnd
    simp only [rawList, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons, List.mem_map, List.mem_cons] at hnd
    obtain ⟨_, ⟨n2, _⟩, n3⟩ := hnd
    obtain ⟨tk, k1, st, k2, k3⟩ := hR (l1 := l1) (l2 := rawList rest) hl
      (fun x hx he => n3 _ ⟨x, hx, rfl⟩ _ (Or.inl rfl) he) (fun x hx he => n2 ⟨x, hx, he⟩) (fixed_rawOf nm c d1 hn)
    obtain ⟨c', c1, c2⟩ := mkColumn_got nm c d1 hn k2
    obtain ⟨tks, t1, cs', t2, t3⟩ := ih hR hn (l1 ++ [rawOf nm c]) (by rw [hl]; simp [rawList])
      fun p hp => hD p (List.mem_cons_of_mem _ hp)
    refine ⟨tk :: tks, ?_, .cons nm c' cs', ?_, fun i => ?_⟩
    · rw [List.mapM_cons]
      have k1' : columnTask bs fm (groupSpec cols o.codec (layoutOf cols n o) 4).toArray n par nm t = .ok tk := k1
      simp only [k1', t1]; rfl
    · simp only [buildCols.go, k3, bind, Except.bind, c1, t2]; rfl
    · simp only [Cols.row, c2, t3]; rfl

theorem fixed_vals {σ : Schema} {n : Nat} (cs : Cols σ n) (h : ∀ p ∈ σ, 0 < width p.2) : ∀ c ∈ rawList cs,
    ∃ w src, c.vals = .fixed w src := by
  induction cs with
  | nil => intro c hc; simp [rawList] at hc
  | @cons n σ nm t d rest ih =>
    intro c hc
    simp only [rawList, List.mem_cons] at hc
    rcases hc with rfl | hc
    · have h1 := h _ List.mem_cons_self
      cases t <;> first | exact ⟨_, _, rfl⟩ | (simp [width] at h1)
    · exact ih (fun p hp => h p (List.mem_cons_of_mem _ hp)) c hc

/-- O que a ida e volta com nulos supõe: opções sem dicionário e sem compressão, schema só com colunas de largura fixa
(int32, int64, float32, float64 e timestamp), com ou sem nulos, nomes diferentes e tamanhos que cabem no formato e na
memória. `pageRows` é o limite de linhas por página, que na página V1 guarda o tamanho dos níveis em 32 bits. -/
structure WritableFixed {σ : Schema} (df : DataFrame σ) (o : WriteOpts) : Prop where
  dictionary : o.dictionary = false
  codec : o.codec = .uncompressed
  pageRows : o.pageRows < 2 ^ 32
  names : σ.Distinct
  cols : ∀ p ∈ σ, 0 < width p.2
  ncols : σ.length + 1 < 2 ^ 64
  nameSize : ∀ p ∈ σ, p.1.toUTF8.size < 2 ^ 64
  footer : footerSize df o < 2 ^ 32
  file : fileSize df o < USize.size
  rows : df.nrows * 16 < USize.size

/-- A ida e volta, se a tarefa de cada coluna devolve a coluna gravada. -/
theorem read_write_cols {σ : Schema} (df : DataFrame σ) (o : WriteOpts) (parallel : Bool)
    (hR : ∀ (tail bs : ByteArray) (fm : FileMeta), bs = magic ++ joined (allPieces (chunksOf (rawCols df.cols #[]) df.nrows o)) ++ tail →
      bs.size = fileSize df o → fm.leaves = (rawCols df.cols #[]).map leafOf → ColsRead o (rawCols df.cols #[]) df.nrows bs fm parallel)
    (hF : FooterFits (rawCols df.cols #[]) df.nrows o) (hnm : σ.Distinct) (hcols : ∀ p ∈ σ, 0 < width p.2)
    (hrows : df.nrows * 16 < USize.size) :
    ∃ bs df', writeBytes df o = .ok bs ∧ readBytes σ bs parallel = .ok df' ∧ df'.toRows = df.toRows := by
  have hl : (rawCols df.cols #[]).toList = [] ++ rawList df.cols := by rw [rawCols_eq]
  have hw := writeRaw_eq _ _ _ hF.file
  have hz : (writeRaw (rawCols df.cols #[]) df.nrows o).size = fileSize df o := by
    rw [hw]
    simp only [ByteArray.size_append, size_magic, size_le32, size_body, fileSize, footerSize]
  obtain ⟨tks, t1, cs', t2, t3⟩ := buildCols_of (cols := rawCols df.cols #[]) (hR _ _
      { numRows := df.nrows, leaves := (rawCols df.cols #[]).map leafOf
        rowGroups := (groupSpec (rawCols df.cols #[]) o.codec (layoutOf (rawCols df.cols #[]) df.nrows o) 4).toArray }
      (by dsimp only at hw; rw [hw, ByteArray.append_assoc, ByteArray.append_assoc]) hz rfl)
    (by rw [hl, List.nil_append, rawList_names]; exact hnm) hrows df.cols [] hl hcols
  refine ⟨writeRaw (rawCols df.cols #[]) df.nrows o, ⟨df.nrows, cs', df.small⟩, ?_, ?_, ?_⟩
  · unfold writeBytes; simp [hnm]
  · unfold readBytes
    rw [readFooter_writeRaw hF]
    simp only [bind, Except.bind, checkRows_writer, df.small, ↓reduceDIte]
    unfold buildCols
    simp only [t1, bind, Except.bind, t2]
    rw [nanosCols_written (cols := rawCols df.cols #[]) rfl]
    rfl
  · exact congrArg List.ofFn (funext t3)

/-- A ida e volta para qualquer codec que cumpra `CodecOK`, sem dicionário. -/
theorem read_write_of {P : Nat → Nat → Prop} {σ : Schema} (df : DataFrame σ) (o : WriteOpts) (hd : o.dictionary = false)
    (hC : CodecOK o df.nrows P) (hF : FooterFits (rawCols df.cols #[]) df.nrows o) (hnm : σ.Distinct)
    (hcols : ∀ p ∈ σ, 0 < width p.2) (hrows : df.nrows * 16 < USize.size) (parallel : Bool := true) :
    ∃ bs df', writeBytes df o = .ok bs ∧ readBytes σ bs parallel = .ok df' ∧ df'.toRows = df.toRows :=
  read_write_cols df o parallel (fun tail _ _ hbs hz hfm _ _ _ _ _ hl h1 h2 hx =>
    columnTask_fixed hC hd hl h1 h2 hx tail hbs (by rw [hz]; exact hF.file) hfm parallel) hF hnm hcols hrows

/-- **Ida e volta com nulos:** gravar um dataframe de colunas de largura fixa, com ou sem nulos, e ler o resultado, com
ou sem paralelismo, devolve as mesmas linhas, na mesma ordem. -/
theorem read_write_fixed {σ : Schema} (df : DataFrame σ) (o : WriteOpts) (h : WritableFixed df o) (parallel : Bool := true) :
    ∃ bs df', writeBytes df o = .ok bs ∧ readBytes σ bs parallel = .ok df' ∧ df'.toRows = df.toRows := by
  exact read_write_of df o h.dictionary (codecOK_plain _ h.codec h.pageRows)
    (footerFits_of_fixed h.dictionary h.codec (fixed_vals _ h.cols) h.ncols h.nameSize h.footer h.file) h.names h.cols h.rows parallel

end Tabulean.Parquet
