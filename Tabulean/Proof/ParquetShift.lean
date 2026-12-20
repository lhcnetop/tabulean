import Tabulean.Proof.ParquetDictPage

/-! # Decodificar uma página não depende de onde ela cai

A mesma página, decodificada em dois buffers e a partir de posições diferentes, escreve os mesmos bytes nos dois e não toca
no resto (`Twin`). Vale para qualquer página que o leitor aceite, inclusive de arquivos malformados: nada aqui supõe que o
conteúdo faça sentido. É o que permite comparar a leitura num buffer só com a leitura por row group. -/

namespace Tabulean.Parquet
open Tabulean.IO Tabulean.Thrift
open IO.K IO.Snappy

/-- De `a` para `a'` e de `b` para `b'`, só mudaram `L` bytes, a partir de `o` e de `o'`; se esse trecho era igual em `a` e `b`,
continua igual em `a'` e `b'`. -/
structure Twin (o o' L : Nat) (a a' b b' : ByteArray) : Prop where
  za : a'.size = a.size
  zb : b'.size = b.size
  ka : ∀ j, j < o ∨ o + L ≤ j → gb a' j = gb a j
  kb : ∀ j, j < o' ∨ o' + L ≤ j → gb b' j = gb b j
  eq : (∀ j < L, gb a (o + j) = gb b (o' + j)) → ∀ j < L, gb a' (o + j) = gb b' (o' + j)

theorem Twin.refl (o o' L : Nat) (a b : ByteArray) : Twin o o' L a a b b := ⟨rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, id⟩

theorem Twin.trans {o o' L : Nat} {a a1 a2 b b1 b2 : ByteArray} (h : Twin o o' L a a1 b b1) (g : Twin o o' L a1 a2 b1 b2) :
    Twin o o' L a a2 b b2 :=
  ⟨g.za.trans h.za, g.zb.trans h.zb, fun j hj => (g.ka j hj).trans (h.ka j hj), fun j hj => (g.kb j hj).trans (h.kb j hj),
    fun e => g.eq (h.eq e)⟩

/-- Um trecho dentro de outro. -/
theorem Twin.within {o o' d l L : Nat} {a a1 b b1 : ByteArray} (h : Twin (o + d) (o' + d) l a a1 b b1) (hl : d + l ≤ L) :
    Twin o o' L a a1 b b1 := by
  refine ⟨h.za, h.zb, fun j hj => h.ka j (by omega), fun j hj => h.kb j (by omega), fun e j hj => ?_⟩
  by_cases c : d ≤ j ∧ j < d + l
  · have := h.eq (fun i hi => by have := e (d + i) (by omega); rwa [← Nat.add_assoc, ← Nat.add_assoc] at this) (j - d) (by omega)
    rwa [show o + d + (j - d) = o + j by omega, show o' + d + (j - d) = o' + j by omega] at this
  · rw [h.ka _ (by omega), h.kb _ (by omega)]; exact e j hj

/-- Escrever os mesmos itens nas duas posições. -/
theorem Twin.wrote {o o' w m : Nat} {a a1 b b1 : ByteArray} {V : Nat → Nat → UInt8} (hw : 0 < w) (h : Wrote a a1 o w m V)
    (g : Wrote b b1 o' w m V) : Twin o o' (m * w) a a1 b b1 := by
  refine ⟨h.size, g.size, h.old, g.old, fun _ j hj => ?_⟩
  have h1 : j / w < m := (Nat.div_lt_iff_lt_mul hw).2 hj
  have h2 := Nat.mod_lt j hw
  have h3 : j = j / w * w + j % w := (Nat.div_add_mod' j w).symm
  have e1 := h.new _ h1 _ h2
  have e2 := g.new _ h1 _ h2
  rw [Nat.add_assoc, ← h3] at e1 e2
  rw [e1, e2]

theorem Twin.put {w : Nat} (hw : w = 4 ∨ w = 8) {a b : ByteArray} {o o' : Nat} (v : UInt64) (ha : a.size < USize.size)
    (hb : b.size < USize.size) (h : o + w ≤ a.size) (h' : o' + w ≤ b.size) :
    Twin o o' w a (putVal a w.toUSize o.toUSize v) b (putVal b w.toUSize o'.toUSize v) := by
  have := Twin.wrote (by omega) (wrote_put (V := fun _ i => byt v i) hw a o v ha h fun _ _ => rfl)
    (wrote_put (V := fun _ i => byt v i) hw b o' v hb h' fun _ _ => rfl)
  rwa [Nat.one_mul] at this

theorem put16_spec (v1 v2 : UInt64) (x : ByteArray) (q : Nat) (hx : x.size < USize.size) (hq : q + 16 ≤ x.size) :
    (wru64 (wru64 x q.toUSize v1) (q.toUSize + 8) v2).size = x.size ∧ ∀ j, gb (wru64 (wru64 x q.toUSize v1) (q.toUSize + 8) v2) j =
      if q ≤ j ∧ j < q + 16 then (if j < q + 8 then (v1 >>> (8 * (j - q)).toUInt64).toUInt8 else (v2 >>> (8 * (j - (q + 8))).toUInt64).toUInt8)
      else gb x j := by
  have hU := usize_big
  have tq := toUSize_toNat (n := q) (by omega)
  have e8 : (8 : USize).toNat = 8 := lit_toNat 8 (by omega)
  have ho : (q.toUSize + 8).toNat = q + 8 := by rw [usize_toNat_add_lt _ _ (by rw [tq, e8]; omega), tq, e8]
  have hz : (wru64 x q.toUSize v1).size = x.size := size_wru64 ..
  rw [wru64_eq _ _ (by rw [hz]; exact hx) (by rw [hz, ho]; omega), ho, wru64_eq _ _ hx (by rw [tq]; omega), tq]
  have hz' : (wr64 x q v1).size = x.size := size_wr64 ..
  refine ⟨by rw [size_wr64, hz'], fun j => ?_⟩
  rw [gb_wr64 _ _ _ _ (by rw [hz']; omega) (by rw [hz']; exact hx), gb_wr64 _ _ _ _ (by omega) hx]
  by_cases c1 : q ≤ j ∧ j < q + 16
  · rw [ite_eq_left c1]
    by_cases c2 : q + 8 ≤ j ∧ j < q + 8 + 8
    · rw [ite_eq_left c2, ite_eq_right (by omega)]
    · rw [ite_eq_right c2, ite_eq_left (by omega), ite_eq_left (by omega)]
  · rw [ite_eq_right c1, ite_eq_right (by omega), ite_eq_right (by omega)]

theorem Twin.putW {w : Nat} (hw : w = 4 ∨ w = 8 ∨ w = 16) {a b : ByteArray} {o o' : Nat} (src : ByteArray) (p : USize)
    (ha : a.size < USize.size) (hb : b.size < USize.size) (h : o + w ≤ a.size) (h' : o' + w ≤ b.size) :
    Twin o o' w a (IO.K.putW a w.toUSize o.toUSize src p) b (IO.K.putW b w.toUSize o'.toUSize src p) := by
  unfold IO.K.putW
  rw [w16_beq hw]
  rcases hw with rfl | rfl | rfl
  · exact Twin.put (.inl rfl) _ ha hb h h'
  · exact Twin.put (.inr rfl) _ ha hb h h'
  · simp only [beq_self_eq_true, ↓reduceIte]
    obtain ⟨a1, a2⟩ := put16_spec (rdu64 src p) (rdu64 src (p + 8)) a o ha h
    obtain ⟨b1, b2⟩ := put16_spec (rdu64 src p) (rdu64 src (p + 8)) b o' hb h'
    refine ⟨a1, b1, fun j hj => ?_, fun j hj => ?_, fun _ j hj => ?_⟩
    · rw [a2, if_neg (show ¬(o ≤ j ∧ j < o + 16) by omega)]
    · rw [b2, if_neg (show ¬(o' ≤ j ∧ j < o' + 16) by omega)]
    · rw [a2, b2, if_pos (show o ≤ o + j ∧ o + j < o + 16 by omega), if_pos (show o' ≤ o' + j ∧ o' + j < o' + 16 by omega)]
      by_cases c : j < 8
      · rw [if_pos (show o + j < o + 8 by omega), if_pos (show o' + j < o' + 8 by omega)]; congr 3; omega
      · rw [if_neg (show ¬(o + j < o + 8) by omega), if_neg (show ¬(o' + j < o' + 8) by omega)]; congr 3; omega

/-! ## Trechos RLE -/

theorem wru64_out (a : ByteArray) (i : USize) (v : UInt64) (h : a.size < i.toNat + 8) : wru64 a i v = a := by
  unfold wru64
  split
  · rename_i c; have := fitsN a i 8 (by decide) c.1 c.2; omega
  · rfl

/-- `fill8` sem folga: o buffer pode ir até o fim do espaço de endereços. -/
theorem fill8' (v : UInt64) : ∀ (c o : Nat) (out : ByteArray), out.size + 8 ≤ USize.size → o + c * 8 ≤ out.size →
    Wrote out (fillU out v o.toUSize (o + c * 8).toUSize (c + 1)) o 8 c fun _ => byt v := by
  intro c
  induction c with
  | zero =>
    intro o out hs h
    have hU := usize_big
    rw [Nat.zero_mul, Nat.add_zero] at h ⊢
    have to := toUSize_toNat (n := o) (by omega)
    unfold fillU
    have e : (if o.toUSize < o.toUSize then wru32 out o.toUSize v.toUInt32 else out) = out :=
      ite_eq_right (by rw [USize.lt_iff_toNat_lt]; omega)
    rw [e]
    by_cases g : o + 8 < USize.size
    · rw [ite_eq_right (by
        rw [show (8 : USize) = (8 : Nat).toUSize from rfl, ofN_add (by omega), ofN_le (by omega) (by omega)]; omega)]
      exact Wrote.nil ..
    · have : wru64 out o.toUSize v = out := wru64_out _ _ _ (by omega)
      split
      · show Wrote out (wru64 out o.toUSize v) _ _ _ _
        rw [this]; exact Wrote.nil ..
      · exact Wrote.nil ..
  | succ c ih =>
    intro o out hs h
    have to := toUSize_toNat (n := o) (by omega)
    have e8 : o.toUSize + 8 = (o + 8).toUSize := by rw [show (8 : USize) = (8 : Nat).toUSize from rfl, ofN_add (by omega)]
    unfold fillU
    rw [e8, ite_eq_left ((ofN_le (by omega) (by omega)).2 (by omega))]
    have z := size_wr64' out o.toUSize v
    have g : ∀ x, gb (wru64 out o.toUSize v) x = if o ≤ x ∧ x < o + 8 then byt v (x - o) else gb out x := by
      intro x; rw [wru64_eq _ _ (by omega) (by omega), gb_wr64 _ _ _ _ (by omega) (by omega), to]; rfl
    have := ih (o + 8) (wru64 out o.toUSize v) (by omega) (by omega)
    rw [show o + 8 + c * 8 = o + (c + 1) * 8 by omega] at this
    have w1 : Wrote out (wru64 out o.toUSize v) o 8 1 fun _ => byt v :=
      ⟨z, fun j hj i hi => by rw [g, ite_eq_left (by omega)]; congr 1; omega, fun x hx => by rw [g, ite_eq_right (by omega)]⟩
    exact w1.append (by rwa [Nat.one_mul]) (by omega)

theorem twin_fill4 (v : UInt64) {o o' c : Nat} {a b : ByteArray} (ha : a.size + 8 < USize.size) (hb : b.size + 8 < USize.size)
    (h : o + c * 4 ≤ a.size) (h' : o' + c * 4 ≤ b.size) :
    Twin o o' (c * 4) a (fillU a v o.toUSize (o + c * 4).toUSize ((c + 1) / 2 + 1))
      b (fillU b v o'.toUSize (o' + c * 4).toUSize ((c + 1) / 2 + 1)) := by
  obtain ⟨h1, h2⟩ := fillU_spec v ((c + 1) / 2 + 1) o (c * 4) a (by omega) (by omega) ha h
  obtain ⟨g1, g2⟩ := fillU_spec v ((c + 1) / 2 + 1) o' (c * 4) b (by omega) (by omega) hb h'
  refine ⟨h1, g1, fun j hj => by rw [h2, ite_eq_right (by omega)], fun j hj => by rw [g2, ite_eq_right (by omega)], fun _ j hj => ?_⟩
  rw [h2, g2, ite_eq_left (by omega), ite_eq_left (by omega)]; congr 2; omega

/-! ## Trechos bit-packed -/

theorem twin_bpGather {w : Nat} (hw : w = 4 ∨ w = 8) (b : ByteArray) (bw mask : UInt64) (d : ByteArray) (dn : UInt64) :
    ∀ (f : Nat) (bit : UInt64) (o o' : Nat) (x y x1 : ByteArray), x.size < USize.size → y.size < USize.size →
      o + f * w ≤ x.size → o' + f * w ≤ y.size → bpGather b bw mask d dn w.toUSize x bit o.toUSize f = .ok x1 →
      ∃ y1, bpGather b bw mask d dn w.toUSize y bit o'.toUSize f = .ok y1 ∧ Twin o o' (f * w) x x1 y y1 := by
  intro f
  induction f with
  | zero =>
    intro bit o o' x y x1 _ _ _ _ h
    cases h; exact ⟨_, rfl, Twin.refl ..⟩
  | succ f ih =>
    intro bit o o' x y x1 hx hy h1 h2 h
    rw [Nat.succ_mul] at h1 h2
    unfold bpGather at h ⊢
    dsimp only at h ⊢
    split at h
    · rename_i c
      rw [ite_eq_left c]
      rw [ofN_add (by omega)] at h ⊢
      have T := Twin.put (o := o) (o' := o') hw (dictVal d w.toUSize
        ((rdu64 b (bit >>> 3).toUSize >>> (bit &&& 7)) &&& mask).toUSize) hx hy (by omega) (by omega)
      obtain ⟨y1, r1, r2⟩ := ih (bit + bw) (o + w) (o' + w) _ (putVal y w.toUSize o'.toUSize (dictVal d w.toUSize
        ((rdu64 b (bit >>> 3).toUSize >>> (bit &&& 7)) &&& mask).toUSize)) x1 (by rw [T.za]; exact hx) (by rw [T.zb]; exact hy)
        (by rw [T.za]; omega) (by rw [T.zb]; omega) h
      refine ⟨y1, r1, (Twin.within (d := 0) T ?_).trans (r2.within ?_)⟩ <;> rw [Nat.succ_mul] <;> omega
    · cases h

/-- Espaço para escrever palavras de 8 bytes sem o cursor dar a volta. -/
def Room (w : Nat) (x : ByteArray) : Prop := x.size + 8 ≤ USize.size ∧ (w = 4 → x.size + 8 < USize.size)

theorem Room.of_size {w : Nat} {x y : ByteArray} (h : Room w x) (e : y.size = x.size) : Room w y := by
  unfold Room at *; rw [e]; exact h

theorem twin_hybGather {w : Nat} (hw : w = 4 ∨ w = 8) (b : ByteArray) (stop bw : Nat) (mask : UInt64) (d : ByteArray) (dn : Nat) :
    ∀ (f p k k' n n' : Nat) (x y x1 : ByteArray), Room w x → Room w y → n * w ≤ x.size → n' * w ≤ y.size → n - k = n' - k' →
      hybGather b stop bw mask d dn w f p k n x = .ok x1 →
      ∃ y1, hybGather b stop bw mask d dn w f p k' n' y = .ok y1 ∧ Twin (k * w) (k' * w) ((n - k) * w) x x1 y y1 := by
  intro f
  induction f with
  | zero => intro p k k' n n' x y x1 _ _ _ _ _ h; cases h
  | succ f ih =>
    intro p k k' n n' x y x1 rx ry h1 h2 hk h
    unfold hybGather at h ⊢
    by_cases c0 : k ≥ n
    · rw [ite_eq_left c0] at h
      rw [ite_eq_left (show k' ≥ n' by omega)]
      cases h; exact ⟨_, rfl, Twin.refl ..⟩
    rw [ite_eq_right c0] at h
    rw [ite_eq_right (show ¬ k' ≥ n' by omega)]
    by_cases c1 : p ≥ stop
    · rw [ite_eq_left c1] at h; cases h
    rw [ite_eq_right c1] at h ⊢
    rw [← hk]
    -- um trecho de `c` linhas seguido do resto
    have join : ∀ (c q : Nat) (x2 y2 : ByteArray), c ≤ n - k → Twin (k * w) (k' * w) (c * w) x x2 y y2 →
        hybGather b stop bw mask d dn w f q (k + c) n x2 = .ok x1 →
        ∃ y1, hybGather b stop bw mask d dn w f q (k' + c) n' y2 = .ok y1 ∧ Twin (k * w) (k' * w) ((n - k) * w) x x1 y y1 := by
      intro c q x2 y2 hc T h
      obtain ⟨y1, r1, r2⟩ := ih q (k + c) (k' + c) n n' x2 y2 x1 (rx.of_size T.za) (ry.of_size T.zb) (by rw [T.za]; exact h1)
        (by rw [T.zb]; exact h2) (by omega) h
      have e : (n - k) * w = c * w + (n - (k + c)) * w := by rw [← Nat.add_mul]; congr 1; omega
      rw [Nat.add_mul, Nat.add_mul] at r2
      exact ⟨y1, r1, (Twin.within (d := 0) T (by omega)).trans (r2.within (by omega))⟩
    have fit : ∀ c ≤ n - k, k * w + c * w ≤ x.size ∧ k' * w + c * w ≤ y.size := by
      intro c hc
      have e1 := Nat.mul_le_mul_right w (show k + c ≤ n by omega)
      have e2 := Nat.mul_le_mul_right w (show k' + c ≤ n' by omega)
      rw [Nat.add_mul] at e1 e2; omega
    simp only [bpRun_eq, fillF_eq] at h ⊢
    generalize IO.K.ulebF b p = hq at h ⊢
    obtain ⟨hd, q⟩ := hq
    dsimp only at h ⊢
    split at h
    · rename_i c2
      rw [ite_eq_left c2]
      split at h
      · cases h
      rename_i c3; rw [ite_eq_right c3]
      split at h
      · cases h
      rename_i c4; rw [ite_eq_right c4]
      have hc : min (hd >>> 1) (n - k) ≤ n - k := by omega
      generalize min (hd >>> 1) (n - k) = c at h hc ⊢
      obtain ⟨f1, f2⟩ := fit c hc
      refine join c _ _ _ hc ?_ h
      rcases hw with rfl | rfl
      · simp only [beq_self_eq_true, ↓reduceIte]
        rw [show 4 * k = k * 4 by omega, show 4 * (k + c) = k * 4 + c * 4 by omega, show 4 * k' = k' * 4 by omega,
          show 4 * (k' + c) = k' * 4 + c * 4 by omega]
        exact twin_fill4 _ (rx.2 rfl) (ry.2 rfl) f1 f2
      · simp only [show ((8 : Nat) == 4) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        rw [show 8 * k = k * 8 by omega, show 8 * (k + c) = k * 8 + c * 8 by omega, show 8 * k' = k' * 8 by omega,
          show 8 * (k' + c) = k' * 8 + c * 8 by omega]
        exact Twin.wrote (by omega) (fill8' _ c _ x rx.1 f1) (fill8' _ c _ y ry.1 f2)
    · rename_i c2
      rw [ite_eq_right c2]
      split at h
      · cases h
      rename_i c3; rw [ite_eq_right c3]
      have hc : min (hd >>> 1 * 8) (n - k) ≤ n - k := by omega
      generalize min (hd >>> 1 * 8) (n - k) = c at h hc ⊢
      obtain ⟨f1, f2⟩ := fit c hc
      split at h
      · rename_i x2 hx2
        rw [Nat.mul_comm w k] at hx2
        have rx1 := rx.1; have ry1 := ry.1
        obtain ⟨y2, r1, r2⟩ := twin_bpGather hw b _ _ d _ c _ (k * w) (k' * w) x y x2 (by omega) (by omega) f1 f2 hx2
        rw [Nat.mul_comm w k', r1]
        exact join c _ _ _ hc r2 h
      · cases h

theorem twin_gatherDict {w : Nat} (hw : w = 4 ∨ w = 8) (b : ByteArray) (p stop bw : Nat) (d : ByteArray) (dn : Nat)
    {row row' nv : Nat} {x y x1 : ByteArray} (rx : Room w x) (ry : Room w y) (h1 : (row + nv) * w ≤ x.size) (h2 : (row' + nv) * w ≤ y.size)
    (h : gatherDict b p stop bw d dn w x row nv = .ok x1) :
    ∃ y1, gatherDict b p stop bw d dn w y row' nv = .ok y1 ∧ Twin (row * w) (row' * w) (nv * w) x x1 y y1 := by
  unfold gatherDict at h ⊢
  split at h
  · cases h
  · rename_i c; rw [ite_eq_right c]
    have := twin_hybGather hw b stop bw _ d dn _ p row row' (row + nv) (row' + nv) x y x1 rx ry h1 h2 (by omega) h
    rwa [Nat.add_sub_cancel_left] at this

/-! ## Com nulos -/

theorem cell {w n : Nat} (_ : w ≤ 16) {ob : Nat} {r : USize} {x : ByteArray} (hx : x.size < USize.size) (h : ob + n * w ≤ x.size)
    (hr : r.toNat < n) : ob.toUSize + r * w.toUSize = (ob + r.toNat * w).toUSize ∧ r.toNat * w + w ≤ n * w := by
  have hU := usize_big
  have e : r.toNat * w + w ≤ n * w := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr
  refine ⟨?_, e⟩
  have tw := toUSize_toNat (n := w) (by omega)
  rw [← ofN_add (by omega)]; congr 1
  apply USize.toNat_inj.1
  rw [usize_toNat_mul_lt _ _ (by rw [tw]; omega), tw, toUSize_toNat (by omega)]

theorem twin_gatherSparse {w : Nat} (hw : w = 4 ∨ w = 8) (d : ByteArray) (dn : UInt64) (idx pv : ByteArray) (n : USize) {ob ob' : Nat} :
    ∀ (f : Nat) (r k : USize) (x y x1 : ByteArray), x.size < USize.size → y.size < USize.size →
      ob + n.toNat * w ≤ x.size → ob' + n.toNat * w ≤ y.size → gatherSparse w.toUSize d dn idx pv x ob.toUSize r k n f = .ok x1 →
      ∃ y1, gatherSparse w.toUSize d dn idx pv y ob'.toUSize r k n f = .ok y1 ∧ Twin ob ob' (n.toNat * w) x x1 y y1 := by
  intro f
  induction f with
  | zero => intro r k x y x1 _ _ _ _ h; cases h; exact ⟨_, rfl, Twin.refl ..⟩
  | succ f ih =>
    intro r k x y x1 hx hy h1 h2 h
    unfold gatherSparse at h ⊢
    split at h
    · rename_i c; rw [ite_eq_left c]
      split at h
      · rename_i c2; rw [ite_eq_left c2]; exact ih _ _ _ _ _ hx hy h1 h2 h
      · rename_i c2; rw [ite_eq_right c2]
        split at h
        · rename_i c3; rw [ite_eq_left c3]
          dsimp only at h ⊢
          split at h
          · rename_i c4; rw [ite_eq_left c4]
            have hr := USize.lt_iff_toNat_lt.1 c
            obtain ⟨e1, e2⟩ := cell (by omega) hx h1 hr
            obtain ⟨e3, _⟩ := cell (by omega) hy h2 hr
            rw [e1] at h; rw [e3]
            have T := Twin.put (o := ob + r.toNat * w) (o' := ob' + r.toNat * w) hw
              (dictVal d w.toUSize (rdu32 idx (k <<< 2)).toUInt64.toUSize) hx hy (by omega) (by omega)
            obtain ⟨y1, r1, r2⟩ := ih _ _ _ _ _ (by rw [T.za]; exact hx) (by rw [T.zb]; exact hy) (by rw [T.za]; exact h1)
              (by rw [T.zb]; exact h2) h
            exact ⟨y1, r1, (T.within (by omega)).trans r2⟩
          · cases h
        · rename_i c3; rw [ite_eq_right c3]; exact ih _ _ _ _ _ hx hy h1 h2 h
    · rename_i c; rw [ite_eq_right c]; cases h; exact ⟨_, rfl, Twin.refl ..⟩

theorem twin_expand {w : Nat} (hw : w = 4 ∨ w = 8 ∨ w = 16) (src : ByteArray) (s : USize) (pv : ByteArray) (n : USize) {ob ob' : Nat} :
    ∀ (f : Nat) (r k : USize) (x y : ByteArray), x.size < USize.size → y.size < USize.size →
      ob + n.toNat * w ≤ x.size → ob' + n.toNat * w ≤ y.size →
      Twin ob ob' (n.toNat * w) x (IO.K.expand w.toUSize src s pv x ob.toUSize r k n f) y (IO.K.expand w.toUSize src s pv y ob'.toUSize r k n f) := by
  intro f
  induction f with
  | zero => intro r k x y _ _ _ _; exact Twin.refl ..
  | succ f ih =>
    intro r k x y hx hy h1 h2
    unfold IO.K.expand
    by_cases c : r < n
    · rw [ite_eq_left c, ite_eq_left c]
      by_cases c2 : (r &&& 7 == 0 && gbu pv (r >>> 3) == 0) = true
      · rw [ite_eq_left c2, ite_eq_left c2]; exact ih _ _ _ _ hx hy h1 h2
      · rw [ite_eq_right c2, ite_eq_right c2]
        by_cases c3 : bitAtU pv r = true
        · rw [ite_eq_left c3, ite_eq_left c3]
          have hr := USize.lt_iff_toNat_lt.1 c
          obtain ⟨e1, e2⟩ := cell (by omega) hx h1 hr
          obtain ⟨e3, _⟩ := cell (by omega) hy h2 hr
          rw [e1, e3]
          have T := Twin.putW (o := ob + r.toNat * w) (o' := ob' + r.toNat * w) hw src (s + k * w.toUSize) hx hy (by omega) (by omega)
          exact (T.within (by omega)).trans (ih _ _ _ _ (by rw [T.za]; exact hx) (by rw [T.zb]; exact hy) (by rw [T.za]; exact h1)
            (by rw [T.zb]; exact h2))
        · rw [ite_eq_right c3, ite_eq_right c3]; exact ih _ _ _ _ hx hy h1 h2
    · rw [ite_eq_right c, ite_eq_right c]; exact Twin.refl ..

/-! ## Cópia direta -/

theorem copySlice_any (src dst : ByteArray) (s d len : Nat) (ex : Bool) (h : d + len ≤ dst.size) :
    (src.copySlice s dst d len ex).size = dst.size ∧ ∀ j, gb (src.copySlice s dst d len ex) j =
      if d ≤ j ∧ j < d + min len (src.size - s) then gb src (s + (j - d)) else gb dst j := by
  rw [ByteArray.copySlice_eq_append]
  generalize hm : min len (src.size - s) = m
  have e : min len (src.data.size - s) = m := by rw [← hm]; simp only [ByteArray.size_data]
  have z1 : (dst.extract 0 d).size = d := by simp; omega
  have z2 : (src.extract s (s + len)).size = m := by simp; omega
  rw [e]
  refine ⟨by simp; omega, fun j => ?_⟩
  rw [ByteArray.append_assoc, gb_append, z1, gb_append, z2, gb_extract', gb_extract', gb_extract']
  by_cases c1 : j < d
  · simp [c1, show ¬ d ≤ j by omega]
  · by_cases c2 : j < d + m
    · simp [c1, c2, show d ≤ j by omega, show j - d < m by omega, show j - d < len by omega]
    · simp only [c1, c2, ↓reduceIte, show ¬ j - d < m by omega, and_false, ByteArray.size_data]
      rw [show d + m + (j - d - m) = j by omega]
      split
      · rfl
      · rw [gb_ge (by omega)]

theorem twin_copy (src : ByteArray) (s : Nat) {o o' len : Nat} {a b : ByteArray} (ex : Bool) (h : o + len ≤ a.size) (h' : o' + len ≤ b.size) :
    Twin o o' len a (src.copySlice s a o len ex) b (src.copySlice s b o' len ex) := by
  obtain ⟨h1, h2⟩ := copySlice_any src a s o len ex h
  obtain ⟨g1, g2⟩ := copySlice_any src b s o' len ex h'
  refine ⟨h1, g1, fun j hj => by rw [h2, ite_eq_right (by omega)], fun j hj => by rw [g2, ite_eq_right (by omega)], fun e j hj => ?_⟩
  rw [h2, g2]
  by_cases c : j < min len (src.size - s)
  · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; congr 1; omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact e j hj

end Tabulean.Parquet
