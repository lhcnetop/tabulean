import Tabulean.Api.ScanCols
import Tabulean.Proof.ParquetConcat

/-! # Que row groups um filtro descarta

O rodapé do Parquet guarda, por row group, o mínimo, o máximo e o número de nulos de cada coluna.
`Expr.mayPass e` lê o filtro e responde, por row group, se alguma linha pode passar. O que ela não entende vira
"talvez", e por isso a decisão é segura para qualquer filtro (`Expr.safe_mayPass`). `StatsCorrect` é a hipótese sobre o
arquivo. Quem usa é `Api/ScanSkip.lean` e `Api/ScanStream.lean`. -/

namespace Tabulean
open Parquet

/-! ## Do filtro à decisão -/

namespace CmpOp

/-- A mesma comparação com os lados trocados. -/
def flip : CmpOp → CmpOp
  | eq => eq | ne => ne | lt => gt | le => ge | gt => lt | ge => le

/-- Algum valor do bloco pode cumprir `valor op x`? `!=` nunca descarta: só o faria um bloco em que todo valor é `x`. -/
def may (op : CmpOp) {t : DType} (s : Parquet.ColStats t) (x : t.Val) : Bool :=
  match op with
  | eq => s.mayEq x | ne => true | lt => s.mayLt x | le => s.mayLe x | gt => s.mayGt x | ge => s.mayGe x

theorem run_flip (op : CmpOp) (t : DType) (a b : t.Val) : op.flip.run t a b = op.run t b a := by
  cases op with
  | eq => simp only [flip, run, t.beq_eq_ordLt]; exact Bool.and_comm _ _
  | ne => simp only [flip, run, t.beq_eq_ordLt]; exact congrArg _ (Bool.and_comm _ _)
  | _ => rfl

theorem safe_may {σ : Schema} {t : DType} (op : CmpOp) (ix : Idx σ t) (x : t.Val) :
    Safe (fun g => op.may (g.cols.getIdx ix) x) (fun r => (r.getIdx ix).any fun v => op.run t v x) := by
  cases op
  · exact safe_eq ix x
  · exact Safe.all _
  · exact safe_lt ix x
  · exact safe_le ix x
  · exact safe_gt ix x
  · exact safe_ge ix x

end CmpOp

namespace Expr
variable {σ : Schema}

/-- Alguma linha do row group pode passar no filtro? `false` é certeza de que não. -/
def mayPass : {t : DType} → Expr σ t → GroupStats σ → Bool
  | _, .and a b, g => a.mayPass g && b.mayPass g
  | _, .or a b, g => a.mayPass g || b.mayPass g
  | _, .isNull (.col ix), g => (g.cols.getIdx ix).mayNull
  | _, .cmp _ op _ _ (.col ix) (.lit (some x)), g => op.may (g.cols.getIdx ix) x
  | _, .cmp _ op _ _ (.lit (some x)) (.col ix), g => op.flip.may (g.cols.getIdx ix) x
  | _, _, _ => true

/-- O valor é `true`? (só faz sentido em `bool`) -/
def isTrue : {t : DType} → Option t.Val → Bool
  | .bool, v => v == some true
  | _, _ => false

theorem isTrue_cmp {t : DType} (f : t.Val → t.Val → Bool) (a b : Option t.Val) :
    isTrue (t := .bool) (lift2 (fun x y => some (f x y)) a b) = a.any fun x => b.any fun y => f x y := by
  cases a <;> cases b <;> try rfl

theorem safe_isTrue {t : DType} (e : Expr σ t) : Safe e.mayPass fun r => isTrue (e.eval r) := by
  induction e with
  | and a b iha ihb =>
    refine (iha.and ihb).mono (fun _ h => h) fun r h => ?_
    revert h
    show (kand (a.eval r) (b.eval r) == some true) = true → ((a.eval r == some true) && (b.eval r == some true)) = true
    generalize a.eval r = x; generalize b.eval r = y
    rcases x with _ | _ | _ <;> rcases y with _ | _ | _ <;> decide
  | or a b iha ihb =>
    refine (iha.or ihb).mono (fun _ h => h) fun r h => ?_
    revert h
    show (kor (a.eval r) (b.eval r) == some true) = true → ((a.eval r == some true) || (b.eval r == some true)) = true
    generalize a.eval r = x; generalize b.eval r = y
    rcases x with _ | _ | _ <;> rcases y with _ | _ | _ <;> decide
  | isNull a _ =>
    cases a with
    | col ix =>
      refine (safe_isNull ix).mono (fun _ h => h) fun r h => ?_
      revert h
      show (some (r.getIdx ix).isNone == some true) = true → _
      cases (r.getIdx ix).isNone <;> simp
    | _ => exact Safe.all _
  | cmp nm op f hf a b _ _ =>
    cases a with
    | col ix =>
      cases b with
      | lit v =>
        cases v with
        | none => exact Safe.all _
        | some x =>
          refine (op.safe_may ix x).mono (fun _ h => h) fun r h => ?_
          rw [show ((Expr.cmp nm op f hf (.col ix) (.lit (some x))).eval r) =
            lift2 f (r.getIdx ix) (some x) from rfl, show f = fun x y => some (op.run _ x y) from
            funext fun x => funext (hf x), isTrue_cmp] at h
          simpa using h
      | _ => exact Safe.all _
    | lit v =>
      cases v with
      | none => cases b <;> exact Safe.all _
      | some x =>
        cases b with
        | col ix =>
          refine (op.flip.safe_may ix x).mono (fun _ h => h) fun r h => ?_
          rw [show ((Expr.cmp nm op f hf (.lit (some x)) (.col ix)).eval r) =
            lift2 f (some x) (r.getIdx ix) from rfl, show f = fun x y => some (op.run _ x y) from
            funext fun x => funext (hf x), isTrue_cmp] at h
          simpa [op.run_flip] using h
        | _ => exact Safe.all _
    | _ => exact Safe.all _
  | _ => exact Safe.all _

/-- **A decisão é segura**: um row group pulado não tem linha que passe no filtro, se as estatísticas dele
estão corretas. Vale para qualquer expressão. -/
theorem safe_mayPass (e : Expr σ .bool) : Safe e.mayPass e.holds := e.safe_isTrue

end Expr

/-! ## A leitura -/

namespace Parquet

/-- **Hipótese sobre o arquivo**: para qualquer escolha de colunas que o leitor aceite, as estatísticas do
rodapé descrevem as linhas de cada row group. Verdadeira se quem gravou o arquivo as calculou direito. -/
def StatsCorrect (bs : ByteArray) : Prop :=
  ∀ (σ : Schema) (dfs : Array (DataFrame σ)), readChunksBytes σ bs = .ok dfs → StatsSound σ bs dfs

/-- Ler só os blocos que `keep` aceita e filtrar é ler tudo e filtrar. -/
theorem readWhereBytes_filter {σ : Schema} {bs : ByteArray} (hs : StatsCorrect bs) {keep : GroupStats σ → Bool}
    {p : Row σ → Bool} (hk : Safe keep p) {df : DataFrame σ} (h : readBytes σ bs = .ok df) :
    ∃ df', readWhereBytes σ bs keep = .ok df' ∧ df'.toRows.filter p = df.toRows.filter p := by
  obtain ⟨dfs, h1, h2⟩ := readBytes_chunks σ bs true true df h
  obtain ⟨df', dfs', e1, e2, e3⟩ := readWhereBytes_chunks σ bs keep true true true df h
  obtain ⟨dfs'', g1, g2⟩ := readChunksWhere_filter σ bs true keep p dfs h1 hk (hs σ dfs h1)
  rw [e2] at g1; cases g1
  exact ⟨df', e1, by rw [← e3, ← h2]; exact g2⟩

end Parquet

end Tabulean
