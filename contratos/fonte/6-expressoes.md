# Nível 6: expressões

@modulos Tabulean.Api.Expr Tabulean.Api.ExprNum Tabulean.Api.Horizontal Tabulean.Api.SmallInts Tabulean.Api.Str Tabulean.Api.StrCut Tabulean.Api.StrKern Tabulean.Api.StrReplace Tabulean.Api.StrDist Tabulean.Api.StrNormalize Tabulean.Api.Lower Tabulean.Api.Upper Tabulean.Api.Dt Tabulean.Api.DtParts Tabulean.Api.DtDate Tabulean.Api.DtDiff Tabulean.Api.DtTime Tabulean.Api.DtUnits Tabulean.Api.AggCore Tabulean.Api.Window Tabulean.Api.WindowScan Tabulean.Api.WindowRoll Tabulean.Api.Rank Tabulean.Text Tabulean.Compute Tabulean.Proof.CeilBits

Uma expressão (`col "a" + 1`) é uma árvore. `e.eval r` diz o valor dela na linha `r`, ou `none` se é nulo.

**Como ler um contrato**: há dois casos.

- Funções com teorema `eval_…`: o enunciado diz o resultado em termos do valor da entrada.
- Funções só com definição (`abs`, `+`, `<`…): a definição, mostrada aqui, é o contrato. Em `.mapK f k` e `.zipK f k`, o significado é `f`; `k` é a versão rápida, que carrega a prova de que dá o mesmo que `f`.

**O que promete**: calcular uma coluna inteira dá, em cada linha, o mesmo que `eval` naquela linha.

**Confiança em `Float`**: as contas de `Float` são as do processador. O Lean não tem axiomas sobre elas, então nenhum teorema diz que `0.1 + 0.2` dá um certo número.

## O que é

@def Expr NumT IntT OrdT AbsT SignT

## O que significa

@def Expr.eval Expr.holds
@def Expr.kand Expr.kor

## O que promete

@contrato Expr.evalCol := Expr.get_evalCol
@contrato Expr.evalFn := Expr.evalFn_eq
@contrato Expr.evalColT := Expr.get_evalColT
@contrato Expr.evalM := Expr.evalM_eq_eval

## Colunas, constantes e nulos

@def col lit Expr.null Expr.isNotNull Expr.cast

## Contas

@def Expr.abs Expr.truediv Expr.clip Expr.sqrt Expr.exp Expr.log Expr.floordiv
@contrato Expr.floorDiv := Expr.eval_floorDiv
@contrato Expr.floorMod := Expr.eval_floorMod
@contrato Expr.tdiv := Expr.eval_tdiv
@contrato Expr.instModOfIntT := Expr.eval_mod
@contrato Expr.round := Expr.eval_round
@contrato Expr.ceil := Expr.eval_ceil
@contrato Expr.floor := Expr.eval_floor
@contrato Expr.truncate := Expr.eval_truncate
@contrato Expr.sign := Expr.eval_sign
@contrato Expr.cbrt := Expr.eval_cbrt
@contrato Expr.isFinite := Expr.eval_isFinite
@contrato Expr.isInfinite := Expr.eval_isInfinite
@contrato Expr.isNotNan := Expr.eval_isNotNan
@contrato Expr.fillNan := Expr.eval_fillNan

O que `ceil`, `floor` e `truncate` dão, no número exato que o `Float` representa (`CeilBits.value`). Infinitos e `NaN` ficam como estão, e o bit de sinal é o da entrada: `ceil` de `-0.5` dá `-0.0`.

@teorema CeilBits.ceilF_spec CeilBits.floorF_spec CeilBits.truncF_spec
@teorema CeilBits.ceilF_nonfinite CeilBits.floorF_nonfinite CeilBits.truncF_nonfinite
@teorema CeilBits.ceilF_sign CeilBits.floorF_sign CeilBits.truncF_sign

Nos inteiros de 8 e 16 bits e nos sem sinal, a conta que não cabe dá a volta:

@teorema Expr.add_int8 Expr.sub_int8 Expr.mul_int8 Expr.add_uint32 Expr.mul_uint64

## Comparações

@def Expr.eq Expr.ne Expr.lt Expr.le Expr.gt Expr.ge Expr.isIn Expr.isNan Expr.not
@contrato Expr.isBetween := Expr.eval_isBetween

## Várias colunas

@contrato DataFrame.minHorizontal := DataFrame.eval_minHorizontal DataFrame.eval_minHorizontal_eq_none
@contrato DataFrame.maxHorizontal := DataFrame.eval_maxHorizontal DataFrame.eval_maxHorizontal_eq_none

## Texto

@def StrExpr Expr.str
@contrato StrExpr.lenChars := StrExpr.eval_lenChars
@contrato StrExpr.contains := StrExpr.eval_contains
@contrato StrExpr.endsWith := StrExpr.eval_endsWith
@contrato StrExpr.startsWith := StrExpr.eval_startsWith
@contrato StrExpr.slice := StrExpr.eval_slice
@contrato StrExpr.toLowercase := StrExpr.eval_toLowercase
@contrato StrExpr.toUppercase := StrExpr.eval_toUppercase
@contrato StrExpr.lenBytes := StrExpr.eval_lenBytes
@contrato StrExpr.replace := StrExpr.eval_replace
@contrato StrExpr.replaceAll := StrExpr.eval_replaceAll
@contrato StrExpr.commonPrefixLen := StrExpr.eval_commonPrefixLen
@contrato StrExpr.cosineAtLeast := StrExpr.eval_cosineAtLeast
@contrato StrExpr.lcsLen := StrExpr.eval_lcsLen
@contrato StrExpr.jaccard := StrExpr.eval_jaccard
@contrato StrExpr.cosine := StrExpr.eval_cosine
@contrato StrExpr.levenshtein := StrExpr.eval_levenshtein
@contrato StrExpr.jaccardAtLeast := StrExpr.eval_jaccardAtLeast
@contrato StrExpr.jaroWinkler := StrExpr.eval_jaroWinkler
@contrato StrExpr.hamming := StrExpr.eval_hamming
@contrato StrExpr.levenshteinAtMost := StrExpr.eval_levenshteinAtMost
@contrato StrExpr.stripCharsStart := StrExpr.eval_stripCharsStart
@contrato StrExpr.stripPrefix := StrExpr.eval_stripPrefix
@contrato StrExpr.stripSuffix := StrExpr.eval_stripSuffix
@contrato StrExpr.stripCharsEnd := StrExpr.eval_stripCharsEnd
@contrato StrExpr.stripChars := StrExpr.eval_stripChars
@contrato StrExpr.cut := StrExpr.eval_cut
@contrato StrExpr.head := StrExpr.eval_head
@contrato StrExpr.tail := StrExpr.eval_tail
@contrato StrExpr.stripAccents := StrExpr.eval_stripAccents
@contrato StrExpr.normalize := StrExpr.eval_normalize
@contrato StrExpr.collapseSpaces := StrExpr.eval_collapseSpaces

O que sai e o que fica ao tirar caracteres das pontas:

@teorema StrExpr.stripList_spec

## Data e hora: `timestamp`

@def DtExpr Expr.dt
@contrato DtExpr.hour := DtExpr.eval_hour
@contrato DtExpr.truncate := DtExpr.eval_truncate
@contrato DtExpr.year := DtExpr.eval_year
@contrato DtExpr.day := DtExpr.eval_day
@contrato DtExpr.month := DtExpr.eval_month
@contrato DtExpr.weekday := DtExpr.eval_weekday
@contrato DtExpr.ordinalDay := DtExpr.eval_ordinalDay
@contrato DtExpr.minute := DtExpr.eval_minute
@contrato DtExpr.millisecond := DtExpr.eval_millisecond
@contrato DtExpr.nanosecond := DtExpr.eval_nanosecond
@contrato DtExpr.second := DtExpr.eval_second
@contrato DtExpr.microsecond := DtExpr.eval_microsecond
@contrato DtExpr.quarter := DtExpr.eval_quarter
@contrato DtExpr.date := DtExpr.eval_date
@contrato DtExpr.time := DtExpr.eval_time

O que o calendário promete:

@teorema Timestamp.toInt_datetime Timestamp.hour_spec Timestamp.weekday_spec Timestamp.month_day_spec Timestamp.truncate_fixed Timestamp.toInt_of_ofInt?

`truncate` por mês, trimestre e ano só tem a definição e testes: não há teorema que diga que o resultado é o começo do mês.

## Data: `date`

@def DateExpr
@contrato DateExpr.weekday := DateExpr.eval_weekday
@contrato DateExpr.quarter := DateExpr.eval_quarter
@contrato DateExpr.year := DateExpr.eval_year
@contrato DateExpr.day := DateExpr.eval_day
@contrato DateExpr.ordinalDay := DateExpr.eval_ordinalDay
@contrato DateExpr.month := DateExpr.eval_month
@contrato DateExpr.truncate := DateExpr.eval_truncate
@contrato DateExpr.combine := DateExpr.eval_combine
@teorema Date.toInt_ymd Date.date_toTimestamp Timestamp.date_parts Date.toInt_of_ofInt?

## Instantes em milissegundos e nanossegundos

@def InstantExpr
@contrato InstantExpr.month := InstantExpr.eval_month
@contrato InstantExpr.part := InstantExpr.eval_part
@contrato InstantExpr.second := InstantExpr.eval_second
@contrato InstantExpr.microsecond := InstantExpr.eval_microsecond
@contrato InstantExpr.weekday := InstantExpr.eval_weekday
@contrato InstantExpr.quarter := InstantExpr.eval_quarter
@contrato InstantExpr.date := InstantExpr.eval_date
@contrato InstantExpr.truncate := InstantExpr.eval_truncate
@contrato InstantExpr.hour := InstantExpr.eval_hour
@contrato InstantExpr.year := InstantExpr.eval_year
@contrato InstantExpr.day := InstantExpr.eval_day
@contrato InstantExpr.ordinalDay := InstantExpr.eval_ordinalDay
@contrato InstantExpr.minute := InstantExpr.eval_minute
@contrato InstantExpr.millisecond := InstantExpr.eval_millisecond
@contrato InstantExpr.nanosecond := InstantExpr.eval_nanosecond
@contrato InstantExpr.time := InstantExpr.eval_time
@teorema TimestampMs.toInt_datetime TimestampNs.toInt_datetime

## Hora do dia: `time`

@def TimeExpr
@contrato TimeExpr.minute := TimeExpr.eval_minute
@contrato TimeExpr.microsecond := TimeExpr.eval_microsecond
@contrato TimeExpr.part := TimeExpr.eval_part
@contrato TimeExpr.hour := TimeExpr.eval_hour
@contrato TimeExpr.second := TimeExpr.eval_second
@contrato TimeExpr.millisecond := TimeExpr.eval_millisecond
@contrato TimeExpr.nanosecond := TimeExpr.eval_nanosecond
@teorema Time.toInt_hms Time.parts_hms Time.ofInt?_eq_some

## Diferença entre instantes

@def DurationExpr DurationDtExpr InstantDuration InstantDurationDt
@contrato DurationDtExpr.totalDays := DurationDtExpr.eval_totalDays
@contrato InstantDurationDt.totalDays := InstantDurationDt.eval_totalDays
@def DurationExpr.dt InstantDuration.dt
@teorema Timestamp.toInt_totalDays

## Agregações

`f` recebe os valores do grupo, com a posição de cada um, e dá o resultado. Cada agregação é definida por um `f`, que é o contrato dela.

@def AggExpr AggExpr.eval
@def Expr.sum Expr.mean Expr.std Expr.quantile Expr.median Expr.min Expr.max Expr.count Expr.nullCount Expr.nUnique Expr.first Expr.last len

Somas de inteiros pequenos, em `int64`, são exatas; as de `uint32` e `uint64` dão a volta:

@teorema sum_int8 sum_int16 sum_uint8 sum_uint16 Expr.sum_uint32 Expr.sum_uint64

A soma de `float64` segue a ordem fixa de `blockSumF`, para dar sempre o mesmo resultado, seja qual for o número de threads.

## Janelas

@def WinExpr WinExpr.partOf WinExpr.evalAt WinExpr.over
@contrato AggExpr.over := AggExpr.evalAt_over
@contrato WinExpr.evalColT := WinExpr.get_evalColT
@def Expr.shift Expr.diff Expr.pctChange Expr.cumSum Expr.cumMin Expr.cumMax Expr.cumCount Expr.forwardFill Expr.backwardFill Expr.rollingSum Expr.rollingMean Expr.rollingMin Expr.rollingMax
@contrato Expr.rank := Expr.rank_f
@contrato Expr.rankAverage := Expr.rankAverage_f

## Operadores escritos

`a + b`, `a < 1`, `a &&& b`… chamam as funções de cima.

@def Expr.instHAddOfNumTOfLitT_1 Expr.instOfScientificFloat64 Expr.instDivFloat64 Expr.instAndOpBool Expr.instOrOpBool Expr.instHAddNatOfNumT_1 Expr.instSubOfNumT Expr.instHMulNatOfNumT_1 Expr.instHDivFloatFloat64 Expr.instHDivFloat64Float Expr.instHAddOfNumTOfLitT Expr.instAddOfNumT Expr.instHMulOfNumTOfLitT Expr.instMulOfNumT Expr.instNegOfNumT Expr.instHMulNatOfNumT Expr.instHSubOfNumTOfLitT_1 Expr.instHSubOfNumTOfLitT Expr.instComplementBool Expr.instOfNatOfNumT Expr.instHSubNatOfNumT_1 Expr.instHMulOfNumTOfLitT_1 Expr.instHAddNatOfNumT Expr.instHSubNatOfNumT instDtTTimestampDtExpr instHSubExprTimestampDurationExpr instDtTDateDateExpr instHSubExprTimestampNsInstantDuration instHSubExprTimestampMsInstantDuration instDtTTimestampNsInstantExpr instDtTTimestampMsInstantExpr instDtTTimeTimeExpr

## Definições de apoio

@apoio
