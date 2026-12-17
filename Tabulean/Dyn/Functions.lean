import Tabulean.Api.ExprNum
import Tabulean.Api.Str
import Tabulean.Api.StrCut
import Tabulean.Api.StrReplace
import Tabulean.Api.DtDate
import Tabulean.Api.DtTime

/-! # A tabela de funções do motor

**Para acrescentar uma função, acrescente uma linha a `functions`:** o nome, os tipos dos argumentos, o tipo do resultado e a
expressão da API. O número e os tipos dos argumentos, as conversões sem perda e as mensagens de erro saem da linha. No Python falta
uma linha, o método em `python/tabulean/expr.py`; um teste acusa a função que só existe de um lado.

Uma função de duas colunas é igual: `⟨"str.f", [.expr .utf8, .expr .utf8], .int64, fun (s, o, _) => s.str.f o⟩`.

O mesmo nome pode ter várias linhas, uma para cada tipo do primeiro argumento. Vale a do tipo exato; se não houver, a primeira
a que o argumento se converte sem perda. -/

set_option linter.unusedVariables false

namespace Tabulean.Dyn

/-- O que uma função recebe: uma expressão (coluna inteira) ou um valor fixo do plano. -/
inductive Arg where
  | expr (t : DType)
  | str | int | nat
  /-- Um intervalo, como `"15m"`. -/
  | every
  /-- Pode faltar ou ser `null`. Só no fim da lista. -/
  | opt (a : Arg)

abbrev Arg.Val (σ : Schema) : Arg → Type
  | .expr t => Expr σ t
  | .str => String
  | .int => Int
  | .nat => Nat
  | .every => Timestamp.Every
  | .opt a => Option (a.Val σ)

abbrev Args (σ : Schema) : List Arg → Type
  | [] => Unit
  | a :: as => a.Val σ × Args σ as

structure Fn where
  name : String
  args : List Arg
  out : DType
  run : {σ : Schema} → Args σ args → Expr σ out

def functions : List Fn := [
  -- números
  ⟨"is_nan", [.expr .float64], .bool, fun (e, _) => e.isNan⟩,
  ⟨"is_not_nan", [.expr .float64], .bool, fun (e, _) => e.isNotNan⟩,
  ⟨"is_finite", [.expr .float64], .bool, fun (e, _) => e.isFinite⟩,
  ⟨"is_infinite", [.expr .float64], .bool, fun (e, _) => e.isInfinite⟩,
  ⟨"sqrt", [.expr .float64], .float64, fun (e, _) => e.sqrt⟩,
  ⟨"cbrt", [.expr .float64], .float64, fun (e, _) => e.cbrt⟩,
  ⟨"exp", [.expr .float64], .float64, fun (e, _) => e.exp⟩,
  ⟨"log", [.expr .float64], .float64, fun (e, _) => e.log⟩,
  -- nos inteiros, arredondar não muda nada
  ⟨"floor", [.expr .float64], .float64, fun (e, _) => e.floor⟩,
  ⟨"floor", [.expr .int64], .int64, fun (e, _) => e⟩,
  ⟨"floor", [.expr .int32], .int32, fun (e, _) => e⟩,
  ⟨"floor", [.expr .int8], .int8, fun (e, _) => e⟩,
  ⟨"floor", [.expr .int16], .int16, fun (e, _) => e⟩,
  ⟨"floor", [.expr .uint8], .uint8, fun (e, _) => e⟩,
  ⟨"floor", [.expr .uint16], .uint16, fun (e, _) => e⟩,
  ⟨"floor", [.expr .uint32], .uint32, fun (e, _) => e⟩,
  ⟨"floor", [.expr .uint64], .uint64, fun (e, _) => e⟩,
  ⟨"ceil", [.expr .float64], .float64, fun (e, _) => e.ceil⟩,
  ⟨"ceil", [.expr .int64], .int64, fun (e, _) => e⟩,
  ⟨"ceil", [.expr .int32], .int32, fun (e, _) => e⟩,
  ⟨"ceil", [.expr .int8], .int8, fun (e, _) => e⟩,
  ⟨"ceil", [.expr .int16], .int16, fun (e, _) => e⟩,
  ⟨"ceil", [.expr .uint8], .uint8, fun (e, _) => e⟩,
  ⟨"ceil", [.expr .uint16], .uint16, fun (e, _) => e⟩,
  ⟨"ceil", [.expr .uint32], .uint32, fun (e, _) => e⟩,
  ⟨"ceil", [.expr .uint64], .uint64, fun (e, _) => e⟩,
  ⟨"truncate", [.expr .float64], .float64, fun (e, _) => e.truncate⟩,
  ⟨"truncate", [.expr .int64], .int64, fun (e, _) => e⟩,
  ⟨"truncate", [.expr .int32], .int32, fun (e, _) => e⟩,
  ⟨"truncate", [.expr .int8], .int8, fun (e, _) => e⟩,
  ⟨"truncate", [.expr .int16], .int16, fun (e, _) => e⟩,
  ⟨"truncate", [.expr .uint8], .uint8, fun (e, _) => e⟩,
  ⟨"truncate", [.expr .uint16], .uint16, fun (e, _) => e⟩,
  ⟨"truncate", [.expr .uint32], .uint32, fun (e, _) => e⟩,
  ⟨"truncate", [.expr .uint64], .uint64, fun (e, _) => e⟩,
  -- texto
  ⟨"str.len_chars", [.expr .utf8], .int64, fun (s, _) => s.str.lenChars⟩,
  ⟨"str.len_bytes", [.expr .utf8], .int64, fun (s, _) => s.str.lenBytes⟩,
  ⟨"str.to_lowercase", [.expr .utf8], .utf8, fun (s, _) => s.str.toLowercase⟩,
  ⟨"str.to_uppercase", [.expr .utf8], .utf8, fun (s, _) => s.str.toUppercase⟩,
  ⟨"str.contains", [.expr .utf8, .str], .bool, fun (s, x, _) => s.str.contains x⟩,
  ⟨"str.starts_with", [.expr .utf8, .str], .bool, fun (s, x, _) => s.str.startsWith x⟩,
  ⟨"str.ends_with", [.expr .utf8, .str], .bool, fun (s, x, _) => s.str.endsWith x⟩,
  ⟨"str.slice", [.expr .utf8, .int, .opt .nat], .utf8, fun (s, i, n, _) => s.str.slice i n⟩,
  ⟨"str.head", [.expr .utf8, .int], .utf8, fun (s, n, _) => s.str.head n⟩,
  ⟨"str.tail", [.expr .utf8, .int], .utf8, fun (s, n, _) => s.str.tail n⟩,
  ⟨"str.replace", [.expr .utf8, .str, .str, .int], .utf8, fun (s, x, y, n, _) => s.str.replace x y n⟩,
  ⟨"str.replace_all", [.expr .utf8, .str, .str], .utf8, fun (s, x, y, _) => s.str.replaceAll x y⟩,
  ⟨"str.strip_chars", [.expr .utf8, .opt .str], .utf8, fun (s, x, _) => s.str.stripChars x⟩,
  ⟨"str.strip_chars_start", [.expr .utf8, .opt .str], .utf8, fun (s, x, _) => s.str.stripCharsStart x⟩,
  ⟨"str.strip_chars_end", [.expr .utf8, .opt .str], .utf8, fun (s, x, _) => s.str.stripCharsEnd x⟩,
  ⟨"str.strip_prefix", [.expr .utf8, .str], .utf8, fun (s, x, _) => s.str.stripPrefix x⟩,
  ⟨"str.strip_suffix", [.expr .utf8, .str], .utf8, fun (s, x, _) => s.str.stripSuffix x⟩,
  -- data e hora
  ⟨"dt.year", [.expr .timestamp], .int32, fun (e, _) => e.dt.year⟩,
  ⟨"dt.quarter", [.expr .timestamp], .int32, fun (e, _) => e.dt.quarter⟩,
  ⟨"dt.month", [.expr .timestamp], .int32, fun (e, _) => e.dt.month⟩,
  ⟨"dt.day", [.expr .timestamp], .int32, fun (e, _) => e.dt.day⟩,
  ⟨"dt.ordinal_day", [.expr .timestamp], .int32, fun (e, _) => e.dt.ordinalDay⟩,
  ⟨"dt.weekday", [.expr .timestamp], .int32, fun (e, _) => e.dt.weekday⟩,
  ⟨"dt.hour", [.expr .timestamp], .int32, fun (e, _) => e.dt.hour⟩,
  ⟨"dt.minute", [.expr .timestamp], .int32, fun (e, _) => e.dt.minute⟩,
  ⟨"dt.second", [.expr .timestamp], .int32, fun (e, _) => e.dt.second⟩,
  ⟨"dt.millisecond", [.expr .timestamp], .int32, fun (e, _) => e.dt.millisecond⟩,
  ⟨"dt.microsecond", [.expr .timestamp], .int32, fun (e, _) => e.dt.microsecond⟩,
  ⟨"dt.nanosecond", [.expr .timestamp], .int32, fun (e, _) => e.dt.nanosecond⟩,
  ⟨"dt.date", [.expr .timestamp], .date, fun (e, _) => e.dt.date⟩,
  ⟨"dt.truncate", [.expr .timestamp, .every], .timestamp, fun (e, x, _) => e.dt.truncate x⟩,
  ⟨"dt.year", [.expr .timestampMs], .int32, fun (e, _) => e.dt.year⟩,
  ⟨"dt.quarter", [.expr .timestampMs], .int32, fun (e, _) => e.dt.quarter⟩,
  ⟨"dt.month", [.expr .timestampMs], .int32, fun (e, _) => e.dt.month⟩,
  ⟨"dt.day", [.expr .timestampMs], .int32, fun (e, _) => e.dt.day⟩,
  ⟨"dt.ordinal_day", [.expr .timestampMs], .int32, fun (e, _) => e.dt.ordinalDay⟩,
  ⟨"dt.weekday", [.expr .timestampMs], .int32, fun (e, _) => e.dt.weekday⟩,
  ⟨"dt.hour", [.expr .timestampMs], .int32, fun (e, _) => e.dt.hour⟩,
  ⟨"dt.minute", [.expr .timestampMs], .int32, fun (e, _) => e.dt.minute⟩,
  ⟨"dt.second", [.expr .timestampMs], .int32, fun (e, _) => e.dt.second⟩,
  ⟨"dt.millisecond", [.expr .timestampMs], .int32, fun (e, _) => e.dt.millisecond⟩,
  ⟨"dt.microsecond", [.expr .timestampMs], .int32, fun (e, _) => e.dt.microsecond⟩,
  ⟨"dt.nanosecond", [.expr .timestampMs], .int32, fun (e, _) => e.dt.nanosecond⟩,
  ⟨"dt.date", [.expr .timestampMs], .date, fun (e, _) => e.dt.date⟩,
  ⟨"dt.truncate", [.expr .timestampMs, .every], .timestampMs, fun (e, x, _) => e.dt.truncate x⟩,
  ⟨"dt.year", [.expr .timestampNs], .int32, fun (e, _) => e.dt.year⟩,
  ⟨"dt.quarter", [.expr .timestampNs], .int32, fun (e, _) => e.dt.quarter⟩,
  ⟨"dt.month", [.expr .timestampNs], .int32, fun (e, _) => e.dt.month⟩,
  ⟨"dt.day", [.expr .timestampNs], .int32, fun (e, _) => e.dt.day⟩,
  ⟨"dt.ordinal_day", [.expr .timestampNs], .int32, fun (e, _) => e.dt.ordinalDay⟩,
  ⟨"dt.weekday", [.expr .timestampNs], .int32, fun (e, _) => e.dt.weekday⟩,
  ⟨"dt.hour", [.expr .timestampNs], .int32, fun (e, _) => e.dt.hour⟩,
  ⟨"dt.minute", [.expr .timestampNs], .int32, fun (e, _) => e.dt.minute⟩,
  ⟨"dt.second", [.expr .timestampNs], .int32, fun (e, _) => e.dt.second⟩,
  ⟨"dt.millisecond", [.expr .timestampNs], .int32, fun (e, _) => e.dt.millisecond⟩,
  ⟨"dt.microsecond", [.expr .timestampNs], .int32, fun (e, _) => e.dt.microsecond⟩,
  ⟨"dt.nanosecond", [.expr .timestampNs], .int32, fun (e, _) => e.dt.nanosecond⟩,
  ⟨"dt.date", [.expr .timestampNs], .date, fun (e, _) => e.dt.date⟩,
  ⟨"dt.truncate", [.expr .timestampNs, .every], .timestampNs, fun (e, x, _) => e.dt.truncate x⟩,
  ⟨"dt.year", [.expr .date], .int32, fun (e, _) => e.dt.year⟩,
  ⟨"dt.quarter", [.expr .date], .int32, fun (e, _) => e.dt.quarter⟩,
  ⟨"dt.month", [.expr .date], .int32, fun (e, _) => e.dt.month⟩,
  ⟨"dt.day", [.expr .date], .int32, fun (e, _) => e.dt.day⟩,
  ⟨"dt.ordinal_day", [.expr .date], .int32, fun (e, _) => e.dt.ordinalDay⟩,
  ⟨"dt.weekday", [.expr .date], .int32, fun (e, _) => e.dt.weekday⟩,
  ⟨"dt.date", [.expr .date], .date, fun (e, _) => e⟩,
  ⟨"dt.truncate", [.expr .date, .every], .date, fun (e, x, _) => e.dt.truncate x⟩,
  ⟨"dt.hour", [.expr .time], .int32, fun (e, _) => e.dt.hour⟩,
  ⟨"dt.minute", [.expr .time], .int32, fun (e, _) => e.dt.minute⟩,
  ⟨"dt.second", [.expr .time], .int32, fun (e, _) => e.dt.second⟩,
  ⟨"dt.millisecond", [.expr .time], .int32, fun (e, _) => e.dt.millisecond⟩,
  ⟨"dt.microsecond", [.expr .time], .int32, fun (e, _) => e.dt.microsecond⟩,
  ⟨"dt.nanosecond", [.expr .time], .int32, fun (e, _) => e.dt.nanosecond⟩,
  ⟨"dt.time", [.expr .timestamp], .time, fun (e, _) => e.dt.time⟩,
  ⟨"dt.time", [.expr .timestampMs], .time, fun (e, _) => e.dt.time⟩,
  ⟨"dt.time", [.expr .timestampNs], .time, fun (e, _) => e.dt.time⟩,
  ⟨"dt.time", [.expr .time], .time, fun (e, _) => e⟩,
  -- a unidade está no nome, porque o tipo do resultado depende dela
  ⟨"dt.combine_ms", [.expr .date, .expr .time], .timestampMs, fun (d, t, _) => d.dt.combine t .timestampMs⟩,
  ⟨"dt.combine_us", [.expr .date, .expr .time], .timestamp, fun (d, t, _) => d.dt.combine t .timestamp⟩,
  ⟨"dt.combine_ns", [.expr .date, .expr .time], .timestampNs, fun (d, t, _) => d.dt.combine t .timestampNs⟩]

end Tabulean.Dyn
