import Tabulean.Api.Core
import Tabulean.Parquet
import Tabulean.IO.ParquetWrite

/-! # Gravação a partir da API (`df.write_parquet(path)`)

`df.writeParquet "saida.parquet"`. Nomes de coluna repetidos são erro de **compilação** (o leitor
acha colunas pelo nome; o polars nem deixa criar um frame assim). Por isso a serialização é
total: `writeBytes_eq` prova que o escritor não tem como falhar num frame aceito aqui.

**Garantia de conteúdo.** O que se espera do arquivo é `Parquet.RoundTrips df o`: ler os bytes
gravados devolve as mesmas linhas. `Parquet.read_write_wf` (`Proof/ParquetTextWF.lean`) prova isso para os
frames criados pela API, dentro dos limites de tamanho de `WriteLimits`. Que outras ferramentas leem o
arquivo é testado, não provado (`docs/parquet-ida-e-volta.md`). -/

namespace Tabulean

namespace DataFrame
variable {σ : Schema}

/-- Bytes do arquivo Parquet. -/
def toParquetBytes (df : DataFrame σ) (opts : Parquet.WriteOpts := {})
    (_distinct : σ.Distinct := by distinct_columns) : ByteArray :=
  Parquet.writeRaw (Parquet.rawCols df.cols #[]) df.nrows opts

/-- **A serialização não falha**: com nomes distintos, o escritor devolve exatamente estes bytes. -/
theorem writeBytes_eq (df : DataFrame σ) (opts : Parquet.WriteOpts) (h : σ.Distinct) :
    Parquet.writeBytes df opts = .ok (df.toParquetBytes opts h) := by
  simp [Parquet.writeBytes, toParquetBytes, h]

/-- `df.write_parquet(path)`. Opções em `Parquet.WriteOpts` (codec, tamanho de row group, …);
só erros de disco são possíveis. -/
def writeParquet (df : DataFrame σ) (path : System.FilePath) (opts : Parquet.WriteOpts := {})
    (distinct : σ.Distinct := by distinct_columns) : IO Unit :=
  IO.FS.writeBinFile path (df.toParquetBytes opts distinct)

end DataFrame

/-- **Contrato da gravação**: ler o que foi gravado dá as mesmas linhas. -/
def Parquet.RoundTrips {σ : Schema} (df : DataFrame σ) (opts : Parquet.WriteOpts) : Prop :=
  ∃ bs d, Parquet.writeBytes df opts = .ok bs ∧ Parquet.readBytes σ bs = .ok d ∧ d.toRows = df.toRows

end Tabulean
