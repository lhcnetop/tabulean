import Lake
open Lake DSL

package tabulean where
  version := v!"0.1.0"
  leanOptions := #[⟨`autoImplicit, false⟩]

-- `Tabulean.Dyn`, o motor do pacote Python, é compilado junto, mas `import Tabulean` não o traz
@[default_target]
lean_lib Tabulean where
  globs := #[.one `Tabulean, .one `Tabulean.Dyn]

lean_exe «tabulean-tests» where
  root := `Tests.Main

lean_exe «api-tests» where
  root := `Tests.Api

lean_exe «api-teoremas» where
  root := `Tests.ApiTeoremas

lean_exe «regressoes» where
  root := `Tests.Regressoes

lean_exe «mem-bench» where
  root := `Tests.MemBench

lean_exe «mem-check» where
  root := `Tests.MemCheck

lean_exe «taxi-bench» where
  root := `Tests.TaxiBench
lean_exe «inflate-check» where
  root := `Tests.InflateCheck

lean_exe «taxi-read» where
  root := `Tests.TaxiRead

lean_exe «kern-prof» where
  root := `Tests.KernProf

lean_exe «snappy-check» where
  root := `Tests.SnappyCheck

lean_exe «zstd-check» where
  root := `Tests.ZstdCheck

lean_exe «parquet-copy» where
  root := `Tests.ParquetCopy

lean_exe «schema-test» where
  root := `Tests.SchemaTest

lean_exe «zstd-prof» where
  root := `Tests.ZstdProf

lean_exe «parquet-seletivo» where
  root := `Tests.ParquetSeletivo

lean_exe «interfaces» where
  root := `Tests.Interfaces

lean_exe «execucao» where
  root := `Tests.Execucao

lean_exe «texts» where
  root := `Tests.Texts

lean_exe «concat-teste» where
  root := `Tests.Concat

lean_exe «missing-cases» where
  root := `Tests.MissingCases

-- ida e volta do Parquet, tipo a tipo (`scripts/check.sh`)
lean_exe «ida-e-volta» where
  root := `Tests.IdaEVolta

-- modelo de custo do estudo de GPU (`docs/gpu.md`): só provas, fora da biblioteca
lean_lib «gpu-custo» where
  roots := #[`Tests.GpuCusto]

lean_exe «gpu-perfil» where
  root := `Tests.GpuPerfil

lean_exe «taxi-example» where
  root := `Examples.Taxi

lean_exe «api-bench» where
  root := `Tests.ApiBench

-- as consultas de cada conjunto de dados de `api-bench`
lean_lib ApiBenchConsultas where
  roots := #[]
  globs := #[.submodules `Tests.ApiBench]

-- estudo de cópias (`Estudo/`): fora da biblioteca
lean_exe «estudo-escrita» where
  root := `Estudo.Escrita

lean_exe «estudo-colunas» where
  root := `Estudo.Colunas

lean_lib Estudo where
  roots := #[`Estudo.Vistas, `Estudo.Meio]

lean_exe «estudo-pedacos» where
  root := `Estudo.Pedacos

lean_exe «join-bench» where
  root := `Tests.JoinBench

lean_exe «conc-bench» where
  root := `Tests.ConcBench

-- roda planos em JSON sobre arquivos Parquet: é o que o pacote Python usa
lean_exe «tabulean-engine» where
  root := `Engine.Main

lean_exe «estudo-meio» where
  root := `Estudo.MeioBench

lean_exe «estudo-ruins» where
  root := `Estudo.Ruins
