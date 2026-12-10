import Lake
open Lake DSL

package frame where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib Frame

lean_exe «frame-tests» where
  root := `Tests.Main

lean_exe «parquet-check» where
  root := `Tests.ParquetCheck

lean_exe «col-prof» where
  root := `Tests.ColProf

lean_exe «api-tests» where
  root := `Tests.Api

lean_exe «api-teoremas» where
  root := `Tests.ApiTeoremas

lean_exe «mem-bench» where
  root := `Tests.MemBench

lean_exe «mem-check» where
  root := `Tests.MemCheck

lean_exe «taxi-bench» where
  root := `Tests.TaxiBench
