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

lean_exe «mem-bench» where
  root := `Tests.MemBench

lean_exe «mem-check» where
  root := `Tests.MemCheck
