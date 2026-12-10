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

lean_exe «inflate-check» where
  root := `Tests.InflateCheck

lean_exe «taxi-read» where
  root := `Tests.TaxiRead

lean_exe «kern-prof» where
  root := `Tests.KernProf

lean_exe «snappy-check» where
  root := `Tests.SnappyCheck

lean_exe «parquet-copy» where
  root := `Tests.ParquetCopy
