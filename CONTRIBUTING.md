# Contributing

`main` always builds, passes the tests and has no `sorry`. Every change reaches it through a pull request.

## Branches and pull requests

1. Branch from `main` and name the branch by kind: `feat/`, `fix/`, `perf/`, `proof/`, `docs/` or `ci/`, e.g. `perf/join-hash`.
2. Keep one subject per PR. Refactoring that a feature needs goes first, in its own PR.
3. If a PR depends on another open one, branch from it and say so in the description.
4. PRs are squash-merged: each becomes one commit on `main`, with the PR title as its message. Write the title as a short imperative sentence. English and Portuguese are both fine.
5. After a PR you depend on is merged, merge `main` into your branch. There is no need to force-push.
6. The branch is deleted after the merge.

## What a change needs

- **Green CI.** The `verificacao` check is required: it builds from scratch, runs the tests, checks axioms and re-checks the proofs. Run `scripts/check.sh --sem-taxi` locally first. Changes to documentation only skip all that and pass in seconds.
- **No shortcuts in the library.** `sorry`, `native_decide`, `bv_decide`, `implemented_by` and `unsafe` are not allowed under `Tabulean/`. Theorems may depend only on `propext`, `Classical.choice` and `Quot.sound`.
- **The Parquet round trip covers every column type.** `read_write_all` (`Tabulean/Proof/ParquetAll.lean`) proves that writing and reading a dataframe gives back the same rows. A new `DType` enters it with writer, reader and proof; it is never excluded in `ColOK`, and the writer never accepts a type the reader refuses. `ColOK_of_ne_utf8` does not compile if a type is excluded, `scripts/IdaEVolta.lean` fails if the statement or its assumptions differ from `scripts/ida-e-volta.txt`, and `Tests/IdaEVolta.lean` writes and reads every type with nulls, extreme values and each write option. A deliberate change to the statement updates the reference in the same PR: `IDA_E_VOLTA_ATUALIZA=1 lake env lean scripts/IdaEVolta.lean`.
- **A specification for each public operation.** New API operations come with a theorem that describes the resulting rows (`toRows_*`). A simple, correct implementation is enough for a first version.
- **Public contracts are frozen.** `contratos/` (in Portuguese) shows, level by level, the public structures, definitions and theorem statements, generated from the compiled code. `scripts/Contratos.lean` fails if any of them differs, if a theorem uses a new axiom, or if a public operation has neither a contract nor a line with the reason in `contratos/fonte/sem-contrato.txt`. A deliberate change updates the reference in the same PR, and the PR says why: `CONTRATOS_ATUALIZA=1 lake env lean scripts/Contratos.lean`.
- **Proof before speed in the API.** A fast path is used by the API only when it is proved equal to the specification. A faster kernel without a proof can live in `Tabulean/Compute`, clearly marked as tested only.
- **Honest claims.** The PR says what is proved, what is only tested and what is not covered. Performance numbers state the data size, the number of threads and the machine, with before and after. A comparison with polars is against its best mode: `scripts/bench.py` runs each polars query eager, lazy and streaming and takes the fastest, and does the same with the public modes of Tabulean. Never claim a win over eager polars alone, nor with an internal kernel that the API does not reach. A new polars query is written in its fastest form; the rules are in `scripts/bench_modos.py`.
- **Regression tests for bugs.** A fix comes with a test that fails without it.

## Changes that need discussion first

Open an issue before changing any of these, because most of the code depends on them:

- the core modules `Word`, `Buf`, `Bitmap`, `Column`, `DataFrame`, `Ops`, `Utf8` and `Timestamp`, including new column types;
- the signature of a public operation, or the statement of a public theorem;
- the toolchain, or any new dependency.

## Versions

Versions follow `0.MINOR.PATCH` while the API is unstable. A minor version may break code; the changelog says what broke and how to adapt. Releases are tags on `main`.
