# Mark IV Area 4 — CLI Adversarial Fixtures

Self-contained Omega projects and inputs probing CLI trust boundaries, silent truncations, and fail-closed invariants across `source/application/cli/` and the `worker-82` Rust control (`source-rust/`).

| Fixture | Surface Probed | Phase 0 Ref | Exact Invocation | Expected Spec Outcome |
| --- | --- | --- | --- | --- |
| `cli_01_use_past_8kib/` | `use` import past 8,192 bytes | `S-15` | `omega run main_pos.omg` (control) vs `omega run main.omg` (>8 KiB) | Both compile & exit `0` |
| `cli_02_excl_targets_over_16/` | >16 service exclusions (`Svc01..Svc18`, body reaches `Svc18`) | `S-17` | `omega build build.omg` | Reject (`EXIT != 0`, `Svc18` excluded) |
| `cli_03_batch_manifest_513b/` | 513+ byte line in `batch-check` manifest | `S-18` | `omega batch-check manifest_513b.txt` | Either succeed on full path (`EXIT=0`, `ok=1 fail=0`) or fail closed (`EXIT != 0`, never silent truncation) |
| `cli_04_malformed_dep_build/` | Malformed dependency `dep/build.omg` | `S-13` | `omega --check build.omg` | Reject (`EXIT != 0`) |
| `cli_05_packages_audit_corrupt/` | `omega packages audit` with corrupt `corrupt_extra.omg` | `S-25` | `omega packages audit --project .` | Reject / report error (`EXIT != 0`) |
| `cli_06_allow_network_and_keep/` | `--allow Network` and `--keep` flags | `S-28` | `omega run --keep main_pure.omg`; `omega build --allow Network build.omg` | `--keep` retains build dir (`EXIT=0`); `--allow Network` honored |
| `cli_07_streaming_validator/` | `--validator` on streaming / product build | `S-03` | `omega --validator TargetOperationCorrespondence build.omg` | Runs named validator or fails closed if unsupported |
| `cli_08_saved_psi_corrupt/` | Saved `.psi` (`PSIART` v4) valid vs corrupted header/bytes | `R`, `W` | `omega --emit-psi`, `omega psi inspect --artifact`, `omega run` | Valid `.psi` succeeds (`EXIT=0`); corrupted `.psi` rejects (`EXIT != 0`) |
| `cli_09_uncalled_generic_false/` | Uncalled generic machine with impossible `ensures` | `X` | `omega --check build.omg` | Reject (`EXIT != 0`, uncalled generic body checked) |
