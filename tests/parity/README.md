# Pure-Omega E2E Compiler Parity Suite (`tests/parity/`)

Requirement-driven, opaque-box, pure-Omega (`.omg`) end-to-end parity test suite verifying `source-rust/` (Rust `omega`) and `source/` (Omega-written `omega`) strictly through their public CLI surfaces and emitted binary artifacts.

## Layout

- `validators/` — Pure `BuildProduct::Package` (`omega_parity_validators`) containing byte-level header parsers (`PSIART` v4, ELF64 LE, Mach-O 64 LE, PE32+, Wasm Core 32-bit/`memory64`, Wasm Component), text/code scanners (`terminates?`, Rust production `BTreeMap`/`BTreeSet`/`HashMap`/`HashSet`), CLI output parsers, and 16 registered positive/negative twin tests.
- `fixtures/tier1/` — Isolated happy-path fixtures (`hello_stdout`, `arithmetic_loops`, `records_slices`, `sum_types_match`, `compare_pkg`, `psi_scalar`, `wasm_freestanding`).
- `fixtures/tier2/` — Negative twins (`neg_syntax`, `neg_unresolved`, `neg_type_mismatch`, `neg_borrow_mut`, `neg_borrow_alias`, `neg_proof_requires`) and boundary/scale fixtures (`empty_unit`, `wasm_70_funcs`, `wasm_300_blocks`, `deep_generics`, `guest_crash`).
- `fixtures/tier3/` — Pairwise cross-feature fixtures (`generics_proofs`, `comptime_clayout`, `multi_pkg/{lib,app}`, `wasm_simd_atomics`, `wasm_mem64`, `compare_expectations`).
- `runner/` + `main.omg` + `build.omg` — Native pure-Omega CLI (`omega_parity`) executing all 60 E2E tests across Tiers 1–4 using `{system}/console_process.omg` (`ConsoleProcessService`) with explicit environments, `TimeHost` deadlines, and isolated scratch directories under `--work-dir`.

## Build & Run

### 1. Verify Validators (Psi vs Native)

```bash
target/release/omega build --compare-tests tests/parity/validators/build.omg < /dev/null
```

### 2. Build the Native Parity Runner

```bash
TMP_BIN="$(mktemp -d)"
target/release/omega build --target linux_x86_64 --build-dir "$TMP_BIN" tests/parity/build.omg < /dev/null
```

### 3. Run Tiers 1–4

```bash
TMP_WORK="$(mktemp -d)"
"$TMP_BIN/omega_parity" \
  --repo "$(pwd)" \
  --rust-omega "$(pwd)/target/release/omega" \
  --work-dir "$TMP_WORK" \
  --tier 1 < /dev/null
```

Pass `--tier <1|2|3|4|all>`, optional `--filter <substring>`, optional `--source-omega <path-to-omega-built-omega>`, optional `--require-source-omega`, optional `--mbx <path>`, and optional `--enable-stage2-build`.

Exit codes:
- `0`: all executed tests passed (and zero skipped when `--require-source-omega` is set)
- `1`: one or more tests failed
- `2`: invalid CLI usage or missing required arguments
