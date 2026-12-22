# Rust producer omission audit

`./target/release/xtask rust-producer-omission` scans a declared set of bootstrap inputs for
dependencies on the Rust compiler or its build tools. Anything undeclared sits
outside the audit. See [Rust compiler and trust boundary](../../source-rust/README.md).

## Inputs

- `--manifest PATH` (repeatable) — one member path per line. Files starting with
  a `*SourceClosureV1` header are parsed as `*.sources` closure manifests using
  the fifth field of each `member` row; other files list one relative path per
  line, skipping blank and `#` lines. Paths are relative to the manifest's
  directory, matching `./target/release/xtask source-closure`.
- `--steps PATH` (repeatable) — declared build and run commands, one per line
  (env scripts, run sheets, wrapper scripts). The auditor checks every shell
  token.
- `--root DIR` — declared checkout root (defaults to the current checkout).
  Members resolving outside it count as checkout-derived paths.
- `--record OUT.json` — write the `ReleaseRecordSubstrateV1` audit record
  (subject, member/step counts, checks, findings, verdict).
- `--require omitted|present` — fail if the verdict does not match; use this to
  pin the expected state in a gate.

## Findings

| Check | Fails when a member or step |
| --- | --- |
| `producer-artifact` | contains a `source-rust`, archived `omega-rust-v2`, or legacy `omega-rust` path component |
| `producer-build-step` | invokes `cargo`, `rustc`, `rustup`, `mbx`, `nextest`, or `cargo-nextest`, or references those Rust trees |
| `checkout-derived-path` | uses `..` traversal, an absolute path, `CARGO_MANIFEST_DIR`/`OUT_DIR`, or reaches `source/library` via checkout-relative traversal |
| `canonical-spelling` | is not a canonical relative POSIX path (same rules as `./target/release/xtask source-closure`) |

Exit status: `0` = expected verdict matched (omitted by default), `1` = verdict
mismatch, `2` = malformed input. With `--require present`, findings exit `0`.
Record subjects store canonical absolute paths so inputs resolve from any
working directory.

## Example

The bootstrap compiler closure and its env scripts pass today:

```bash
./target/release/xtask rust-producer-omission \
  --manifest bootstrap/omega/compiler/omega_compiler.epsilon.sources \
  --steps tools/bootstrap/paths.sh \
  --steps tools/bootstrap/omega/compiler_env.sh \
  --require omitted
```

```powershell
.\target\release\xtask.exe rust-producer-omission `
  --manifest bootstrap/omega/compiler/omega_compiler.epsilon.sources `
  --steps tools/bootstrap/paths.sh `
  --steps tools/bootstrap/omega/compiler_env.sh `
  --require omitted
```

## Gate

The gate audits the bootstrap language manifests and scripts under
`tools/bootstrap/`, while chain hygiene checks bound member and entry
identities. See [Omission gate](../../tools/rust_producer_omission.sh) and
[Chain hygiene](../../tools/bootstrap/check-chain-hygiene.sh).

This is **developer-only verification**. Build the pure-Omega `xtask` CLI once
with `omega build --build-dir target/release/omega-xtask-build tools/xtask/build.omg`
(copying `omega-program` to `target/release/xtask`), then run the shell gate.
`OMEGA_XTASK_BIN` can point to an existing binary; archive regression tests
reuse it with their own `--root`. Pure-Omega `xtask` hosts this auditor plus the
source-closure, alpha-forge, and gamma-invoke helpers, which only pack and run
bytes rather than compiling a bootstrap stage.
The bootstrap build still uses the Alpha seed, accepted Beta tape, and source
inputs.

The verifier rejects empty input sets, malformed manifests, non-regular files,
and forbidden member paths. Source-closure packing separately checks member
existence, symlinks, inventory, and byte hashes. Step inspection tokenizes each
shell line (including quotes and escapes), ignores comments, and splits
incomplete fragments on whitespace. Because it only reads declared text, it does
not run the shell or discover indirect dependencies.

## Boundary

The product can still depend on this checkout at runtime when locating bundled
`source/library`; that dependency belongs to the product's input set. See
[Toolchain library lookup](../../source-rust/subsystems/compiler/build/inputs/source/toolchain_library.rs).
