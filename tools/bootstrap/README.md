# Bootstrap-chain tooling

This directory holds replaceable helper scripts that run the bootstrap chain,
stream tapes, pack artifacts, and check repository layout. It contains no
language rules, compiler source, proofs, canonical artifacts, or test suites.
These temporary host scripts follow the
[whole-chain minimization contract](../../bootstrap/MINIMIZATION.md).

```sh
omega build --build-dir target/release/omega-xtask-build tools/xtask/build.omg
sh tools/bootstrap/check-chain-hygiene.sh
sh tests/bootstrap/interpreted/alpha-beta-edge.sh --edge
```

The last command lives with the cross-stage tests and checks the finished
part of the chain: the audited Alpha seed's behavior and a byte-exact rebuild
of the trusted Beta compiler. No script claims to run a full chain or reports
status for compiler stages that do not exist yet.

`tools/bootstrap/alpha/seed_env.sh` pins the exact size and SHA-256 of the
audited Alpha container chosen in `bootstrap/alpha/README.md`;
`run_alpha` rejects any other bytes.
`tools/bootstrap/beta/artifact_env.sh` pins `beta_compiler.beta` and
`beta_compiler_bytecode.tape` the same way; those files are audited in
`bootstrap/beta/AUDIT.md` and decoded by `tests/bootstrap/interpreted/beta/compiler/root_audit/`.
`tools/bootstrap/gamma/evaluator_env.sh` rebuilds Beta and uses it to
assemble `gamma_evaluator.beta` into `gamma.tape` in the run directory.
It verifies the source and output against
`bootstrap/gamma/interpreter/EVALUATOR_PROFILE.md`. Matching digests check file
identity, not correctness.

`tools/bootstrap/delta/compiler_env.sh` pins the Delta compiler's request entry,
source manifest, ordered support manifest, `GammaComposedV2` record,
packed source bundle, and packed support section against
`bootstrap/delta/compiler/README.md` and `delta_compiler.composed`. It verifies
that the record names the chosen evaluator tape, source bundle, and support
section.

`tools/bootstrap/epsilon/evaluator_env.sh` pins
`epsilon_compiler.delta.sources` and the packed evaluator bundle against
`bootstrap/epsilon/language/README.md`. Both helpers abort before writing if
any bound input differs. The Epsilon helper checks the profile 1 receipt in
[EVALUATOR_PROFILE.md](../../bootstrap/epsilon/language/EVALUATOR_PROFILE.md).
Use `require_epsilon_evaluator_receipt_identity FILE` for that reconstruction.
The executable gate checks its larger profile 2 receipt in
[`gate_lib/`](../../tests/bootstrap/interpreted/gate_lib/) before execution,
including on cache hits. [`epsilon/portable/`](../../tests/bootstrap/interpreted/epsilon/portable/)
checks the separate [canonical entry and receipt](../../bootstrap/epsilon/language/EVALUATOR_ENTRY.md).

`tools/bootstrap/omega/compiler_env.sh` checks the Omega compiler against
the packed identity in `omega_compiler.epsilon.sources`. The shell checks
that the gate inputs exist. Each gate owns the checks on its test drivers,
requests and execution results.

`check-chain-hygiene.sh` checks the selected Alpha seed, Beta compiler,
Gamma evaluator, compiler source bundles, gate drivers, control manifests
and request inputs. It verifies that manifest members and bootstrap steps
omit the Rust compiler, and that the Delta interpreter's source list and
Epsilon compiler and runtime lists resolve to files inside their own language
directories. Alpha and Beta use flat seed directories; Gamma, Delta, Epsilon,
and Omega keep implementations under their language directories. The Linux
launcher and proof experiments live in [bootstrap tests](../../tests/bootstrap/).
[Route reports](../../wiki/development/bootstrap/) record measured results.

The hygiene check inspects tracked and untracked non-ignored files in a
checkout, or all files in a source archive, ignoring empty directories left by
moves. `sh tests/bootstrap/interpreted/chain-hygiene.sh` tests both modes and
confirms that a new implementation can coexist with existing routes.

`xtask source-closure MANIFEST OUTPUT` reads an ordered list. The first line
is `GammaSourceClosureV2`, `DeltaSourceClosureV2` or `EpsilonSourceClosureV2`,
matching the language of the input files.

```text
# packed <total bytes> <SHA-256 of concatenated members>
member <bytes> <relative path>
```

Rows after the packed identity give assembly order and byte boundaries for
replay. There are no separators between files. The packer checks each length,
source bytes, path containment, suffix and exact inventory. It refuses duplicate
paths, symlinks and a changed packed identity before publishing any output.
`--prefix ENTRY` validates and prepends a separate entry of the same language.
The packed identity covers the members alone. The Delta composed record
also binds the prefixed compiler.

`paths.sh` exports canonical paths for each directory. Add a tape path only when its
consumer and identity check land together. The [proof test helper](../../tests/bootstrap/proofs/sources_env.sh)
handles paths and identity checks for optional proof experiments. Shell scripts
only launch tools and can be replaced. Source-bundle packing, forging the
Windows Alpha binary, and running the Gamma evaluator are `xtask` commands.
None of these helpers may parse an accepted language, lower code, invent proof
premises, or decide language acceptance.

Subdirectories contain sourceable scripts for building or verifying artifacts.
Tests under `tests/` call them, while canonical artifacts stay in their
language directories.

## Retention and deletion

The [retention test](../../bootstrap/MINIMIZATION.md#retention-test) applies to
each input. Follow these consumers under [tests/bootstrap/interpreted/](../../tests/bootstrap/interpreted/).

| Input or helper | Consumer and reason to retain it |
| --- | --- |
| `paths.sh` and `check-chain-hygiene.sh` | `chain-hygiene.sh` exercises the shared paths and rejects displaced owners, changed inputs and producer dependencies. |
| `alpha/seed_env.sh` | `alpha-beta-edge.sh` validates the seed. Both tape materializers use `run_alpha` to frame the raw tape followed by guest stdin. |
| `beta/artifact_env.sh` | `beta/compiler/reconstruction.sh` calls `materialize_beta_compiler` for the self-rebuild. `tools/bootstrap/beta/build.sh` uses it for disposable programs. |
| `gamma/evaluator_env.sh` | `omega-executable/run.sh` calls `materialize_gamma_evaluator` or checks the Beta reconstruction against the selected evaluator. |
| `delta/compiler_env.sh` | [`delta/containment/`](../../tests/bootstrap/interpreted/delta/containment/) calls `materialize_delta_compiler` and `materialize_delta_support` to compile Delta requests. |
| `epsilon/evaluator_env.sh` | [`epsilon/portable/`](../../tests/bootstrap/interpreted/epsilon/portable/) calls `materialize_epsilon_evaluator` and appends the canonical entry. `omega-executable/run.sh` uses the private driver. |
| `omega/compiler_env.sh` | `omega-executable/run.sh` calls `materialize_omega_compiler` and checks its customer entries. |
| `xtask source-closure` | The Delta, Epsilon and Omega materializers verify ordered members and pack the exact bundles consumed above. |

Hygiene independently checks the Delta diagnostic prefixes, Epsilon drivers
and controls, and Omega parser, outcome, request and executable inputs.
These checks establish byte identity only. Retire a helper when its last
consumer disappears or takes over its checks and packing directly.

## Reproducing compiler tapes

The only tape admitted under `bootstrap/` is the Beta compiler. Generate
all successor tapes in a separate work directory. Record the producer,
inputs, resource profile, output identity and behavior for each
[construction step](../../bootstrap/CONTRACT.md). Verify the output before
passing it to the next stage. Product self-rebuild and rejection tests
supply separate evidence for the final step.

The retired `verify-lattice.sh`, `test-paths.sh`, old bootstrap-role wrapper,
future-artifact paths, root compiler cache, and receipt profiles tested nothing
of their own and remain in Git history.
