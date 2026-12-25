# Bootstrap-chain tooling

This directory holds replaceable helper scripts that run the bootstrap chain,
stamp tapes, pack artifacts, and check repository layout. It contains no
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
`stamp_seed` rejects any other bytes.
`tools/bootstrap/beta/artifact_env.sh` pins `beta_compiler.beta` and
`beta_compiler_bytecode.tape` the same way; those files are audited in
`bootstrap/beta/AUDIT.md` and decoded by `tests/bootstrap/interpreted/beta/compiler/root_audit/`.
`tools/bootstrap/gamma/evaluator_env.sh` pins `gamma_evaluator.beta` and
`gamma_evaluator_bytecode.tape` against
`bootstrap/gamma/interpreter/EVALUATOR_PROFILE.md`. Matching digests check file
identity, not correctness.

`tools/bootstrap/delta/compiler_env.sh` pins the Delta compiler's request entry,
source manifest, ordered support manifest, `GammaComposedV2` record,
packed source bundle, and packed support section against
`bootstrap/delta/compiler/README.md` and `delta_compiler.composed`. It verifies
that the record names the chosen evaluator tape, source bundle, and support
section, and also pins the staged-compiler test's `development_driver.gamma`
diagnostic entry on top of those members. The archived
[_Delta identity test_](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/bootstrap/delta-identity.sh)
lists its refusal cases.

`tools/bootstrap/epsilon/evaluator_env.sh` pins
`epsilon_compiler.delta.sources` and the packed evaluator bundle against
`bootstrap/epsilon/interpreter/README.md`. Both helpers abort before writing if
any byte, manifest, or member differs. The Epsilon helper also pins the
interpreted Omega executable test's private `execution_driver.delta` adapter
and the profile 1 receipt described in [EVALUATOR_PROFILE.md](../../bootstrap/epsilon/interpreter/EVALUATOR_PROFILE.md).
Use `require_epsilon_evaluator_receipt_identity FILE` for that reconstruction.
The executable gate checks its larger profile 2 receipt in
[`gate_lib/`](../../tests/bootstrap/interpreted/gate_lib/) before execution,
including on cache hits. [`epsilon/portable/`](../../tests/bootstrap/interpreted/epsilon/portable/)
checks the separate [canonical entry and receipt](../../bootstrap/epsilon/interpreter/EVALUATOR_ENTRY.md). The archived
[Epsilon identity test](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/bootstrap/epsilon-identity.sh)
records those driver and output refusals and every consuming test's record.

`tools/bootstrap/omega/compiler_env.sh` checks the packed D bundle against
the `# packed <byte-count> <sha256>` line immediately after the header in
`omega_compiler.epsilon.sources`. It also pins the entry files appended by
the omega-parser, omega-outcome, omega-request, and omega-executable tests, plus
the omega-request test's canonical sealed request fixture. The same script pins D's OCREQ input file, `program.omg`
(184 bytes, SHA-256 `94630b5a9c95a026561ccf6e990039238e00edda5ef6946cf66f799ee8e8a2b9`),
which is passed as sealed stdin rather than listed in the manifest.

The archived
[identity gates](https://github.com/CathedralOS/Omega/tree/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/bootstrap)
verified exact output bytes and rejected corrupted or truncated inputs against
these pins. They checked records produced by the programs that consume the
bytes, never by grepping docs for copied hashes or sizes. The linked audit and
profile docs describe each artifact and its requirements.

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

`./target/release/xtask source-closure MANIFEST OUTPUT` validates source files in manifest
order and concatenates them. `GammaSourceClosureV1` packs `.gamma` files for
the Delta compiler and runtime support; `DeltaSourceClosureV1` packs `.delta`
files for the Epsilon evaluator; `EpsilonSourceClosureV1` packs `.epsilon`
files for Omega D. Each member row lists an ID, byte length, digest, and relative
path. The manifest must list every source file in its directory; missing,
extra, wrong-language, stale, or symlinked files fail before overwriting the
output. `--prefix ENTRY` prepends one non-member entry file (a marked entry or
diagnostic header) that must be a regular file with the matching suffix and no
forbidden bytes. Directory scanning only verifies completeness—it never chooses
or orders inputs.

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
| `alpha/seed_env.sh` | `alpha-beta-edge.sh` validates the seed. Both tape materializers use `stamp_seed` to install bytes in its tape hole. |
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

## Adding a compiler tape

The tape inventory covers all of `bootstrap/`. Only the Beta compiler and
Gamma evaluator have bound tapes today. Keep generated outputs outside that
tree. For each [bootstrap contract](../../bootstrap/CONTRACT.md) step, record the exact
product source set, producer, tape, semantics, resource limits, observations,
construction evidence and trust assumptions with the edge. Extend the existing
Omega environment helper to verify that binding before materialization, add
the path to the inventory and test substitution and truncation at the consuming
gate. Omega-in-Epsilon produces the first Alpha-hosted Omega-in-Omega compiler,
which then compiles Omega-in-Omega itself. The self-rebuild and product
acceptance and refusal runs supply separate evidence.

The retired `verify-lattice.sh`, `test-paths.sh`, old bootstrap-role wrapper,
future-artifact paths, root compiler cache, and receipt profiles tested nothing
of their own and remain in Git history.
