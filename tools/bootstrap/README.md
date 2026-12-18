# Bootstrap-chain tooling

This directory holds replaceable helper scripts that run the bootstrap chain,
stamp tapes, pack artifacts, and check repository layout. It contains no
language rules, compiler source, proofs, canonical artifacts, or test suites.
These temporary host scripts follow the
[whole-chain minimization contract](../../bootstrap/MINIMIZATION.md).

```sh
mbx build --release -p xtask
sh tools/bootstrap/check-chain-hygiene.sh
sh tests/bootstrap/interpreted/alpha-beta-edge.sh --edge
```

The second command lives with the cross-stage tests and checks the finished
part of the chain: the audited Alpha seed's behavior and a byte-exact rebuild
of the trusted Beta compiler. No script claims to run a full chain or reports
status for compiler stages that do not exist yet.

`tools/bootstrap/alpha/seed_env.sh` pins the exact size and SHA-256 of the
audited Alpha container chosen in `bootstrap/alpha/README.md`;
`stamp_seed` rejects any other bytes.
`tools/bootstrap/beta/artifact_env.sh` pins `beta_compiler.beta` and
`beta_compiler_bytecode.tape` the same way; those files are audited in
`bootstrap/beta/AUDIT.md` and decoded by `tests/bootstrap/interpreted/beta/compiler/root-audit.py`.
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
and the evaluator output hash rebuilt by the pinned Delta stage. The archived
[Epsilon identity test](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/bootstrap/epsilon-identity.sh)
records those driver and output refusals and every consuming test's record.

`tools/bootstrap/omega/compiler_env.sh` pins
`omega_compiler.epsilon.sources` and the packed D bundle against
`bootstrap/omega/compiler/README.md`. It also pins the entry files appended by
the omega-parser, omega-outcome, omega-request, and omega-executable tests, plus
the omega-request test's canonical sealed request fixture (each test's README
documents its own). The same script pins D's OCREQ input file, `program.omg`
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

`mbx xtask source-closure MANIFEST OUTPUT` validates source files in manifest
order and concatenates them. `GammaSourceClosureV1` packs `.gamma` files for
the Delta compiler and runtime support; `DeltaSourceClosureV1` packs `.delta`
files for the Epsilon evaluator; `EpsilonSourceClosureV1` packs `.epsilon`
files for Omega D. Each row lists an ID, byte length, digest, and relative
path. The manifest must list every source file in its directory; missing,
extra, wrong-language, stale, or symlinked files fail before overwriting the
output. `--prefix ENTRY` prepends one non-member entry file (a marked entry or
diagnostic header) that must be a regular file with the matching suffix and no
forbidden bytes. Directory scanning only verifies completeness—it never chooses
or orders inputs.

`paths.sh` exports canonical paths for each directory. It may name future
artifacts before they exist; the layout check does not require them to be
present. The [proof test helper](../../tests/bootstrap/proofs/sources_env.sh)
handles paths and identity checks for optional proof experiments. Shell scripts
only launch tools and can be replaced. Source-bundle packing, forging the
Windows Alpha binary, and running the Gamma evaluator are `xtask` commands.
None of these helpers may parse an accepted language, lower code, invent proof
premises, or decide language acceptance.

Subdirectories contain sourceable scripts for building or verifying artifacts.
Tests under `tests/` call them, while canonical artifacts stay in their
language directories.

## Retention and deletion

| Child/files | Present consumer | Deletion condition |
| --- | --- | --- |
| `paths.sh` | Alpha, Beta, Gamma, Delta, Epsilon, Omega, and layout tests that share canonical paths. | Move remaining paths into a single simpler runner, delete this file, and update all callers together. |
| `check-chain-hygiene.sh` | Checks language layout, pinned artifact hashes, and that declared routes omit the Rust compiler. | Replace when another check verifies the same inventories, hashes, and dependencies. |
| `alpha/` | Alpha seed selection and tape stamping for tests and tools. | Delete only when every caller has an equally direct runner. |
| `beta/` | Trusted Beta compiler setup with hash verification, plus disposable builds. | Delete only when every caller has an equally direct runner. |
| `gamma/evaluator_env.sh` | Setup for the Beta-written Gamma evaluator. | Delete only when every caller has an equally direct runner. |
| `delta/compiler_env.sh` | Hash verification and source packing for the Gamma-written Delta compiler and its staged-compiler diagnostic entry. | Delete only when every caller has an equally direct runner. |
| `epsilon/evaluator_env.sh` | Hash verification and source packing for the Delta-written Epsilon evaluator. | Delete only when every caller has an equally direct runner. |
| `omega/compiler_env.sh` | Hash verification and source packing for the Epsilon-written Omega compiler D. | Delete only when every caller has an equally direct runner. |
| `mbx xtask source-closure` | Byte-exact source packing for the Delta compiler, Epsilon evaluator, and Omega compiler bundles. | Delete only when the lower compilers read the same source manifests directly. |

The retired `verify-lattice.sh`, `test-paths.sh`, old bootstrap-role wrapper,
future-artifact paths, root compiler cache, and receipt profiles tested nothing
of their own and remain in Git history.
