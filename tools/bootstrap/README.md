# Bootstrap-chain tooling

This directory holds replaceable scripts that run the bootstrap chain, write
tapes, build exact artifacts and check the chain's layout. It holds no
language semantics, compiler source, proof, canonical artifact or test corpus.
These temporary host scripts fall under the
[whole-chain minimization contract](../../bootstrap/MINIMIZATION.md).

```sh
sh tools/bootstrap/check-chain-hygiene.sh
sh tests/bootstrap/interpreted/alpha-beta-edge.sh --edge
```

The second command, kept with the cross-rung tests, checks the finished part
of the chain: the audited Alpha seed's behavior and an exact rebuild of the
trusted Beta compiler. No wrapper calls it a full chain run or prints status
for compiler edges that do not exist.

`tools/bootstrap/alpha/seed_env.sh` pins the exact size and SHA-256 of the
audited Alpha container chosen in `bootstrap/alpha/README.md`;
`stamp_seed` refuses any other bytes.
`tools/bootstrap/beta/artifact_env.sh` pins the exact size and SHA-256 of
`beta_compiler.beta` and `beta_compiler_bytecode.tape` and refuses any
other bytes; these identities are audited in
`bootstrap/beta/AUDIT.md` and decoded by `tests/bootstrap/interpreted/beta/compiler/root-audit.py`.
`tools/bootstrap/gamma/evaluator_env.sh` pins `gamma_evaluator.beta` and
`gamma_evaluator_bytecode.tape` the same way against
`bootstrap/gamma/interpreter/EVALUATOR_PROFILE.md`. A matching digest checks
identity; it is not a proof.

`tools/bootstrap/delta/compiler_env.sh` pins the Delta edge's request entry,
source manifest, ordered support-member manifest, `GammaComposedV2` record,
repacked canonical closure and packed support section the same way against
`bootstrap/delta/compiler/README.md` and `delta_compiler.composed`. It
checks that the record names the chosen evaluator tape, packed closure
and packed support section. It also pins the staged-compiler gate's
`development_driver.gamma` diagnostic entry, packed on top of the pinned
member bytes. The archived [_Delta identity test_](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/bootstrap/delta-identity.sh) records its refusal cases.
`tools/bootstrap/epsilon/evaluator_env.sh` pins the
`epsilon_compiler.delta.sources` manifest and repacked evaluator closure
against `bootstrap/epsilon/interpreter/README.md`. Both refuse before writing if
the bytes differ from the pins, including a changed manifest or member. The Epsilon file also pins the interpreted Omega executable gate’s private `execution_driver.delta`
slice adapter and the evaluator receipt identity that the pinned Delta edge
rebuilds from the pinned evaluator, driver and support section;
the archived [Epsilon identity test](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/bootstrap/epsilon-identity.sh) records the driver and receipt refusals
and every consuming gate's record.

`tools/bootstrap/omega/compiler_env.sh` pins the
`omega_compiler.epsilon.sources` manifest and repacked D closure against
`bootstrap/omega/compiler/README.md` the same way. It also pins the
entries the omega-parser, omega-outcome, omega-request and omega-executable
gates append on top of the pinned member bytes, and
the omega-request gate's canonical sealed request fixture; each gate's
README records its own. The same file pins D's OCREQ request entry,
`program.omg`: the canonical 180-byte Omega source the request compiles,
SHA-256 `9cc2d065cf33e3a9de241d061f407665892f7171a431936a0e5ad9e5d3eeea85`.
It is a separate input fed to the pinned customer entry as sealed bytes,
not a manifest member.

The archived [identity gates](https://github.com/CathedralOS/Omega/tree/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/bootstrap) checked the exact bytes written
and that corrupted or truncated bytes are refused, against the pins. They
checked the records of the programs that use the bytes, but never grep
documentation for copies of the hashes or byte counts: a pin repeated in
prose proves nothing new. The cited audit and profile documents explain each
artifact and its obligations.

`check-chain-hygiene.sh` verifies the Alpha and Beta artifacts and the
declared compiler source closures. It checks that their manifest members and
bootstrap steps omit the Rust producer. The Delta interpreter's ordered source
list and the Epsilon compiler and runtime lists must resolve to source files
under their respective language directories. Alpha and Beta have flat seed
directories. Gamma, Delta, Epsilon and Omega keep implementations under their
language. The Linux launcher and proof experiments live under
[bootstrap tests](../../tests/bootstrap/). The [route reports](../../wiki/development/bootstrap/) record measured results.

The gate inspects tracked and untracked non-ignored files in a checkout,
or the files present in a source archive. Empty owner directories left by a
move are ignored. `sh tests/bootstrap/interpreted/chain-hygiene.sh` exercises
both forms and checks that a new implementation can coexist with the tested
routes.

`mbx xtask source-closure MANIFEST OUTPUT` checks source members, in the order
the manifest gives, and concatenates them. `GammaSourceClosureV1` selects
`.gamma` members for the Delta compiler and its runtime support; `DeltaSourceClosureV1` selects `.delta` members for the Epsilon
evaluator; `EpsilonSourceClosureV1` selects `.epsilon` members for Omega D. All use
the same rows: identity, length, digest and canonical relative path. The
manifest's directory must list every source file in it: a missing, extra,
wrong-language, stale or symlinked member is rejected before the output is
replaced. `--prefix ENTRY` puts one non-member entry file, a marked entry or
a gate's diagnostic header, before the packed members. It must be a regular file with the manifest's source suffix; a wrong
language, symlink, non-regular path or forbidden bytes are rejected first. Walking the directory only checks
membership, never choosing or ordering inputs.

`paths.sh` exports the canonical path of each chosen directory. It may name
future compiler artifacts before they exist; the layout check does not treat
them as present. The [proof test helper](../../tests/bootstrap/proofs/sources_env.sh)
owns the paths and identity checks for the optional proof experiments.
Shell scripts only invoke things and can be replaced. Source-closure packing,
the Alpha Windows listing forge and Gamma evaluator runs are xtask commands.
None of them may parse an accepted language, lower code, invent proof
premises or decide admission.

The subdirectories hold sourceable scripts that write artifacts, or explicit
artifact build commands. Tests in `tests/` use them; canonical
artifacts stay in their language's directory.

## Retention and deletion

| Child/files | Present consumer | Deletion condition |
| --- | --- | --- |
| `paths.sh` | Alpha, Beta, Gamma, Delta, Epsilon, Omega, and topology gates that share exact owner paths | Absorb the remaining locators into a single cheaper canonical invocation mechanism, then delete this file and update every consumer atomically. |
| `check-chain-hygiene.sh` | Checks language ownership, closed artifact identities and omission of the Rust producer from declared routes. | Replace it when another gate verifies the same inventories, identities and dependencies. |
| `alpha/` | Alpha seed selection and tape stamping used by current tests and tools. | Delete only when every caller has an equally direct canonical invocation. |
| `beta/` | Trusted Beta compiler materialization with the bound-identity check, and disposable program builds. | Delete only when every caller has an equally direct canonical invocation. |
| `gamma/evaluator_env.sh` | Selected Beta-authored functional Gamma evaluator materialization. | Delete only when every caller has an equally direct canonical invocation. |
| `delta/compiler_env.sh` | Bound identity and canonical closure materialization for the Gamma-authored Delta compiler, plus the bound staged-compiler development driver entry. | Delete only when every caller has an equally direct canonical invocation. |
| `epsilon/evaluator_env.sh` | Bound identity and canonical closure materialization for the Delta-authored Epsilon evaluator. | Delete only when every caller has an equally direct canonical invocation. |
| `omega/compiler_env.sh` | Bound identity and canonical closure materialization for the Epsilon-written Omega compiler D. | Delete only when every caller has an equally direct canonical invocation. |
| `mbx xtask source-closure` | Byte-exact assembly of the Gamma-written Delta compiler, Delta-written Epsilon evaluator, and Epsilon-written Omega compiler source closures. | Delete only when the selected lower compilers accept the same canonical member closures directly. |

The retired `verify-lattice.sh`, `test-paths.sh`, old bootstrap-role
wrapper, future-artifact locators, root compiler cache and receipt profiles
checked nothing of their own. They remain in Git history.
