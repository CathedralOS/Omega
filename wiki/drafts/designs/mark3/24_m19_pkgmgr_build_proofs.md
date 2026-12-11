# M19 Engineering Blueprint — Package Manager (`omega_package_manager`), Build Ecosystem & Advanced Proofs

**Governing Specs:** All 8 `packages/*.md`, remaining 18 `build/*.md`, `proofs/{quotients,classicality,kernel_metatheory}.md`, `terminal-psi/{product,structural_predicates}.md`.

## 1. Module Placement (`source/` Mirror Layout)
- **New package `source/subsystems/package-manager/` (`omega_package_manager`):**
  - `build.omg`, `package_key.omg` (SHA-256 `PackageKeyIdentity`, 6 lineage families matching `compiler_request.md`), `lockfile.omg` (v4 LF parser/validator, stale-input check, control-state exclusion, assumed-binding refusal), `graph.omg` (requester-local graph, diamond dedup, conflict/cycle refusal, staged attenuation), `security.omg` (admitted transports; reject traversal, gitlinks, Windows `.bat`), `review.omg` (14-service critical catalog, audit view, `pending -> accept|reject` transaction).
- **Build Ecosystem (`source/application/cli.omg` + `source/subsystems/compiler/psi-to-native/`):**
  - Requirement test groups and `omega build --compare-tests` (native/Psi agreement).
  - Component cohorts with monotonic attenuation; linear W^X executable install; macOS GUI `.app/Contents/Info.plist` + `CS_CodeDirectory` ID matching.
  - Launch delegation, 16-bit `PhysicalAuthorityClass` containment, `Network` + 5 child services, `scoped_execution` (`RequiredOutput`, `artifact_only`), `configuration` (`index_expansion_terms`, 64 KiB ELF `PT_LOAD`, `PT_INTERP`), OCREQ v1 / OCOUT framing, empty-default `optimizations` with `--disable-optimization` rollback, pre-opt `behavior_exclusions`, `boundary_shapes`.
- **Advanced Proofs & Terminal Psi (`source/subsystems/compiler/{foundation,source-to-psi}/` + `source/subsystems/interpreter/psi_wire.omg`):**
  - Quotients (`data QuotientType = Carrier % relation requires relation satisfies MereEquivalence<Carrier, relation> as Impl;`), opacity, `Quotient::lift`/`define`, `DecidesEquivalence`.
  - `ProofRuleFoundation` classicality audit (zero `Classical` rules; provisional tags `28..32`, marker `9`) and scoped constructive contradiction elimination.
  - Kernel metatheory: prefix-checked signatures, budgeted conversion (`StepCeiling -> Incomplete`), strict positivity, stored-syntax assumption closure.
  - `psi-execution-admission` (`TrustedArtifact` / `UntrustedArtifact` / `Inspection`), pre-opt history, and `structural_predicates` canonical `Equatable` expansion.

## 2. Test Plan (`source/application/m19_test.omg`, 12 Positive/Negative Twin Groups)
- **G1–G4:** `PackageKeyIdentity` SHA-256 vectors, v4 lockfile checks, dep graph / staged reach / carried-type boundaries, resolver security, review transactions.
- **G5–G9:** Test groups / native-Psi compare, component / W^X / macOS GUI, launch / permissions / services, scoped execution / config / OCREQ, behavior exclusions / opt rollback / boundary shapes.
- **G10–G12:** Quotients, classicality / kernel metatheory, Psi admission / pre-opt history / structural predicates.

## 3. Stack & Performance Budget
- Add **0 bytes** to `CfgStates`; <= 32 B scalar counters in `CheckState`.
- Leaf-allocate `LockState`, `DepGraph`, `ReviewTxn`, `TestGroupTable` in `m19_test.omg`.
- Gate new tables with O(1) `dirty` skip flags so Layers 1–8 pay 0 ns overhead.
