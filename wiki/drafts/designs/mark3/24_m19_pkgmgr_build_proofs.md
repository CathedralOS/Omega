# M19 Engineering Blueprint — Package Manager (`omega_package_manager`), Build Ecosystem & Advanced Proofs

**Governing Specs:** All 8 `packages/*.md`, remaining 18 `build/*.md`, plus `proofs/{quotients,classicality,kernel_metatheory}.md` and `terminal-psi/{product,structural_predicates}.md`.

## 1. Module Placement (`source/` Mirror Layout)
- **NEW package `source/subsystems/package-manager/` (`omega_package_manager`):**
  - `build.omg`, `package_key.omg` (SHA-256 `PackageKeyIdentity` + 6 lineage families matching `compiler_request.md` test vectors), `lockfile.omg` (v4 LF lockfile parser/validator, stale-input check, control-state exclusion, assumed-binding reject), `graph.omg` (requester-local graph, diamond dedup, conflict/cycle rejection, staged binding ceiling attenuation), `security.omg` (admitted transports, traversal/gitlink/Windows `.bat` rejection), `review.omg` (14-service critical catalog, audit projection, review transaction `pending -> accept|reject`).
- **Build Ecosystem (`source/application/cli.omg` + `source/subsystems/compiler/psi-to-native/`):**
  - Requirement-based test groups & `omega build --compare-tests` (Native vs Psi agreement).
  - Component publication cohort & monotonic attenuation; linear W^X executable installation state machine; macOS GUI `.app/Contents/Info.plist` + `CS_CodeDirectory` identifier matching.
  - Program launch delegation, two-axis 16-bit `PhysicalAuthorityClass` containment, `Network` + 5 child services, `scoped_execution` (`RequiredOutput`, `artifact_only`), `configuration` (`index_expansion_terms`, 64 KiB ELF `PT_LOAD`, `PT_INTERP`), OCREQ v1 / OCOUT framing, `optimizations` empty-default + `--disable-optimization` rollback, `behavior_exclusions` (pre-opt invariant!), `boundary_shapes`.
- **Advanced Proofs & Terminal Psi (`source/subsystems/compiler/{foundation,source-to-psi}/` + `source/subsystems/interpreter/psi_wire.omg`):**
  - Quotients (`data Q = C % rel requires rel satisfies MereEquivalence<C, rel> as Impl;`, opacity, `Quotient::lift`/`define`, `DecidesEquivalence`).
  - Exhaustive `ProofRuleFoundation` classicality audit (zero `Classical` rules, provisional tags `28..32` under marker `9`) + scoped constructive contradiction elimination.
  - Kernel metatheory (prefix-checked signature, budgeted conversion `StepCeiling -> Incomplete`, strict positivity, stored-syntax assumption closure).
  - `psi-execution-admission` (`TrustedArtifact` / `UntrustedArtifact` / `Inspection`), pre-opt history retention, and `structural_predicates` canonical `Equatable` expansion.

## 2. Test Plan (`source/application/m19_test.omg`, 12 Positive/Negative Twin Groups)
- **G1–G4:** `PackageKeyIdentity` SHA-256 vectors, v4 lockfile & stale-input/control-state checks, dep graph/staged reach/carried-type boundaries, resolver security & review transaction.
- **G5–G9:** Test groups & Native/Psi comparison, component/W^X/macOS GUI bundle, program launch/permissions/platform services, scoped execution/config/OCREQ, behavior exclusions/opt rollback/boundary shapes.
- **G10–G12:** Quotients, classicality audit & kernel metatheory, Psi execution admission/pre-opt history/structural predicates.

## 3. Stack & Performance Budget
- **0 bytes** added to `CfgStates`; <= 32 B scalar counters in `CheckState`.
- Leaf-frame allocation for `LockState`, `DepGraph`, `ReviewTxn`, `TestGroupTable` inside `m19_test.omg`.
- O(1) `dirty` skip flags on all new tables so Layers 1–8 pay 0 ns overhead.
