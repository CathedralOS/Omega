# Test Infrastructure & Independent Verification Architecture (`TEST_INFRA.md`)

- **Track:** E2E Testing & Independent Verification (Responsibility 8 / Feature F13)
- **Goal:** Zero Silent Fact Loss — Compiler-wide semantic evidence preservation
- **Authoritative Sources:** `/home/antigravity/CathedralOS/Omega/.agents/teamwork/ORIGINAL_REQUEST.md`, `/home/antigravity/CathedralOS/Omega/.agents/teamwork/PROJECT.md`, and `wiki/spec/`
- **Crate / Binary Target:** `mbx test -p compiler --test fact_transport < /dev/null` (plus independent verifier unit tests in `mbx test -p published-object-verification < /dev/null` and feature-gated `aegraph` correspondence checks in `mbx test -p selected-instructions-to-selected-instructions --features dag-bytes --lib aegraph::byte_replay::correspondence < /dev/null`)
- **Zero New Cargo Crates:** Strictly respects `tools/ratchets/workspace_crate_count.txt` (`<= 175`).

---

## 1. Design Principles (Opaque-Box, Requirement-Driven, Honest Denominators)

1. **Requirement-Driven & Opaque-Box:** Every test case and assertion is derived strictly from `ORIGINAL_REQUEST.md` and `wiki/spec/` (`product.md`, `fact_validity.md`, `integer_proof_evidence.md`, `loans.md`, `ownership.md`, `structural_access.md`, `control_flow.md`, `calls_and_outcomes.md`, `optimizations.md`, `command_line.md`, `testing.md`, `contracts.md`, `concurrency.md`, `native_borrows.md`). Independent verifiers NEVER call a compiler producer to generate their expected answers.
2. **Four Non-Negotiable Firewalls Verified Mechanically:**
   - **Firewall A:** No verdict carry across `Stage 06 -> Psi opt -> Stage 06 recheck`; empty optimization selection is literal identity (`PSIOEXE\0`).
   - **Firewall B:** Standalone `.psi` (`PSITERM\0` + `PSIOEVD\0`) grants zero trust without receiving-host `AuthorizedTerminalArtifact`; untrusted `ContainedPsi` is refused by native lowering and contained in the interpreter.
   - **Firewall C:** Target-neutral semantic evidence stays separate from target-specific derivations and non-TCB advisory tooling (`fact_rediscovery.md`).
   - **Firewall D:** Zero new Cargo crates (`<= 175`), zero dense-ID `HashMap`/`BTreeMap`/`*Set` in product Rust (`dense_id_maps = 0`), zero `*cache*`/`*memo*` (`cache_state = 0`), zero `#[ignore]` or `#[allow(warnings)]`, strict `mbx xtask check-boundary` DAG compliance (never linking private `*/issuer` crates), and zero default-build overhead (`retain_native_stage_inputs = !validators.is_empty()`).
3. **Dual-Mode Progressive Testability (No `#[ignore]`, No Weakened Assertions):**
   - **Default Mode (`mbx test -p compiler --test fact_transport < /dev/null`):**
     - **Unconditionally enforces** all invariants required on current `main`: Stage 06 soundness positive/negative twins, `PSIOEVD\0` tamper/truncate/duplicate/transplant/dormant-seal refusal, standalone untrusted `.psi` native refusal & contained interpretation, `PSIOEXE\0` empty-opt identity refusal, `AcceptedObligationFact` tamper/duplicate/identity checks, `ProvedValueRanges` exact-vs-wrapping & join soundness, `published-objects` `ReplayUnavailable` fail-closed & zero-substitution checks, native-vs-Psi execution parity, and default-vs-audited byte-identical outputs.
     - **Explicitly measures & reports live denominators** for target end-state transport closure items still in flight across M1–M6 (`supported`, `unsupported`, `unresolved`, `inapplicable`, `unexplained_loss`, `avoidable_rediscovery`, `invalidated_reused`, `silent_substitution`) — NEVER hiding gaps or counting skips as passes.
   - **Strict End-State Mode (`OMEGA_FACT_TRANSPORT_STRICT=1 mbx test -p compiler --test fact_transport < /dev/null`):**
     - Used by Final Milestone **M7** (and incrementally as M1–M6 land).
     - Enforces **100% end-state closure**: `unexplained_loss == 0`, `unresolved == 0`, `unsupported == 0` (for all qualified closure targets), `silent_substitution == 0`, `invalidated_reused == 0`, 0 unexplained absent exact-operation tokens (`#14987` / `#15187`), 0 unvalidated entry-range regions (`OMEGA_DAG_REQUIRE_IDENTITY=1`), and 100% Rust/Omega self-host seal parity (`M6`).

---

## 2. Exact Runner Commands

```bash
# 1. Full 4-Tier E2E & Mutation Suite (Default Baseline + Honest Denominator Mode)
mbx test -p compiler --test fact_transport -- --nocapture < /dev/null

# 2. Tier-Scoped Execution
mbx test -p compiler --test fact_transport tier1_ < /dev/null
mbx test -p compiler --test fact_transport tier2_ < /dev/null
mbx test -p compiler --test fact_transport tier3_ < /dev/null
mbx test -p compiler --test fact_transport mut_ < /dev/null
mbx test -p compiler --test fact_transport tier4_ -- --nocapture < /dev/null

# 3. Strict Final Milestone Mode (M7 Gate — requires 0 unexplained losses, 0 unresolved/unsupported escapes)
OMEGA_FACT_TRANSPORT_STRICT=1 mbx test -p compiler --test fact_transport -- --nocapture < /dev/null

# 4. Independent Published-Objects Fact-Transport Verifier Unit & Mutation Tests
mbx test -p published-object-verification fact_transport < /dev/null

# 5. Feature-Gated aegraph Correspondence Regression Gate (#14762 & #14987)
mbx test -p selected-instructions-to-selected-instructions --features dag-bytes --lib \
  aegraph::byte_replay::correspondence < /dev/null

# 6. Rust vs Omega Self-Host Parity (when Stage 1/2 Omega compiler binary is available)
OMEGA_SELF_HOST_BIN=/path/to/omega-selfhost \
  mbx test -p compiler --test fact_transport tier4_rust_vs_omega_self_host -- --nocapture < /dev/null

# 7. Mechanical Hygiene, Clippy & Boundary Gates
mbx clippy -p compiler -p published-object-verification --all-targets -- -D warnings < /dev/null
mbx xtask check-boundary < /dev/null
mbx xtask fmt --check --base origin/main < /dev/null
mbx xtask check-rules --base origin/main --title "<lane>: <subject>" --body-file <path> < /dev/null
```

---

## 3. Code & Fixture Layout

```text
source-rust/subsystems/compiler/
├── psi-to-native/verification/published-objects/
│   ├── Cargo.toml                           # Adds existing `operation-evidence` & `selected-instructions` (0 new crates)
│   └── src/
│       ├── verify_published_objects.rs      # Extracts retained inputs via allowlisted calls; exposes `verify_retained_fact_transport`
│       └── fact_transport.rs                # Independent Stage 00->04->06 verifier + honest denominator report (zero dense-ID maps)
└── tests/
    ├── fact_transport/
    │   ├── main.rs                          # Cargo auto-discovered `--test fact_transport` entry
    │   ├── harness.rs                       # Opaque-box compile, PSIART/PSIOEVD tamper helpers, Psi/native runner, denominator reporter, M8 telemetry
    │   ├── tier1_core_invariants.rs         # Tier 1: core positive/negative twins across F1..F14
    │   ├── tier2_boundary_corners.rs        # Tier 2: boundary & corner cases (mixed signedness, IEEE float, RuntimeIndex, joins, windows, PSIOEXE)
    │   ├── tier3_mutations_and_combos.rs    # Tier 3: MUT-1..MUT-6 + pairwise cross-boundary combinations + #14762/#14987
    │   └── tier4_corpus_and_telemetry.rs    # Tier 4: floor/generics_heavy/codegen_heavy, M8 zero-default-overhead telemetry, Rust/Omega parity
    └── fixtures/fact_transport/
        ├── tier1/                           # .omg positive/negative twins for Tier 1
        ├── tier2/                           # .omg corner-case fixtures for Tier 2
        └── tier3/                           # .omg cross-boundary & mutation fixtures (#14762, #14987, entry bounds, field invalidation, windows)
```

*(Note: Reading `.omg`/`.psi`/`.txt` fixtures via `include_str!`/`fs::read_to_string` is explicitly exempt from `tools/ratchets/source_text_reads.txt`, which only triggers on `.rs`/`.toml` literals.)*

---

## 4. Feature-to-Tier & Mutation Coverage Matrix (`F1`–`F14` × `MUT-1`–`MUT-6`)

| Feature (`PROJECT.md`) | Tier 1 (Core Twins) | Tier 2 (Boundary/Corner) | Tier 3 (Mutations & Cross-Boundary) | Tier 4 (Corpus & Telemetry) | Primary Mutation Categories |
|---|---|---|---|---|---|
| **F1** Shared Fact Identity & Disposition Contract | Identity canonicalization, disposition accounting schema | `AcceptedObligationOwner` (`Operation`/`Edge`/`Terminator`) separation | `MUT-1` drop, `MUT-2` tamper/duplicate/foreign identity | Corpus denominator completeness | `MUT-1`, `MUT-2`, `MUT-6` |
| **F2** Opt-In Stage-Boundary Accounting Hook | `StageValidatorRequest` opt-in vs default empty, `Inapplicable`/`Unavailable`, `ReplayUnavailable` | `ROSTER`-length-agnostic check, Wasm/Psi/Runtime inapplicability | Default-vs-audited parity + `published-objects` audit on dropped/widened ranges | `M8` zero-default-overhead & byte-identical output | `MUT-1`, `MUT-4` |
| **F3** Compiler-Wide Inventory & **F4** Dashboard | Canonical structured report schema (`supported`/`unsupported`/`unresolved`/`inapplicable`) | Zero-count and non-zero-gap denominator accounting | All 6 mutation counters verified non-zero on injection | Full corpus summary across `floor`, `generics_heavy`, `codegen_heavy` | `MUT-1`–`MUT-6` |
| **F5** Source Checker Fact Preservation | Arithmetic, relational, ownership/field, borrow/window, contract forwarding twins | Mixed `i64`/`u64`, IEEE `f64` `+0.0/-0.0/NaN`, `RuntimeIndex` prefix, `StructuralCase`, `DataDomain`, joins/loops | Post-write stale reuse, mutating-call clobber, broken window, arm-to-join widening, both-direction field invalidation | `generics_heavy` & `codegen_heavy` Stage 06 seal counts + `CompileWorkCounters` | `MUT-3`, `MUT-4`, `MUT-5` |
| **F6** Psi Publication & `PSIOEVD\0` Transport | `PSIART\0\0` v4 `PSIOEVD\0` roundtrip, `AuthorizedTerminalArtifact`, `ContainedPsi` refusal | `PSIOEXE\0` empty-opt literal identity (`input != output` refusal), `PsiLoadLimits` | Bit-flip, truncation, strip (`ArtifactMismatch`), duplicate seal, cross-module transplant, dormant-machine seal tamper | Real `floor`/`generics_heavy`/`codegen_heavy` `.psi` tamper tests | `MUT-1`, `MUT-6` |
| **F7** PSISYNC Synchronization Alignment | Explicit `SynchronizationEffect` family denominator tracking | Strict `May` vs `Must` modality boundary (`crashes?` / `reaches`) | `MUT-4` `May`→`Must` widening rejection | Corpus sync-effect denominator visibility | `MUT-4`, `MUT-6` |
| **F8** Native Lowering Seal Projection & **F9** Entry-Bound Provenance (`1,810`) | `ProvedValueRanges` entry `requires` & `parameter_order`, `SealedIndexOrder` extraction | `u64::MAX`, `i64::MIN`, non-`u64<u64` seal projection denominator | Native 00→04→06 range/seal preservation & synthetic drop/widen rejection in `published-objects` | `codegen_heavy` entry-range & `SealedIndexOrder` corpus check | `MUT-1`, `MUT-2`, `MUT-4` |
| **F10** Many-to-One Realization (`#14987`) & **F11** Proof-Preserving Opt (`21,980` tokens, `#14762`) | Exact vs wrapping arithmetic separation (`+`/`-` vs `+%`/`-%`) | `ValueRange::sub_exact` vs `sub_wrapping` overflow/wrap boundary | `#14762` same-cost constants (`0` vs `1`), `#14987` duplicate-def exact adds & `x - 1023` exact subtraction token accounting | `dag-bytes` correspondence regression gate & `codegen_heavy` exact-token audit | `MUT-1`, `MUT-2`, `MUT-3` |
| **F12** Omega Self-Hosting Parity | Rust/Omega `.psi` wire compatibility schema | `PSIOEVD\0` header offset & seal count verification | Cross-inspection tamper control (`evidence-identity`, `evidence-count`) | `tier4_rust_vs_omega_self_host_differential` (live denominator default; 100% strict) | `MUT-1`, `MUT-6` |
| **F13** Independent Verification & **F14** Qualification (`M8`) | Positive/negative twin harness, Psi vs native execution parity | Independent verifier fails closed on missing originals | Pairwise end-to-end compile → tamper/mutate → audit → run | `M8` wall time, `VmHWM` peak RSS, `.psi`/native bytes, `CompileWorkCounters` | `MUT-1`–`MUT-6` |

---

## 5. Honest Denominator & `M8` Telemetry Format

Every accounting and corpus test emits deterministic, machine-parseable lines matching `PROJECT.md § Interface Contracts #2`:

```text
[fact-transport-report] impl=rust boundary=<stage_boundary> workload=<name> supported=<N> unsupported=<N> unresolved=<N> inapplicable=<N> facts_in=<N> preserved=<N> translated=<N> invalidated=<N> discharged=<N> provenance=<N> unexplained_loss=<N> avoidable_rediscovery=<N> invalidated_reused=<N> silent_substitution=<N>
[fact-transport-telemetry] workload=<name> mode=<default|audited> wall_ms=<N> peak_rss_kib=<N> psi_bytes=<N> native_bytes=<N> seal_count=<N> kernel_verifications=<N> join_prepares=<N> compile_time_judgments=<N> byte_identical=<true|false>
```

Rules:
- `supported + unsupported + unresolved + inapplicable` ALWAYS sums to total evaluated items (no hidden denominator drops).
- In default mode: `silent_substitution == 0`, `invalidated_reused == 0`, and all `MUT-1`..`MUT-6` baseline injections MUST be detected (`undetected_mutations == 0`).
- In `OMEGA_FACT_TRANSPORT_STRICT=1` mode: additionally asserts `unexplained_loss == 0`, `unresolved == 0`, and `unsupported == 0` on all qualified end-state targets.

---

## 6. Six Mutation Categories (`MUT-1`–`MUT-6`) Specification

| Category | Injected Faults Tested | Independent Oracle / Rejection Assertion |
|---|---|---|
| **`MUT-1` Dropped Facts / Obligations / Seals** | Strip `PSIOEVD\0` from `PSIART\0\0` v4; clear `ProvedValueRanges` / `SealedIndexOrder` before `published-objects` audit; omit `RetainedStageInputs`; omit required premise in source twin | `AuthorizedTerminalArtifact::require_artifact` -> `ArtifactMismatch`; `published-objects` -> `UnexplainedLoss` / `ReplayUnavailable`; Stage 06 -> refusal |
| **`MUT-2` Incorrect / Silent Substitutions** | Tamper `AcceptedObligationFact` (`proposition`, `owner` `Operation`↔`Edge`↔`Terminator`, `machine`, `obligation`); duplicate owner; swap `ExactSubtract`→`WrappingAdd` (`#14987`); same-cost `Const(0)`↔`Const(1)` (`#14762`); swap `sub_exact`↔`sub_wrapping` | `has_canonical_identity() == false`; `attach_accepted_obligation_facts` -> `InvalidFactIdentity` / `DuplicateOwner` / `TerminalIdentityMismatch`; `published-objects` -> `SilentSubstitution`; native/Psi execution catches wrong constant |
| **`MUT-3` Stale Facts** | Reuse `p.first == 10` after `p.first = v`; reuse `b.value <= 10` after mutating call `clobber(@mutable b.value)`; restore moved `p.left` into wrong field `p.right`; execute native + Psi on mutating write/call programs | Stage 06 rejects all 3 stale negative twins; native & Psi execution agree on post-mutation value (proving no stale constant fold) |
| **`MUT-4` Invalid Scope Widening** | Hoist branch-arm `n > 0` across acyclic join (`after_join_bad`); cyclic non-decreasing recursion (`count_bad`); widen/narrow `MachineValueRanges` past `MachineContract::requires` in `published-objects`; replace `ValueRange::union` with `intersect` at join; widen `May` (`crashes?`) to omitted/pure | Stage 06 rejects widening source twins; `published-objects` rejects mismatched entry `ProvedValueRanges`; `ValueRange::union` vs `intersect` invariant enforced |
| **`MUT-5` Incorrect Field / Prefix Invalidation (Both Directions)** | **Unsound under-invalidation:** `t.cells[index] = val` retaining `t.cells[0] == 5`; `p.first = v` retaining `p.first == 10`. **Silent over-invalidation:** `t.cells[index] = val` preserving disjoint `t.tag == 7`; `p.first = v` preserving disjoint `p.second == 20`; `b.value = next` preserving captured SSA `snapshot` | Stage 06 rejects both under-invalidation twins AND accepts all 3 disjoint/snapshot preservation twins with native/Psi execution parity |
| **`MUT-6` Lost Obligations & Tampered Seals / Trust** | Bit-flip `PSIOEVD\0` seal fingerprint/payload; truncate `PSIOEVD\0`; duplicate seal; transplant `PSIOEVD\0` across modules (raw & patched fingerprint); tamper dormant unselected machine seal; pass `Program::ContainedPsi` to `CompileRequest::Native`; `authorize_terminal_artifact(_, None)`; forge empty `PSIOEXE\0` with `input != output` | `CanonicalTerminalArtifact::from_bytes` rejects (`MalformedMathematicalProofEvidence` / `UnexpectedEnd` / `DuplicateSeal` / `InvalidPublication` / `UnownedSeal` / `SealMismatch`); `project_for_machines` rejects dormant tamper; native refuses `ContainedPsi` (`ProducerAuthorizationRequired`); `PSIOEXE\0` refuses (`IdentityStageChangedProduct`) |
