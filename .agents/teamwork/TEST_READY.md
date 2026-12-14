# E2E Testing & Independent Verification Suite Ready (`TEST_READY.md`)

- **Track:** E2E Testing & Independent Verification (Feature F13 / Responsibility 8)
- **Status:** **READY & LANDED ON `main`**
- **PR:** `#15546` — https://github.com/CathedralOS/Omega/pull/15546
- **PR Title:** `compiler: add independent fact-transport verifier and 4-tier E2E mutation suite`
- **Squash-Merge Commit SHA on `main`:** `75d82a66396d04072a93c86e9c54d94697290928`
- **Rebased Base SHA:** `c4b9bc2d8f1eea4f47c4978b444cbca9203ec460`
- **Required CI Check (`admission`):** **PASS** (`19s`, run `49102576651`)
- **5-Verifier Gate Verdict:** **5/5 UNANIMOUS PASS** (Iteration 3 — Forensic Auditor `CLEAN`, Primary Reviewer `APPROVE`, Secondary Reviewer `APPROVE`, Challenger 1 `PASS`, Challenger 2 `PASS`)
- **Worktree:** `worker-1` cleanly released back to idle pool at `origin/main`
- **Zero New Cargo Crates:** Verified (`workspace_crate_count <= 175`, `0` dense-ID maps/`*cache*`/`*memo*` in `published-objects/src/`, `0` `#[ignore]`/`#[allow(...)]`, `0` `.is_err(` in `tests/fact_transport/`)

---

## 1. Exact Runner Commands

```bash
# 1. Independent Published-Objects Fact-Transport Verifier Unit & Mutation Suite (20 tests: 15 fact_transport + 5 existing)
mbx test -p published-object-verification -- --nocapture < /dev/null
mbx test -p published-object-verification fact_transport -- --nocapture < /dev/null

# 2. Full 4-Tier E2E & 6-Category Mutation Suite (94 tests — Default Honest-Denominator Baseline Mode)
mbx test -p compiler --test fact_transport -- --nocapture < /dev/null

# 3. Tier & Mutation Category Filters
mbx test -p compiler --test fact_transport tier1_ -- --nocapture < /dev/null
mbx test -p compiler --test fact_transport tier2_ -- --nocapture < /dev/null
mbx test -p compiler --test fact_transport tier3_ -- --nocapture < /dev/null
mbx test -p compiler --test fact_transport mut_ -- --nocapture < /dev/null
mbx test -p compiler --test fact_transport tier4_ -- --nocapture < /dev/null

# 4. Strict End-State Mode (M7 Final Gate — requires 0 unexplained_loss, 0 unresolved, 0 unsupported across all closure gates)
OMEGA_FACT_TRANSPORT_STRICT=1 mbx test -p compiler --test fact_transport -- --nocapture < /dev/null

# 5. Rust vs Omega Self-Host Differential Control (strict 100% seal parity)
OMEGA_FACT_TRANSPORT_STRICT=1 OMEGA_SELF_HOST_BIN=/path/to/omega \
  mbx test -p compiler --test fact_transport tier4_rust_vs_omega_self_host -- --nocapture < /dev/null

# 6. Feature-Gated aegraph Correspondence Regression Gate (#14762 & #14987)
mbx test -p selected-instructions-to-selected-instructions --features dag-bytes --lib \
  aegraph::byte_replay::correspondence < /dev/null

# 7. Hygiene & Boundary Gates
mbx clippy -p compiler -p published-object-verification --all-targets -- -D warnings < /dev/null
mbx xtask check-boundary < /dev/null
mbx xtask fmt --check --base origin/main < /dev/null
mbx xtask check-rules --base origin/main < /dev/null
```

---

## 2. Landed Test Counts Breakdown (114 Tests Total, 0 Ignored, 42 `.omg` Fixtures)

| Scope / Filter | Passed | Failed | Ignored | Coverage Summary |
|---|---:|---:|---:|---|
| `published-object-verification` (`fact_transport`) | **15** | 0 | 0 | Stage 00→02→04→06 `ProvedValueRanges` (drop/widen/over-narrow/fabricated), `ValueOrder` (drop/widen/strengthen/`EMPTY`/fabricated), `SealedIndexOrder` (1-to-1 coexisting forged/duplicate + Stage 00 `PSIOEVD\0` cross-check), all 7 `ExactArithmeticKind` ops (`BackedNonExactFact` operator/operand enforcement, `match_negative_constant_immediate_flip` immediate & negation verification, arbitrary/immediate/non-commutative substitution rejection, zero-digest rejection), `SelectedInstructionProvenance.obligations`, mathematical `denominators_conserved()`, `ReplayUnavailable` fail-closed |
| `published-object-verification` (existing tests) | **5** | 0 | 0 | Total `published-object-verification`: **20/20** |
| E2E Tier 1 (`tier1_`) | **28** | 0 | 0 | Core positive/negative `DiagnosticStage::Checking` twins across F1–F14, `ProvedValueRanges`, ownership/borrows/windows, `PSIART\0\0` v4 / `PSIOEVD\0`, `AuthorizedTerminalArtifact` vs `ContainedPsi`, `StageValidatorRequest` opt-in & `StageValidator::ROSTER.len()` agnosticism |
| E2E Tier 2 (`tier2_`) | **26** | 0 | 0 | Mixed `i64`/`u64`, IEEE `f64` `+0.0/-0.0/NaN` raw identity vs `==`, `RuntimeIndex` prefix vs disjoint sibling, `StructuralCase` bidirectional minimal twin, `DataDomain` invariant & move-out window, joins & ranked loops (`terminates by`), `May`/`Must` crash boundary, `PSIOEXE\0` empty-opt literal identity, `PsiLoadLimits`, `ValueRange`/`ValueOrder` extremes & exact vs wrapping, `AcceptedObligationOwner` |
| E2E Tier 3 `MUT-1` (`mut_1_`) | **5** | 0 | 0 | Dropped `PSIOEVD\0` (`ArtifactMismatch`), dropped `ProvedValueRanges`, dropped `SealedIndexOrder`, missing `RetainedStageInputs` (`ReplayUnavailable`), dropped source premise |
| E2E Tier 3 `MUT-2` (`mut_2_`) | **6** | 0 | 0 | Tampered `AcceptedObligationFact`, `attach_accepted_obligation_facts` errors, `#14762` same-cost constants parity, `#14987` duplicate exact defs parity, exact-vs-wrapping divergence, swapped non-commutative `ExactSubtract` |
| E2E Tier 3 `MUT-3` (`mut_3_`) | **4** | 0 | 0 | Post-write stale claim, mutating-call clobber, broken restore window, native/Psi execution parity on mutating fields & calls |
| E2E Tier 3 `MUT-4` (`mut_4_`) | **5** | 0 | 0 | Branch-arm-to-join widening, non-decreasing loop cut, `ProvedValueRanges` entry widening, `ValueRange::union` vs `intersect`, `May`→`Must` crash widening |
| E2E Tier 3 `MUT-5` (`mut_5_`) | **4** | 0 | 0 | Both directions: Direction A unsound under-invalidation (`RuntimeIndex` + overlapping field) AND Direction B silent over-invalidation (disjoint sibling/field/SSA snapshot preservation) + shared mutable alias |
| E2E Tier 3 `MUT-6` (`mut_6_`) | **7** | 0 | 0 | Bit-flip `PSIOEVD\0` fingerprint/payload, truncate `PSIOEVD\0`/tail, duplicate seal, cross-module transplant (raw & patched fp), dormant unselected machine seal tamper, `ContainedPsi`/untrusted native refusal, forged empty `PSIOEXE\0` — all asserting exact error variants (`0` `.is_err(`) |
| E2E Tier 3 Combos (`tier3_combo_` + `tier3_live_`) | **3** | 0 | 0 | Live populated `RetainedStageInputs` audit via `verify_retained_fact_transport` + `verify_retained_target_operations` + `verify_retained_fixed_frame` on `combined_boundaries`, `duplicate_exact_defs`, `same_cost_constants` + mismatched-archive fail-closed check + 6-category `MUT-1`..`MUT-6` live probe matrix |
| E2E Tier 4 (`tier4_`) | **6** | 0 | 0 | Real corpus workloads (`floor`, `generics_heavy`, `codegen_heavy`) `PSIOEVD\0` seals & tamper refusal, isolated single-threaded child `M8` telemetry & default-vs-audited byte-identity, live native fact-transport closure gate (`duplicate_exact_defs` + `generics_heavy` + `FactTransportAccounting`), Rust vs Omega self-host differential (`--emit-psi` + `psi inspect --artifact`, verified 10/10 strict Rust-vs-Rust control) |
| **Total `compiler --test fact_transport`** | **94** | **0** | **0** | `tier1_` (28) + `tier2_` (26) + `tier3_` (34, of which `mut_` = 32) + `tier4_` (6) |
| **Grand Total (Published-Objects + Compiler E2E)** | **114** | **0** | **0** | **42 `.omg` fixtures**, **0 `#[ignore]`** |

---

## 3. Live Post-Rebase Baseline Denominators & `M8` Telemetry (Verified on `12f77a5c` / `main` `75d82a66`)

```text
[fact-transport-report] impl=rust boundary=stage_validator_roster workload=FactTransportAccounting supported=0 unsupported=1 unresolved=0 inapplicable=0 facts_in=1 preserved=0 translated=0 invalidated=0 discharged=0 provenance=0 unexplained_loss=0 avoidable_rediscovery=0 invalidated_reused=0 silent_substitution=0
[fact-transport-report] impl=rust boundary=mutation_suite_mut1_to_mut6 workload=six_category_mutation_matrix supported=6 unsupported=0 unresolved=0 inapplicable=0 facts_in=6 preserved=6 translated=0 invalidated=0 discharged=0 provenance=0 unexplained_loss=0 avoidable_rediscovery=0 invalidated_reused=0 silent_substitution=0
[fact-transport-report] impl=rust boundary=end_to_end_combo workload=combined_boundaries supported=49 unsupported=0 unresolved=31 inapplicable=0 facts_in=80 preserved=38 translated=0 invalidated=0 discharged=0 provenance=11 unexplained_loss=0 avoidable_rediscovery=0 invalidated_reused=0 silent_substitution=0
[fact-transport-report] impl=rust boundary=stage00_to_stage06_live_retained_body workload=duplicate_exact_defs supported=38 unsupported=0 unresolved=8 inapplicable=0 facts_in=46 preserved=29 translated=0 invalidated=0 discharged=0 provenance=9 unexplained_loss=0 avoidable_rediscovery=0 invalidated_reused=0 silent_substitution=0
[fact-transport-report] impl=rust boundary=stage_validator_fact_transport_accounting workload=duplicate_exact_defs supported=0 unsupported=1 unresolved=0 inapplicable=0 facts_in=1 preserved=0 translated=0 invalidated=0 discharged=0 provenance=0 unexplained_loss=0 avoidable_rediscovery=0 invalidated_reused=0 silent_substitution=0
[fact-transport-report] impl=rust boundary=stage00_to_stage06_live_retained_body workload=generics_heavy supported=538 unsupported=0 unresolved=175 inapplicable=0 facts_in=713 preserved=240 translated=36 invalidated=0 discharged=0 provenance=262 unexplained_loss=0 avoidable_rediscovery=0 invalidated_reused=0 silent_substitution=0
[fact-transport-report] impl=rust boundary=stage_validator_fact_transport_accounting workload=generics_heavy supported=0 unsupported=1 unresolved=0 inapplicable=0 facts_in=1 preserved=0 translated=0 invalidated=0 discharged=0 provenance=0 unexplained_loss=0 avoidable_rediscovery=0 invalidated_reused=0 silent_substitution=0
[fact-transport-report] impl=omega boundary=rust_vs_omega_self_host_parity workload=floor supported=0 unsupported=0 unresolved=10 inapplicable=0 facts_in=10 preserved=0 translated=0 invalidated=0 discharged=0 provenance=0 unexplained_loss=0 avoidable_rediscovery=0 invalidated_reused=0 silent_substitution=0
[fact-transport-report] impl=rust boundary=stage07_psi_publication_seals workload=floor supported=10 unsupported=0 unresolved=0 inapplicable=0 facts_in=10 preserved=10 translated=0 invalidated=0 discharged=0 provenance=0 unexplained_loss=0 avoidable_rediscovery=0 invalidated_reused=0 silent_substitution=0
[fact-transport-report] impl=rust boundary=stage07_psi_publication_seals workload=generics_heavy supported=200 unsupported=0 unresolved=0 inapplicable=0 facts_in=200 preserved=200 translated=0 invalidated=0 discharged=0 provenance=0 unexplained_loss=0 avoidable_rediscovery=0 invalidated_reused=0 silent_substitution=0
[fact-transport-report] impl=rust boundary=stage07_psi_publication_seals workload=codegen_heavy supported=138 unsupported=0 unresolved=0 inapplicable=0 facts_in=138 preserved=138 translated=0 invalidated=0 discharged=0 provenance=0 unexplained_loss=0 avoidable_rediscovery=0 invalidated_reused=0 silent_substitution=0

[fact-transport-telemetry] workload=floor mode=default wall_ms=2531 peak_rss_kib=265084 psi_bytes=161089 native_bytes=4152 seal_count=10 kernel_verifications=471 join_prepares=49 compile_time_judgments=0 byte_identical=true
[fact-transport-telemetry] workload=floor mode=audited wall_ms=987 peak_rss_kib=278072 psi_bytes=161089 native_bytes=4152 seal_count=10 kernel_verifications=471 join_prepares=49 compile_time_judgments=0 byte_identical=true
[fact-transport-telemetry] workload=generics_heavy mode=default wall_ms=3057 peak_rss_kib=257140 psi_bytes=1185434 native_bytes=7944 seal_count=200 kernel_verifications=1188 join_prepares=155 compile_time_judgments=0 byte_identical=true
[fact-transport-telemetry] workload=generics_heavy mode=audited wall_ms=2858 peak_rss_kib=277956 psi_bytes=1185434 native_bytes=7944 seal_count=200 kernel_verifications=1188 join_prepares=155 compile_time_judgments=0 byte_identical=true
```

### Strict-Mode Falsifiability Baseline (`OMEGA_FACT_TRANSPORT_STRICT=1`)
- **90 passed; 4 failed** — fails closed exclusively on the 4 genuine unclosed downstream milestone gates (confirmed non-vacuous; M1 landing alone cannot falsely pass M4/M5 live native closure):
  1. `tier1_fact_transport_accounting_validator_presence_strict_gate` (awaits M1 Stage 2b wiring `StageValidator::FactTransportAccounting`)
  2. `tier3_combo_cross_boundary_pipeline_validated_and_parity_checked` (awaits M4/M5 closing `31/80` absent exact-token/provenance items on `combined_boundaries`)
  3. `tier4_native_fact_transport_closure_gate` (awaits M1 + M4/M5 closing `8/46` on `duplicate_exact_defs` and `175/713` on `generics_heavy`)
  4. `tier4_rust_vs_omega_self_host_differential` (awaits M6 Omega self-host seal parity; Rust-vs-Rust strict control passes 10/10 exit 0)

---

## 4. Feature Checklist (`F1`–`F14` Coverage Status)

- [x] **F1 (Shared Fact Identity & Disposition Contract):** Covered across Tier 1 (`AcceptedObligationOwner`, identity canonicalization, disposition accounting) and `published-objects` `FactTransportAuditReport` conserved denominators.
- [x] **F2 (Opt-In Stage-Boundary Fact Accounting Hook):** Covered across Tier 1 (`StageValidatorRequest` opt-in, `ROSTER`-agnosticism, `FactTransportAccounting` strict gate), Tier 3 (`ReplayUnavailable`), and Tier 4 (`M8` zero-default-overhead & byte-identical outputs).
- [x] **F3 (Compiler-Wide Inventory) & F4 (Live Evidence Dashboard):** Canonical `[fact-transport-report]` & `[fact-transport-telemetry]` machine-parseable output verified across all tiers with conserved `supported + unsupported + unresolved + inapplicable == facts_in` denominators.
- [x] **F5 (Source Checker Fact Preservation):** Positive/negative `DiagnosticStage::Checking` twins covering arithmetic, relational, ownership/field, borrows/mutating calls, move-out windows, `StructuralCase`, `DataDomain`, joins, ranked loops, mixed `i64`/`u64`, IEEE `f64` raw identity.
- [x] **F6 (Psi Publication & `PSIOEVD\0` Companion Transport):** Full `PSIART\0\0` v4 `PSIOEVD\0` roundtrip, raw-byte tamper matrix (bit-flip, truncation, strip `ArtifactMismatch`, duplicate seal, cross-module transplant, dormant seal), `AuthorizedTerminalArtifact` vs `ContainedPsi`, and `PSIOEXE\0` empty-opt literal identity.
- [x] **F7 (PSISYNC Synchronization Alignment):** `May` vs `Must` crash modality boundary (`may_crash_undeclared_bad`) and explicit denominator reporting.
- [x] **F8 (Native Lowering Seal Projection) & F9 (Entry-Bound Provenance):** Independent Stage 00→02→04→06 `ProvedValueRanges` & `SealedIndexOrder` verifier in `published-objects/src/fact_transport.rs` executed live on populated `RetainedStageInputs`.
- [x] **F10 (Many-to-One Realization `#14987`) & F11 (Proof-Preserving Opt `#14762` / Exact Tokens):** Exact-vs-wrapping separation, `#14762` same-cost constants parity, `#14987` duplicate exact defs live audit, all 7 `ExactArithmeticKind` ops, `BackedNonExactFact`, `match_negative_constant_immediate_flip`, and `dag-bytes` correspondence command.
- [x] **F12 (Omega Self-Hosting Parity):** Shared `--emit-psi` + `psi inspect --artifact` differential test verified 10/10 under strict Rust-vs-Rust control, failing closed on CLI errors and tracking Omega self-host closure honestly.
- [x] **F13 (Independent Verification & 6-Category Mutation Suite):** All 6 mutation categories (`MUT-1`..`MUT-6`, 32 `mut_*` tests + 15 `published-objects` unit/mutation tests) landed and verified with 0 undetected mutations.
- [x] **F14 (Qualification & `M8` Telemetry):** Isolated single-threaded child-process `M8` telemetry verifying exact `CompileWorkCounters` invariance (`default == audited`) and byte-identical native/Psi outputs ready for M7.

---

## 5. Downstream Integration Notes (For M1 Stage 2b, M3–M6, M7)
- **M1 Stage 2b (`stage_validators.rs`):** `published_object_verification::verify_retained_fact_transport` and `verify_body_fact_transport` are now landed on `main` (`75d82a66`) and ready to be wired directly into `StageValidator::FactTransportAccounting`! Note that `published-objects/src/verify_published_objects.rs` already keeps all allowlisted retained-stage extraction calls inside `verify_published_objects.rs` per `tools/xtask/src/boundary.rs:1245-1362`.
- **M4 / M5:** Live retained-body strict closure currently tracks `31/80` absent exact-token/provenance items on `combined_boundaries`, `8/46` on `duplicate_exact_defs`, and `175/713` on `generics_heavy` — run `OMEGA_FACT_TRANSPORT_STRICT=1 mbx test -p compiler --test fact_transport` to track closure down to `0`.
- **M6:** Point `OMEGA_SELF_HOST_BIN` at the Stage 1/2 Omega compiler binary and run `OMEGA_FACT_TRANSPORT_STRICT=1 OMEGA_SELF_HOST_BIN=<bin> mbx test -p compiler --test fact_transport tier4_rust_vs_omega_self_host -- --nocapture < /dev/null`.
