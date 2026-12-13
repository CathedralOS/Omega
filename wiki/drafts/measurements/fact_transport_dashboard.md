# Live Semantic Fact Transport Evidence Dashboard

- **Schema:** `omega-fact-accounting/1` (generated deterministically by `tools/fact_dashboard/`)
- **Baseline Revision:** `280c23b9d9049734100772c52191683b435eaf1a`
- **Generated Date:** `2026-12-13`
- **Notes:** Reconciled origin/main baseline across Rust (Stages 06-15 + Wasm + merged PSISYNC #14625) and Omega self-host production drivers; uninstrumented boundaries report facts_in=0 with unresolved_cases>0.
- **Strict Evidence Gate (`--strict`):** `FAIL` (failing boundaries: 2, unexplained loss: 21983, invalidated reused: 0, silent substitutions: 13, undetected mutations: 0)

## Scope & Honesty Banner

- **Demonstrated Corpus Coverage (`corpus` rows):** 11 row(s) — empirical measurements and audited baselines over bounded corpora.
- **Universal Architectural Guarantees (`architectural` rows):** 0 row(s) — machine-checked guarantees across all valid programs.
- **Honesty Rule:** Uninstrumented boundaries record `facts_in = 0` with `unresolved_cases > 0` and render as `OPEN` (never `PASS`). Corpus measurements do not establish universal completion.

## 1. Stage-Boundary Fact Disposition & Safety Gates (`M1`–`M6`)

| Compiler | Boundary | Scope | Families (`M1`) | Facts In | Preserved | Translated | Legit Inv | Discharged | Provenance | Unexplained (`M2`) | Redisc (`M3`) | Inv Reused (`M4`) | Silent Subst (`M5`) | Undet Mut (`M6`) | Gate |
|---|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| Rust | `Source_06->Psi_07` | corpus | 2/9 (22.2%) | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | `OPEN` |
| Rust | `Psi_07->Native_02` | corpus | 3/9 (33.3%) | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 | 0 | 0 | 0 | `OPEN` |
| Rust | `Native_02->Native_04` | corpus | 3/9 (33.3%) | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 | 0 | 0 | 0 | `OPEN` |
| Rust | `Native_04->Native_05` | corpus | 3/9 (33.3%) | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 0 | 0 | `OPEN` |
| Rust | `Native_05->Native_06` | corpus | 3/9 (33.3%) | 308168 | 286188 | 0 | 0 | 0 | 0 | 21980 | 5 | 0 | 13 | 0 | `FAIL` |
| Rust | `Native_06->Native_07_09` | corpus | 2/9 (22.2%) | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | `OPEN` |
| Rust | `Native_09->Native_11_15` | corpus | 2/9 (22.2%) | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | `OPEN` |
| Rust | `Native_02->Wasm` | corpus | 0/9 (0.0%) | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | `OPEN` |
| Rust | `PSISYNC_Main` | corpus | 0/1 (0.0%) | 7 | 4 | 0 | 0 | 0 | 0 | 3 | 0 | 0 | 0 | 0 | `FAIL` |
| Omega | `Source_06->Psi_08` | corpus | 0/9 (0.0%) | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | `OPEN` |
| Omega | `Psi_08->Native_00_05` | corpus | 0/9 (0.0%) | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | `OPEN` |

## 2. Explicit Denominators, Rust/Omega Agreement (`M7`), & Resource Telemetry (`M8`)

| Compiler | Boundary | Supported | Unsupported | Unresolved | Inapplicable | Rust/Omega (`M7`) | Wall ms | Peak RSS KiB | Artifact B | Proof Searches | Proof Verifications |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Rust | `Source_06->Psi_07` | 2 | 7 | 1 | 0 | n/a | 0 | 0 | 0 | 0 | 0 |
| Rust | `Psi_07->Native_02` | 3 | 6 | 1 | 0 | n/a | 0 | 0 | 0 | 0 | 0 |
| Rust | `Native_02->Native_04` | 3 | 6 | 1 | 0 | n/a | 0 | 0 | 0 | 0 | 0 |
| Rust | `Native_04->Native_05` | 3 | 6 | 1 | 0 | n/a | 0 | 0 | 0 | 0 | 0 |
| Rust | `Native_05->Native_06` | 2017396 | 1810 | 0 | 0 | n/a | 0 | 0 | 0 | 0 | 0 |
| Rust | `Native_06->Native_07_09` | 2 | 0 | 1 | 7 | n/a | 0 | 0 | 0 | 0 | 0 |
| Rust | `Native_09->Native_11_15` | 2 | 0 | 1 | 7 | n/a | 0 | 0 | 0 | 0 | 0 |
| Rust | `Native_02->Wasm` | 0 | 9 | 1 | 2 | n/a | 0 | 0 | 0 | 0 | 0 |
| Rust | `PSISYNC_Main` | 1 | 5 | 0 | 0 | n/a | 0 | 0 | 0 | 0 | 0 |
| Omega | `Source_06->Psi_08` | 0 | 9 | 1 | 0 | 0/3 (0.0%) | 0 | 0 | 0 | 0 | 0 |
| Omega | `Psi_08->Native_00_05` | 0 | 9 | 1 | 0 | 0/1 (0.0%) | 0 | 0 | 0 | 0 | 0 |

## 3. Summary Rollup by Compiler & Scope

| Cohort | Rows | Families (`M1`) | Facts In | Unexplained (`M2`) | Redisc (`M3`) | Inv Reused (`M4`) | Silent Subst (`M5`) | Undet Mut (`M6`) | Sup/Unsup/Unres/Inapp | Gate |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---|
| Rust (`corpus`) | 9 | 18/73 (24.6%) | 308175 | 21983 | 10 | 0 | 13 | 0 | 2017412/1849/7/16 | `FAIL` |
| Rust (`architectural`) | 0 | n/a | 0 | 0 | 0 | 0 | 0 | 0 | 0/0/0/0 | `NONE` |
| Omega (`corpus`) | 2 | 0/18 (0.0%) | 0 | 0 | 0 | 0 | 0 | 0 | 0/18/2/0 | `OPEN` |
| Omega (`architectural`) | 0 | n/a | 0 | 0 | 0 | 0 | 0 | 0 | 0/0/0/0 | `NONE` |
| All Boundaries | 11 | 18/91 (19.7%) | 308175 | 21983 | 10 | 0 | 13 | 0 | 2017412/1867/9/16 | `FAIL` |

## 4. Gate Legend & Reproduction

- `FAIL`: `unexplained_loss > 0`, `invalidated_reused_count > 0`, `silent_substitution_count > 0`, or `undetected_mutations_count > 0`.
- `OPEN`: no strict failure, but unresolved/unsupported cases, avoidable rediscovery, incomplete family/parity coverage, or uninstrumented zero-fact boundary remains.
- `PASS`: zero strict failures, zero unresolved/unsupported/rediscovery counts, 100% family and parity coverage, and measured facts or inapplicable coverage.
- **Regenerate:** `target/release/omega run --run-directories-readonly tools/fact_dashboard::/in --run-directories-readwrite wiki/drafts/measurements::/out tools/fact_dashboard/build.omg -- /in/baseline_origin_main.tsv --output /out/fact_transport_dashboard.md < /dev/null`
- **Strict Gate Check:** `target/release/omega run --run-directories-readonly tools/fact_dashboard::/in tools/fact_dashboard/build.omg -- /in/baseline_origin_main.tsv --strict --check-only < /dev/null`
- **Inventory Reference:** [`wiki/development/fact_transport_inventory.md`](../../development/fact_transport_inventory.md)
