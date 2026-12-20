---
name: root-cause-burn-down
description: >-
  Coordinate high-throughput swarm burn-downs from a true end-to-end failure
  histogram: one off-box full scan at the real acceptance gate, disjoint MRV
  workers iterating on isolated tests only, and bucket-driven re-scans. Use
  when driving large compiler, sample-gate, or migration backlogs to 100%
  green across multiple workers and VMs.
---

# Root-Cause Burn-Down

Work backwards from the real end-to-end acceptance gate. Separate **root-cause discovery** (rare, off-box, end-to-end) from **worker iteration** (frequent, local, isolated).

## 1. Scan at the True End-to-End Gate First

- Run **one big scan** at the actual acceptance gate (`xtask sample-gate`, full workspace `--release` tests, or end-to-end compiler probe) on an off-box LAN VM (`omega-macbookair`, `omega-mac-intel`, `omega-linux` — never touch `omega-mac` `192.168.0.116`) rather than saturating the local machine.
- Never mistake an intermediate sub-pipeline sweep (such as a standalone stage test or unit suite) for the real gate — downstream failures in package acquisition, provider binding, wire review, or native selection stay invisible until the full gate runs.
- Collapse the scan output into a ranked failure histogram by exact root cause (not per-file symptom).
- **Shrink the problem before fanning out:** Before launching a multi-worker wave, spend **1 worker** checking for structural scope trims (e.g., severing unused umbrella imports or dead targets) and shared capacity/arena ceilings (e.g., memory caps, table limits) so the wave never brute-forces dead code or collides on the same wall.

## 2. Dispatch Disjoint MRV Workers & Split Host Compute

- Assign **one worker per top root-cause bucket** (most-constraining / highest-fan-out first) with **disjoint file ownership** so PRs never fight on merge.
- **Right-size concurrency for token efficiency (don't megaswarm shared pins or tiny tails):**
  - **Shared-pin lanes (e.g. `bootstrap/omega/compiler/`):** Cap at **1–2 big-batch workers** max — every PR mutates shared identity pins (`source-closure.sh`, `tests/bootstrap/independent/cases/transitive_orders/`, `tests/fixtures/bootstrap/transitive_orders/`), so 5+ workers burn 20–40% of tokens on rebase/re-pin churn.
  - **Disjoint lanes (`source-rust/` stages, `.omg`-only `source/`):** Default to **3–6 big-batch workers** (1 per disjoint subsystem) rather than 15+ small ones.
  - **Minimum batch size (`>= 20–30` failures):** Never spawn a fresh worker for a 5–15 test tail; combine related small tails into one batch worker so the fixed worktree/build/Clippy/CI startup cost amortizes across 30–50 fixes.
- **Host compute split:** Cap concurrent local Rust builds to **2–3** to prevent `mbx` CPU contention; offload heavy Rust `--release` buckets and full sweeps to clean LAN VMs (`omega-macbookair`, `omega-mac-intel`, `omega-linux` — never touch `omega-mac` `192.168.0.116`), and run zero-Rust-rebuild `source/` workers locally with a prebuilt release `omega` binary and `OMEGA_LIBRARY_ROOT=<worktree>/source/library`.
- **Bottom-Up DAG DP dispatch (`omega run .agents/skills/root-cause-burn-down/scripts/dag_dp_scheduler/build.omg` — pass JSON on stdin or run with empty stdin for the built-in Omega fleet):** Model the backlog as a dependency DAG $G = (V, E)$, coalesce sibling leaves bottom-up until each super-node has size $\ge B_{\min}$ (~25–40 failures), bubble unlock weight $U(v) = |\text{Reach}(v)|$ and critical-path depth $D(v) = c(v) + \max_{v \to u} D(u)$ upward from leaves to hubs, and dispatch from the ready frontier in descending $\text{Score}(v) = \frac{U(v) \cdot D(v)}{O + c(v)}$ order — dynamically assigning each ready node to the eligible host minimizing effective completion time $T_{\text{eff}}(v, h) = \frac{O(v) + c(v)}{\text{speed}(h)} \cdot (1 + \alpha \cdot \text{load\_ratio}(h))$ subject to vector capacity (`cores`, `ram_gb`, `disk_gb`, `arch`, live load), shared-pin caps, and disjoint write sets.
- **Subsystem-scoped self-chaining:** Workers self-chain immediately across PRs inside their owned subsystem while file context is hot — post a 1-line unaddressed merge ping (no coordinator `@mention`) and roll straight into the next PR. Once the bucket hits zero or work crosses into an unrelated crate/stage, report `@coordinator [done]` so the worker can be recycled fresh instead of carrying 300k–400k tokens of stale context.

## 3. Workers Run Isolated Tests Only

- **Never run full corpus sweeps during PR iteration.** Full sweeps across multiple local workers choke CPU/`mbx` budgets and turn 15-second edits into 10-minute stalls.
- Each worker verifies **only isolated tests for its exact goal**:
  - `source-rust/`: `mbx test --release -p <crate> --lib <test>` + a targeted `--filter <sample>` for the fixed family (and its fail-closed negative twin) + `mbx clippy --release -p <crate> --no-deps --all-targets -- -D warnings`.
  - **2-second canary smoke test on shared high-fan-out passes:** Whenever a PR edits shared `source-rust/` passes (`03_symbol-resolved-trees-to-typed-trees/src/side_table.rs` or `05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/{bodies.rs, context.rs, declarations.rs}`), also run `mbx test --release -p source-compiler --lib side_table_pipeline::tests` (Core 16 + `USE_IMPORT` canaries like `binary_search_viz`/`bubble_sort`/`image_viewer`) before merging — takes `<2s` and catches cross-sample regressions without running a full sweep.
  - `source/`: `omega run --tests <stage>/build.omg` (or `omega build --tests --group <Group>`) with zero Rust rebuilds.
- Always use `--release` (`mbx test --release`, `.\target\release\xtask.exe`) — never iterate in debug builds. Batch related edits before compiling once.

## 4. Re-Scan on Bucket Closure, Not Fixed PR Counts

- Trigger the next off-box big end-to-end scan when **2–3 top histogram buckets close** (roughly 30–50% of the current wave's failures, typically 5–8 merged PRs), not after every individual PR.
- Use the fresh histogram to unmask the next layer of failures and re-dispatch.

## 5. Liveness and VM Hygiene

- Verify quiet workers against live logs/transcripts before assuming they are working or stalled; kill and replace genuinely dead workers immediately.
- On every LAN VM, check `df -h ~` before starting and wipe temporary `target/`, `mbx`, and `CathedralOS` caches (`chmod -R u+w` first if read-only) before reporting done.

## 6. Synthesis & Decision Checkpoints (Every Re-Scan)

- **One denominator table, never mixed in prose:** Always report progress out of the actual total corpus, keeping distinct suites (`sample-gate`, standalone pipeline sweeps, `source/` compiler probes) in separate rows with their exact denominators.
- **Separate fixable bugs from deliberate gates:** Explicitly classify failures into fixable backlog vs. intentional external/spec gates (e.g. Lean-reviewed `synchronization.rs` admissions) and flag any architectural blocker immediately.
- **Ask "what theme repeats & can we skip waves?":** After every wave, name the recurring cross-bucket patterns (e.g. dropped stage facts, reachability/seeding gaps, specialization identity collapse) and check whether a 1:1 port from a working reference implementation (`source-rust/` -> `source/`) can collapse multiple serial waves into one.
- **Hidden-Hub Circuit Breaker (`scripts/dag_dp_scheduler`):** Track three lane telemetry signals — **fragmentation** (`distinct_sites / failing_items > 0.7` across `> 50` failures), **code-bloat per fix** (`delta_loc / failures_cleared > 30`), and **same-module churn** (`>= 4` consecutive PRs appending special cases to the same file). When `>= 2` signals trip on a lane, halt leaf-batch dispatch on that lane and run a **1-worker architectural generalization / hidden-hub audit** first.
- **Plain-English convergence scoreboard:** When reporting status to the user, lead with a short plain-English table — **Goal, % complete, measured burn rate / ETA, what just finished, and what's left** — using real names (e.g. "the Epsilon-written Omega compiler", `omega0`, never internal codenames like `OMEGA-D`/`OMEGA-C`) and avoiding walls of PR numbers or internal filenames.
