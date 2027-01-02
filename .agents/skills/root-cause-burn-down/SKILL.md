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

- Run **one big scan** at the actual acceptance gate (`xtask sample-gate`, full workspace `--release` tests, or end-to-end compiler probe) on an off-box LAN VM (`omega-mac`, `omega-macbookair`, `omega-mac-intel`, `omega-linux`, `omega-win`) or Codex Cloud rather than saturating the local machine.
- Never mistake an intermediate sub-pipeline sweep (such as a standalone stage test or unit suite) for the real gate — downstream failures in package acquisition, provider binding, wire review, or native selection stay invisible until the full gate runs.
- Collapse the scan output into a ranked failure histogram by exact root cause (not per-file symptom).
- **Shrink the problem before fanning out:** Before launching a multi-worker wave, spend **1 worker** checking for structural scope trims (e.g., severing unused umbrella imports or dead targets) and shared capacity/arena ceilings (e.g., memory caps, table limits) so the wave never brute-forces dead code or collides on the same wall.
- **All-waves streaming scan (never peel waves 1-by-1):** For multi-wave compilers, run an unbuffered, no-`--verbose`, non-fail-fast streaming scanner logging `wave / machine / kind / name` across **all** waves under a strict wall-clock cap (never pass `--verbose`, since `diagnose_bodies` stalls `16+ min`/wave). Immediately flag any wave `>20×` median latency as a top-priority perf-cliff bucket before dispatching leaf fixes.

## 2. Dispatch Disjoint MRV Workers & Split Host Compute

- Assign **one worker per top root-cause bucket** (most-constraining / highest-fan-out first) with **disjoint file ownership** so PRs never fight on merge.
- **Right-size concurrency for token efficiency (don't megaswarm shared pins or tiny tails):**
  - **Shared-pin lanes (e.g. `bootstrap/omega/compiler/`):** Cap at **1–2 big-batch workers** max — every PR mutates shared identity pins (`source-closure.sh`, `tests/bootstrap/independent/cases/transitive_orders/`, `tests/fixtures/bootstrap/transitive_orders/`), so 5+ workers burn 20–40% of tokens on rebase/re-pin churn.
  - **Disjoint lanes (`source-rust/` stages, `.omg`-only `source/`):** Default to **3–6 big-batch workers** (1 per disjoint subsystem) rather than 15+ small ones.
  - **Minimum batch size (`>= 20–30` failures):** Never spawn a fresh worker for a 5–15 test tail; combine related small tails into one batch worker so the fixed worktree/build/Clippy/CI startup cost amortizes across 30–50 fixes.
- **Host compute split:** Cap concurrent local Rust builds to **2–3** to prevent `mbx` CPU contention; offload heavy Rust `--release` buckets and full sweeps to clean LAN VMs (`omega-mac`, `omega-macbookair`, `omega-mac-intel`, `omega-linux`, `omega-win`) or Codex Cloud, and run zero-Rust-rebuild `source/` workers locally with a prebuilt release `omega` binary and `OMEGA_LIBRARY_ROOT=<worktree>/source/library`.
- **Refresh shared `omega` between waves:** Periodically rebuild the shared release `omega` binary from latest `origin/main` (locally and on LAN VMs) so `.omg`-only workers pick up compiler speedups and landed fixes, and any `origin/main` regression surfaces immediately.
- **Bottom-Up DAG DP dispatch (`omega run .agents/skills/root-cause-burn-down/scripts/dag_dp_scheduler/build.omg` — pass JSON on stdin or run with empty stdin for the built-in Omega fleet):** Model the backlog as a dependency DAG $G = (V, E)$, coalesce sibling leaves bottom-up until each super-node has size $\ge B_{\min}$ (~25–40 failures), bubble unlock weight $U(v) = |\text{Reach}(v)|$ and critical-path depth $D(v) = c(v) + \max_{v \to u} D(u)$ upward from leaves to hubs, and dispatch from the ready frontier in descending $\text{Score}(v) = \frac{U(v) \cdot D(v)}{O + c(v)}$ order — dynamically assigning each ready node to the eligible host minimizing effective completion time $T_{\text{eff}}(v, h) = \frac{O(v) + c(v)}{\text{speed}(h)} \cdot (1 + \alpha \cdot \text{load\_ratio}(h))$ subject to vector capacity (`cores`, `ram_gb`, `disk_gb`, `arch`, live load), shared-pin caps, and disjoint write sets.
- **Critical-path vs. side-quest routing:** Always separate the single #1 gate blocker (critical path) from disjoint side quests (perf, RSS, secondary buckets). Route the critical-path blocker to the **fastest host + active swarm worker** (e.g. `omega-ubuntu` 24-core with cached Stage 1) — never leave it on a slow, silent, buffered-stdout CLI process. Run disjoint side quests in parallel on secondary machines/worktrees only while the critical path is actively advancing.
- **Zero idle gap on the gate host:** The moment a critical-path PR merges, immediately re-run the live end-to-end gate on the fastest host (`0s` rebuild via cached binary) so the next blocker surfaces within minutes.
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
- **20-minute critical-path watchdog:** Arm a `schedule(DurationSeconds=1200)` timer whenever launching a critical-path worker. If it has not produced a concrete diagnosis, commit, or PR by 20 minutes (or sits with a clean worktree), kill and immediately re-dispatch on a fresh worker.
- **Zero-rot quota handoff:** If a worker hits a model usage limit mid-task with uncommitted progress, never let its worktree rot until reset — immediately hand off the dirty worktree to another available worker to verify and land, and set a `schedule` timer for the exact reset timestamp to re-deploy on fresh work.
- On every LAN VM, check `df -h ~` before starting and wipe temporary `target/`, `mbx`, and `CathedralOS` caches (`chmod -R u+w` first if read-only) before reporting done.
- **Active `ps` liveness audits & full-fleet utilization:** Audit live `ps` and log growth across all online LAN VMs on every check-in; kill any `0`-byte or `>15 min` stalled job immediately and keep all online LAN VMs actively scheduled.

## 6. Synthesis & Decision Checkpoints (Every Re-Scan)

- **One denominator table, never mixed in prose:** Always report progress out of the actual total corpus, keeping distinct suites (`sample-gate`, standalone pipeline sweeps, `source/` compiler probes) in separate rows with their exact denominators.
- **Separate fixable bugs from deliberate gates:** Explicitly classify failures into fixable backlog vs. intentional external/spec gates (e.g. Lean-reviewed `synchronization.rs` admissions) and flag any architectural blocker immediately.
- **Ask "what theme repeats & can we skip waves?":** After every wave, name the recurring cross-bucket patterns (e.g. dropped stage facts, reachability/seeding gaps, specialization identity collapse) and check whether a 1:1 port from a working reference implementation (`source-rust/` -> `source/`) can collapse multiple serial waves into one.
- **Hidden-Hub Circuit Breaker (`scripts/dag_dp_scheduler`):** Track three lane telemetry signals — **fragmentation** (`distinct_sites / failing_items > 0.7` across `> 50` failures), **code-bloat per fix** (`delta_loc / failures_cleared > 30`), and **same-module churn** (`>= 4` consecutive PRs appending special cases to the same file). When `>= 2` signals trip on a lane, halt leaf-batch dispatch on that lane and run a **1-worker architectural generalization / hidden-hub audit** first.
- **Plain-English convergence scoreboard:** When reporting status to the user, lead with a short plain-English table — **Goal, % complete, measured burn rate / ETA, what just finished, and what's left** — using real language-rung names (e.g. "Omega-in-Epsilon", "Omega-in-Omega", never invented labels like `Stage 0`/`Stage 1`/`omega0`/`OMEGA-D`/`OMEGA-C`) and avoiding walls of PR numbers or internal filenames.

## 7. Swarming with Codex Cloud (`codex exec --cloud`)

Offload parallel disjoint buckets, monolith splits, full re-scans, and stale-PR cleanup to Codex Cloud sandboxes with zero LAN CPU load:

- **One-shot dispatch (PowerShell) — ALWAYS prefix with `/goal`:**
  Every Codex Cloud launch **must** start with `/goal` so the remote worker stays in full goal-completion mode through verification, `gh pr ready`, `admission`, and squash-merge instead of stopping early at a dangling Draft PR:
  ```powershell
  $prompt = @"
  /goal
  You are a Codex Cloud worker on the first-party CathedralOS/Omega repository (Linux cloud sandbox; run commands via `bash tools/cloud_baseline.sh <cmd>`).
  Fast-forward to origin/main, check `gh pr list --author Smotto --state open` for overlap, fix <disjoint bucket>, verify with --release tests + Clippy + fmt + check-boundary + check-rules, open PR, wait for admission, and squash-merge. Do not stop at a Draft PR.
  "@
  $prompt | codex exec --cloud -m gpt-6.3-astra - 2>&1
  ```
  *(In bash/zsh: heredoc into `codex exec --cloud -m gpt-6.3-astra -`; add `--env <ENV_NAME>` if selecting a non-default saved Cloud environment, or `codex --cloud -m gpt-6.3-astra` for an interactive session.)*
- **Reconnect / resume / fork a Cloud thread:** Record the `thread id: <UUID>` printed on line 1. Use `codex exec --cloud resume <THREAD_ID> "<follow-up>"` (or `--last`) to continue a thread, or `codex exec --cloud fork <THREAD_ID>` to branch it.
- **Stream disconnects do not stop remote work:** Local CLI streams routinely disconnect after ~5–25 min of quiet build output; the remote container keeps executing, opens a Draft PR while release verification runs, and self-merges once verified. Track live progress via `gh pr list --author Smotto --state open`.
- **Zero-dangling-PR hygiene:** Never merge a Draft PR whose `Proof:` line still says `pending` / `in progress`. Periodically audit `gh pr list --author Smotto --state open` sorted by `updatedAt`; immediately squash-merge any `draft=False` + `CLEAN` + `admission=SUCCESS` PR, and dispatch a focused PR-finisher (never touching `#21769` or PRs updated in the last 45 min) for any Draft PR idle `> 60–90` min.
- **Prompt clarity:** Always state the first-party repository scope and use concrete engineering verbs (`profile`, `disassemble with llvm-objdump`, `verify with mbx test --release`) rather than ambiguous shorthand (`bypass`, `kill`, `hack`) to avoid safety-filter false positives.
