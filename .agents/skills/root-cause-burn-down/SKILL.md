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

- Run **one big scan** at the actual acceptance gate (`xtask sample-gate`, full workspace `--release` tests, or end-to-end compiler probe) on an off-box LAN VM (`omega-linux`, `omega-mac`, `omega-mac-intel`) rather than saturating the local machine.
- Never mistake an intermediate sub-pipeline sweep (such as a standalone stage test or unit suite) for the real gate — downstream failures in package acquisition, provider binding, wire review, or native selection stay invisible until the full gate runs.
- Collapse the scan output into a ranked failure histogram by exact root cause (not per-file symptom).

## 2. Dispatch Disjoint MRV Workers

- Assign **one worker per top root-cause bucket** (most-constraining / highest-fan-out first) with **disjoint file ownership** so PRs never fight on merge.
- Use all available machines: offload heavy Rust `--release` builds and full sweeps to clean LAN VMs; run zero-Rust-rebuild `source/` workers locally with a prebuilt release `omega` binary and `OMEGA_LIBRARY_ROOT=<worktree>/source/library`.

## 3. Workers Run Isolated Tests Only

- **Never run full corpus sweeps during PR iteration.** Full sweeps across multiple local workers choke CPU/`mbx` budgets and turn 15-second edits into 10-minute stalls.
- Each worker verifies **only isolated tests for its exact goal**:
  - `source-rust/`: `mbx test --release -p <crate> --lib <test>` + a targeted `--filter <sample>` for the fixed family (and its fail-closed negative twin) + `mbx clippy --release -p <crate> --no-deps --all-targets -- -D warnings`.
  - `source/`: `omega run --tests <stage>/build.omg` (or `omega build --tests --group <Group>`) with zero Rust rebuilds.
- Always use `--release` (`mbx test --release`, `.\target\release\xtask.exe`) — never iterate in debug builds. Batch related edits before compiling once.

## 4. Re-Scan on Bucket Closure, Not Fixed PR Counts

- Trigger the next off-box big end-to-end scan when **2–3 top histogram buckets close** (roughly 30–50% of the current wave's failures, typically 5–8 merged PRs), not after every individual PR.
- Use the fresh histogram to unmask the next layer of failures and re-dispatch.

## 5. Liveness and VM Hygiene

- Verify quiet workers against live logs/transcripts before assuming they are working or stalled; kill and replace genuinely dead workers immediately.
- On every LAN VM, check `df -h ~` before starting and wipe temporary `target/`, `mbx`, and `CathedralOS` caches (`chmod -R u+w` first if read-only) before reporting done.
