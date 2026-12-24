# Local Swarm (Shared Host Setup)

This reference defines the local shared-machine transport for running concurrent agents on one host with a local Rust toolchain.

Session ownership, execution and publication follow [AGENTS.md](../../../../AGENTS.md) and [landing](../../../../wiki/development/landing.md).

## 1. Local Host Setup & Worktrees

Local subagents share one physical machine (CPU, RAM, disk, and process table):
1. **Preflight:** Check live claims and open PRs, reserve the worktree, and follow [claim registration](../../../../wiki/development/claims.md) before dispatching.
2. **One isolated `worker-N` pool slot per worker:** Never edit in the primary checkout and never run two editing agents in the same worktree:
   ```bash
   ./target/release/xtask worktree acquire <lane>-<topic>
   ```
   Build `xtask` in release (`omega build --build-dir target/release/omega-xtask-build tools/xtask/build.omg`) and on Windows invoke `.\target\release\xtask.exe <subcommand>` directly (avoiding debug builds and `os error 5` relink collisions). Local named branches are banned.
   - **Verify slot ownership before editing:** Immediately after `worktree acquire`, check that `.git/worktrees/<worker-N>/topic` matches the worker's topic and post `worker-N` before modifying any file so concurrent acquires never collide.
   - **Reuse warm slots directly:** When continuing a worker on its next PR, reset its existing `worker-N` slot in place (`git fetch origin main` + `git checkout --detach origin/main` or `./target/release/xtask worktree begin`) instead of `worktree release` + re-acquire. This avoids `.git/worktree-pool.lock` waits and keeps `target/` and prebuilt `omega` binaries warm; only call `./target/release/xtask worktree release` when retiring the slot.
   - **Never use `git stash` across worktrees:** `.git/refs/stash` is shared across all worktrees in the repo; save in-progress work as a temporary commit or scratch patch instead.
3. **Host build concurrency, `.omg`-only fan-out, and LAN VM offload ([host-setup.md](host-setup.md)):**
   - **Never use debug builds when iterating:** Workers always build and test with `--release` (`mbx test --release ...`, `omega build --build-dir target/release/omega-xtask-build tools/xtask/build.omg` / `.\target\release\xtask.exe`, `mbx build --release -p omega`), never debug builds.
   - Agent slots and expensive-build slots are separate. Keep each worktree's `CARGO_TARGET_DIR` independent.
   - Before dispatching, check the [host build budget](../../../../wiki/development/build_slot.md#on-a-workstation-someone-is-using): `./target/release/xtask doctor` must report a `host-ceiling` that keeps the machine below 100%. The pinned mbx then holds every worker's builds and tests under that ceiling at the lowest OS priority, so prompts need no thread caps. If the host has no global `scheduler.reserve_cpus`, write `MBX_SCHEDULER_CPUS` into every worker prompt; worker subagents do not inherit the coordinator's environment.
   - Workers running layer fixtures use their focused tests directly. For sample checks that need `omega`, share a suitable executable from the batch base via `./target/release/xtask sample-gate --cli <path>`.
   - **`.omg`-only fan-out:** Workers editing only `source/**/*.omg` reuse one prebuilt release `omega` binary with `OMEGA_LIBRARY_ROOT=<worktree>/source/library`, letting many Omega workers run alongside Rust workers with minimal CPU and RAM load.
   - **LAN VM offload:** Offload noiseless `--release` benchmarks and heavy workspace sweeps to idle LAN VMs (`./target/release/xtask vm start` + event-driven `./target/release/xtask vm follow`, one heavy job per VM) while local workers author PRs.
   - **Disk-space hygiene (local and LAN VMs):** Check free disk space locally and on LAN VMs (`df -h ~`) before starting heavy `--release` builds or scaling up worktree slots. Locally, reuse warm slots rather than multiplying `target/` directories and prune stale slots so builds do not hit `No space left on device (os error 28)`. On LAN VMs (`omega-linux`, `omega-mac`, `omega-mac-intel`, etc.), clean up temporary build artifacts after runs (`target/`, `~/.cache/mbx`, `~/Library/Caches/mbx`, `~/Library/Caches/CathedralOS`, `~/Library/Caches/omega-*`, finished `~/omega-agent/jobs/*`, and stale worktree `target/` directories — running `chmod -R u+w` first on read-only snapshot directories) so VMs never fill up.

## 2. Launching & Communicating with Local Subagents

1. **Use native in-session subagent tools** (`invoke_subagent` / `send_message` / `manage_subagents`, or the native swarm board tools), never detached shell loops.
2. **Self-contained dispatch prompt:** Give each worker:
   - Its isolated worktree path (`.agents/worktree/<short-name>`) and fixed base SHA.
   - Its assigned `TASKS.md` capability outcome, witness path (the program or test that shows the failure), and the requirement to meet.
   - Instruction to run the focused checks before merge, confirm the published commit on main and report the PR URL, submitted head, published commit and observed limits.
3. **Reactive wakeup only (no timers or polling):** After spawning or messaging subagents or starting a background task, end the turn and wait for subagent messages or task-completion notifications to wake the coordinator. Never call `schedule`, cron, or status-polling loops.
4. **Continue on the warm worktree:** After a worker verifies its landing, message the same worker on its warm worktree with the next requirement of its parent outcome and reset in place rather than releasing and re-acquiring the slot. At the user's stopping condition, stop refilling, drain active workers, release owned claims, and report observed outcomes per [Explain the change](../../../../AGENTS.md#explain-the-change).
