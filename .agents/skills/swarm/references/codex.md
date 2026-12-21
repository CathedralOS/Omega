# Codex Swarm (Codex Cloud Thread Adapter)

This reference defines the Codex cloud-thread transport for coordinating independent Codex executors.

Session ownership, execution and publication follow [AGENTS.md](../../../../AGENTS.md) and [landing](../../../../wiki/development/landing.md).

## 1. Codex Session Tools & Controller Adapter

Discover the host's exposed Codex session schemas before dispatch:

| Capability | Codex tool |
| --- | --- |
| Inspect existing sessions | `list_threads`, `read_thread` |
| Select an accessible project | `list_projects` |
| Create a requested session | `create_thread` |
| Resume the same session | `send_message_to_thread` |
| Observe completion or required input | `wait_threads` |

- Check live claims and open PRs, reserve the worktree, and complete [claim registration](../../../../wiki/development/claims.md). Record each assignment's returned thread and environment IDs, fixed base, phase and evidence under `build/swarm/<wave>/`; dispatch through the currently exposed session tools.
- Reuse settled sessions in the same saved Omega environment so their checkout, `target/`, and MBX caches stay warm. Each independent executor runs [cloud launch preflight](cloud-launch.md).
- Never schedule periodic timers, cron jobs, or polling loops; use bounded `wait_threads` or reactive completion events.

## 2. Dispatch & Optional Batch Intake

1. **Standard PR mode:** Dispatch each session with its capability, witness, fixed base, and instruction to run the focused checks before merge and confirm the published commit on main. After the session reports the PR URL, submitted head, published commit and observed limits, send the next requirement of the parent capability via `send_message_to_thread`.
2. **Compact source batch-intake mode (when explicitly requested):**
   - Assign one integration session ownership of combined validation, review and publication. Source workers do not open or merge individual PRs in this mode; they package `committed.patch`, `staged.patch`, `unstaged.patch`, and a provenance manifest into a small source ZIP (`< 50 MiB`, no build caches or `.git`) and report `source_ready` with their actual checks and remaining limits.
   - The integration session materializes and verifies hashes locally, integrates compatible candidates sequentially onto a clean isolated worktree from fetched `origin/main`, and validates the combined changes under [testing](../../../../wiki/development/testing.md). It reviews the combined diff, publishes and lands under [landing](../../../../wiki/development/landing.md), and verifies remote main. Source intake alone does not complete the assigned outcome.

## 3. Codex Cloud CLI Transport (`codex exec --cloud`)

When dispatching from a local shell without MCP thread tools (and whenever `> 2–3` concurrent Rust `--release` workers would saturate local `mbx` CPU), launch disjoint workers directly on Codex Cloud:

- **Exact command (PowerShell):** Always prefix the prompt with `/goal` so the remote worker verifies, marks the PR ready, waits for `admission`, and squash-merges instead of stopping at a Draft PR. Never pass `-c model_reasoning_effort=...` (`--cloud` rejects local reasoning-effort overrides):
  ```powershell
  $prompt = @'
  /goal
  You are a Codex Cloud worker on the first-party CathedralOS/Omega repository (Linux cloud sandbox; run commands via `bash tools/cloud_baseline.sh <cmd>`).
  ...
  '@
  $prompt | codex exec --cloud -m gpt-6.3-astra - 2>&1
  ```
- **Model slugs:** Verify exact slugs with `codex debug models` (e.g., `gpt-6.3-astra`). Add `--env <ENV_ID>` only when overriding the default saved Cloud environment.
- **Stream disconnects are non-fatal:** Local CLI streams routinely disconnect during quiet `mbx` builds; the remote container keeps executing. Record `thread id: <UUID>` from line 1 (`codex exec --cloud resume <THREAD_ID>` to follow up) and track live PRs via `gh pr list --author Smotto --state open`.
