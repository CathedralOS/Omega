# Landing on main

Finish your change, run focused checks, and squash-merge the pull request once
`admission` passes. The session that wrote the change lands it and verifies it
reached `main`.

See [AGENTS.md](../../AGENTS.md#sessions-and-subagents) for ownership and
[.github/workflows/](../../.github/workflows/) for active CI. Heavy checks run
on the LAN VMs, never on GitHub runners
([AGENTS.md](../../AGENTS.md#heavy-checks-run-on-the-lan-vms)). There is no
merge queue. Workers review and land their own PRs; coordinator approval is not
required.

## Prepare and publish

Work in a detached `worker-N` pool slot from
`./target/release/xtask worktree acquire <lane>-<topic>`, keeping its warm build cache. Never
develop in the primary checkout or create local named branches.

Run only the checks that prove your change: for compiler code, run unit tests
and Clippy on affected crates, nearby tests, and affected samples; for docs,
check consistency and links. Do not expand into a full-workspace run—there is no
fixture corpus or ledger.

Review your full diff even when working alone. Preserve soundness, the target
program, and the programs that must still fail. Satisfy the assigned acceptance
and any explicit review rule; do not wait for coordinator approval unless asked.

Write descriptions following
[Explain the change](../../AGENTS.md#explain-the-change): open with the problem
and user-visible result in plain English, then give the mechanism, validation,
and limits. Generate the `Agent:` line with `./target/release/xtask provenance` and place it
at the end of both commit and PR bodies. Compiler-lane PRs also require `Gate:`,
`Spec:`, and `Proof:` lines. The audit covers the worktree's work interval,
starting at acquisition or `./target/release/xtask worktree begin`. Active checkouts adopt a
provable local start once. Fetches, checkpoints, and rebases never move it; a
missing or ambiguous start fails. Empty intervals never silently become
whole-session audits; pass `--full-session` only intentionally.

Commit and check `git status --short` before pushing. Store multiline
descriptions in a UTF-8 file instead of pasting prose into shell commands:

```text
git rev-parse HEAD
git push origin HEAD:refs/heads/work/NAME
./target/release/xtask check-rules --base origin/main --title "lane: statement" --body-file PR_BODY
gh pr create --base main --head work/NAME --title "lane: statement" --body-file PR_BODY
```

`check-rules --base` names the PR target or an ancestor commit. Diff rules use
its fixed single merge base with `HEAD`, so newer target-branch commits do not
enter the topic diff; an ancestor base such as admission's `HEAD^1` produces the
same scope. Missing, unrelated, or ambiguous history fails; fetch the needed
history or pass an ancestor commit. Worktree-wide ratchets and title/body checks
keep their normal inputs.

Open a draft PR on `work/NAME` when claiming a task (noting the claim ticket and
scope) and push WIP checkpoints before long test or Clippy runs so others can
see live diffs. Reuse that PR and mark it ready with `gh pr ready NUMBER` once
verified. Record the submitted revision, commands, results, limits, and claim
ticket in the PR and existing artifacts—never create releases or tags for them.

## Squash-merge after admission

`admission` stays fast and runs no Rust builds or tests. It verifies that the
shared spec exists and checks CLI examples and integration fixtures.

Check status and submitted head:

```text
gh pr checks NUMBER
gh pr view NUMBER --json state,headRefOid,isDraft,mergeable
```

Once `admission` passes and the PR is mergeable, squash-merge the exact reviewed
head with the PR body so the explanation and audit line land on `main`:

```text
gh pr merge NUMBER --squash --match-head-commit FULL_HEAD_SHA --body-file PR_BODY
```

If GraphQL is unavailable, call the REST endpoint with
`gh api --method PUT repos/CathedralOS/Omega/pulls/NUMBER/merge --input MERGE_JSON`,
providing `sha` (reviewed head), `merge_method` (`squash`), `commit_title` (PR
title), and `commit_message` (exact PR body). Check admission first and read
back the response; if unclear, inspect the PR before retrying.

For PRs touching `source/` or `source-rust/`, rebase onto `origin/main` and
run the affected focused builds and tests on the rebased head. Follow
[Omega’s verification rules](../../AGENTS.md#hard-rules) to decide whether
a passing full application check still applies. Keep a valid pass across
unrelated changes, even when they touch `source/`. For other PRs, rerun
checks when edits, conflict resolution or changed assumptions affect them.
Never use admin bypass or alter repository settings to merge.

## Confirm publication and continue

Verify the merge reached the remote:

```text
gh pr view NUMBER --json state,headRefOid,mergeCommit,url
git fetch origin main
git merge-base --is-ancestor PUBLISHED_SHA origin/main
```

Confirm `MERGED`, the submitted `headRefOid`, and the squash commit on fetched
`main`, and record source/published SHAs with the PR URL (after squashing, the
local head need not be an ancestor of `main`). Release the claim only once the
original assignment's acceptance is met; checkpoint merges keep ownership.

Publish a fresh [warm build](testing.md#warm-build-for-cloud-sessions) from
`omega-linux` when cloud sessions fall too far behind `main`.

Pre-merge fixture results still stand after landing. Continue any remaining work
for the original program on the warm worktree. If stopping early, record an
unfinished handoff under the law of completion. Keep uncommitted work, saved
binaries, and evidence intact; never delete another session's files or shared
caches.

## Multi-host draft PR slots

Local `xtask claims` only coordinates one machine. Across multiple hosts, use
GitHub draft PRs as shared slots: GitHub issues track remaining work, and each open
draft PR tracks one active slice with real progress.

Keep roughly one draft PR per track instead of creating empty stubs that rot as
`main` moves. Four low-overlap tracks minimize file conflicts:

| Label | Codebase area | Primary focus |
| --- | --- | --- |
| `track:1` | `source-to-psi` stages `05`–`06`, `psi/ir` | Lowered-form checker, ownership/loans, range contracts, termination, negative twins |
| `track:2` | `source-to-psi` stages `01`–`03`, `source/library/`, `.omg` sweeps | Surface declarations, generics, static machines, operator/policy migrations |
| `track:3` | `compiler/build`, `package-manager`, `compile_time_invocations`, `interpreter` | Early evaluation, Build capabilities/imports, embedding, entry roots, owned activations |
| `track:4` | `psi-to-code`, `targets/`, `image-*`, native host runs | Provider handoff, calling plans/ABI, address exposure, native/Psi qualification |

Run host-pinned checks (Windows GUI, `windows_arm64` native runs) on matching
hosts.

Tag PRs with `slot:idle`, `slot:claimed`, or `slot:blocked` plus
`track:1`–`track:4`, and put a four-line handoff block above required metadata
trailers:

```text
Slot: claimed (<host> @ <UTC-time>) | Task: <issue-or-topic>
Acceptance: <exact test, program, or deletion>
Current state: <what passes and what still fails>
Next step: <exact next action for the next agent>
```

Workflow from any host:

1. **Pick up:** Run `gh pr list --draft --label "slot:idle" --label "track:N"` and take an unblocked draft PR in your track. If none exists, pick an unblocked GitHub issue, open a draft PR, and push WIP checkpoints once real edits exist.
2. **Claim:** Swap `slot:idle` to `slot:claimed`, update `Slot:` with host and UTC time, and check out `origin/<branch>` in a `worker-N` worktree. Another host may reclaim a `slot:claimed` PR idle for 2+ hours.
3. **Yield early:** Before stopping, push WIP commits, update `Current state:` and `Next step:`, and swap `slot:claimed` back to `slot:idle`.
4. **Land:** Once acceptance passes, remove the `Slot:` block and `slot:*` labels, run `gh pr ready NUMBER`, and squash-merge after `admission` passes.

## Resuming an older session

Read [AGENTS.md](../../AGENTS.md) at a safe checkpoint and keep existing source,
tests, and evidence. The old `compiler-check`, `workspace-clippy`,
`corpus-gate`, post-merge checks, and merge queue are retired—never wait for,
trigger, or recreate them, and do not use `xtask land` or old queue helpers.
Land through admission and squash-merge instead.
