# Landing on main

Finish the change, run its focused checks, and squash-merge its pull request
when `admission` passes. The session that did the work lands it and confirms
it arrived.

Follow [AGENTS.md](../../AGENTS.md#sessions-and-subagents) for ownership;
what CI runs is in [.github/workflows/](../../.github/workflows/). Heavy checks
run on the LAN VMs, never on a GitHub runner
([AGENTS.md](../../AGENTS.md#heavy-checks-run-on-the-lan-vms)).
There is no merge queue. Workers review and land their own work; a
coordinator may review a change, but its approval is not required.

## Prepare and publish

Use an isolated detached `worker-N` pool slot, acquired with
`mbx xtask worktree acquire <lane>-<topic>`. Keep its warm build cache. Never
develop in the primary checkout or create local named branches.

Run the checks that prove the changed behavior. Compiler changes need the
affected crates' unit tests and Clippy, plus the tests on the small area around
the change and the known affected samples. Documentation changes need a
consistency and link check. Do not widen these into a whole-workspace run. There
is no fixture corpus to run and no ledger.

Review the actual diff, including when working alone. Keep soundness, the intended program and the programs it must still reject.
Meet the assigned acceptance and any explicit review requirement. Do not wait
for coordinator approval unless told to.

Write the description using [Explain the change](../../AGENTS.md#explain-the-change):
start with the problem and resulting behavior in ordinary language, then explain
the mechanism, validation and material limits. Generate the required `Agent:`
line with `mbx xtask provenance` and end both the commit body and PR description
with it. Compiler-lane descriptions also need `Gate:`, `Spec:` and `Proof:` lines.
The audit covers the worktree's work interval, which starts at acquisition or
at `mbx xtask worktree begin` before the next task. An already active checkout
adopts a provable local start once. Peer fetches, checkpoints and rebases
never move it; a missing or ambiguous start refuses. An interval with no
measurements never quietly becomes a whole-session audit; use
`--full-session` only to count the whole session on purpose.

Commit, then check `git status --short` before pushing. Put
multiline descriptions in a UTF-8 file; do not paste prose into shell
commands. For example:

```text
git rev-parse HEAD
git push origin HEAD:refs/heads/work/NAME
mbx xtask check-rules --base origin/main --title "lane: statement" --body-file PR_BODY
gh pr create --base main --head work/NAME --title "lane: statement" --body-file PR_BODY
```

`check-rules --base` names the PR target or an ancestor commit. Diff rules use
its single merge base with `HEAD`, fixed once, so later commits on the target
branch do not count as the topic's changes. An ancestor base,
including admission's `HEAD^1` merge parent, gives the same scope. Missing,
unrelated or ambiguous base history is an error; fetch the needed history or
name an ancestor commit. Worktree-wide ratchets and title/body checks keep
their inputs.

Open a draft PR on `work/NAME` when you claim a task, citing the claim ticket
and planned scope, and push WIP checkpoint commits as soon as real changes
exist—before long test or Clippy runs—so the live diff is visible to humans and
other agents. Reuse that PR for the branch and mark it ready with
`gh pr ready NUMBER` when verification finishes. Record the submitted revision,
commands and results, known limits and the claim ticket. Keep evidence in the
PR and existing artifacts; do not create releases or tags for it.

## Squash-merge after admission

`admission` stays light and compiles and tests no Rust code. It checks that
the shared specification exists, that archived files
live in the repository-root [`_recycling/`](../../_recycling/) and that active
Cargo and Rust paths stay outside it.

Inspect the checks and submitted head:

```text
gh pr checks NUMBER
gh pr view NUMBER --json state,headRefOid,isDraft,mergeable
```

When `admission` has passed and the PR can merge, squash-merge the exact head
you reviewed. Pass the PR body as the squash commit body so the explanation and
model-audit line survive on main:

```text
gh pr merge NUMBER --squash --match-head-commit FULL_HEAD_SHA --body-file PR_BODY
```

If GraphQL is unavailable, use GitHub's REST merge endpoint through
`gh api --method PUT repos/CathedralOS/Omega/pulls/NUMBER/merge --input MERGE_JSON`.
The JSON file supplies `sha` with the reviewed full head, `merge_method` with
`squash`, the PR title as `commit_title`, and its exact body as `commit_message`.
Check admission first and read back the result. If the response is unclear,
check the PR before another merge request.

Resolve actual conflicts or failed checks. Do not rebase, rebuild or rerun checks
only because main moved. Rerun the affected checks after source changes,
conflict resolutions or changed assumptions. Never use administrator
bypass or change repository settings to land a PR.

## Confirm publication and continue

After a successful merge request, verify the result on the remote:

```text
gh pr view NUMBER --json state,headRefOid,mergeCommit,url
git fetch origin main
git merge-base --is-ancestor PUBLISHED_SHA origin/main
```

Confirm `MERGED`, the submitted `headRefOid`, and the squash commit on fetched
main. Keep the source and published IDs with the PR URL. After a squash, the
local source head need not be an ancestor of main.
Only then note the result. Release the work claim when the original assignment's
acceptance is complete; a checkpoint merge keeps outcome ownership.

Publish a fresh [warm build](testing.md#warm-build-for-cloud-sessions) from
`omega-linux` when cloud sessions start too far behind main.

The pre-merge fixture result still applies after publication. Continue any
unmet acceptance on the warm worktree, including a known failure in the
original program. If the session must stop, record an unfinished handoff
under the law of completion.
Keep uncommitted or unsubmitted work, saved producers and evidence;
never clean another session's files or shared caches.

## Multi-host draft PR slots

Local `xtask claims` only coordinate agents on one machine. When work runs across multiple hosts (such as Mac minis, laptops, and a desktop), use draft pull requests on GitHub as shared agent slots: `TASKS.md` holds the remaining features, and each open draft PR holds one active slice with real work in progress.

Keep roughly one active draft PR per track instead of pre-creating empty stub PRs that go stale as `main` moves. Partition active work into four low-overlap tracks so hosts do not fight over the same files:

| Label | Codebase area | Primary `TASKS.md` focus |
| --- | --- | --- |
| `track:1` | `source-to-psi` stages `05`–`06`, `psi/ir` | Lowered-form checker, ownership/loans, range contracts, termination, negative twins |
| `track:2` | `source-to-psi` stages `01`–`03`, `source/library/`, `.omg` sweeps | Surface declarations, generics, static machines, operator/policy migrations |
| `track:3` | `compiler/build`, `package-manager`, `compile_time_invocations`, `interpreter` | Early evaluation, Build capabilities/imports, embedding, entry roots, owned activations |
| `track:4` | `psi-to-native`, `targets/`, `image-*`, native host runs | Provider handoff, calling plans/ABI, address exposure, native/Psi qualification |

Keep host-pinned checks (such as Windows GUI and `windows_arm64` native runs) on matching hosts.

Use GitHub labels (`slot:idle`, `slot:claimed`, `slot:blocked`, plus `track:1`–`track:4`) for discovery, and put a four-line handoff block in the draft PR body above any required metadata trailers:

```text
Slot: claimed (<host> @ <UTC-time>) | Task: <TASKS.md-ITEM>
Acceptance: <exact test, program, or deletion>
Current state: <what passes and what still fails>
Next step: <exact next action for the next agent>
```

To run a slot from any host:

1. **Pick up:** Run `gh pr list --draft --label "slot:idle" --label "track:N"` and claim an unblocked draft PR in your track. If none is open, pick the next unblocked `TASKS.md` item for your track, open a draft PR when you claim it, and push WIP checkpoint commits as soon as real changes exist.
2. **Claim:** Swap `slot:idle` for `slot:claimed`, update the `Slot:` line with your host and UTC timestamp, and check out `origin/<branch>` into a `worker-N` worktree. If a `slot:claimed` PR has no push or update for 2+ hours, another host may take it over.
3. **Yield early:** Before stopping (CPU budget, quota, or end of session), push your WIP commits, update `Current state:` and `Next step:`, and swap `slot:claimed` back to `slot:idle`.
4. **Land:** When acceptance passes, remove the temporary `Slot:` block, remove `slot:*` labels, run `gh pr ready NUMBER`, and squash-merge after `admission` passes.

## Resuming an older session

Read the current [AGENTS.md](../../AGENTS.md) at a safe checkpoint and keep the
existing source, tests and evidence. The old `compiler-check`, `workspace-clippy`,
`corpus-gate`, Post-merge smoke, post-merge check and merge queue are retired. Do not wait for,
dispatch or recreate them, and do not use `xtask land` or the old queue helpers.
Finish the authorized work through admission and a squash merge instead.
