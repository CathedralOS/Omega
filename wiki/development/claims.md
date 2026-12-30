# Outcome claims

The claim registry shows which sessions are working on which task, so new
sessions can choose work knowing who owns what. `./target/release/xtask claims`
records that work on the branch `work/claims` (`refs/heads/work/claims`). A
claim lasts two hours from when it was taken or last renewed; ended claims drop
off the board.

The registry is a branch because the Git proxy in front of Claude Code cloud
sessions accepts pushes only to `refs/heads/*`; it refused every push to the
former `refs/coordination/omega-claims/main` (measured 2026-11-15), so claims
from those sessions never reached anyone else. The proxy also refuses forced
updates and deletions, so the tool only ever fast-forwards the branch. Never
force-push, delete or recreate `work/claims` by hand, and never open a pull
request from it; it holds registry commits, not source.

Claims are informational. Several sessions may claim the same item or overlapping
paths, and they reconcile changes at rebase. Read the task and current work
before choosing it; an unclaimed task may still lack its prerequisites. Publication follows [landing](landing.md).

## Inspect and claim

Run the repository tool from the checkout:

```text
./target/release/xtask claims status
./target/release/xtask claims status --include-prs
./target/release/xtask claims check-overlap --strict --json source/foo tools/xtask
./target/release/xtask claims claim --item OUTCOME-ID --owner "Name / outcome" --path affected/subsystem --note "Acceptance; failure; next action; dependencies"
```

`status` prints JSON with `state`, `claims`, `notes_pending` and the branch
`version`. It omits a claim once it has ended: two hours after its `claimed_utc`
or latest `renewed_utc`, or earlier if its recorded `expires_utc` says so. A
recorded expiry can shorten a claim but never lengthen it. `state` is
`available` when no claims remain in that view, and `claimed` otherwise. This
is registry-wide, not per task. A claim with no readable time stays visible
because nothing shows it ended.
`notes_pending` counts the stored notes.

Link a claim to a pull request with `claim --item OUTCOME-ID --pr 123`.
Status and overlap checks hide the claim when GitHub confirms that PR is
closed or merged. This never releases the ticket. `status --include-prs`
adds a `pull_requests` array with open draft and ready PRs and their files.

`check-overlap` lists active claims and open PRs touching any supplied path.
Use `--json` for machine output and `--strict` to exit 1 on a match. By
default matches are informational. Paths match in either direction at directory
boundaries, so `./source/foo/` matches `source\foo\bar.omg` but skips
`source/foobar`. If `gh` cannot reach GitHub, a warning goes to stderr.
Claims with unknown PR state remain visible. Registry errors still fail.

`claim` requires one `--item`. It accepts optional `--board`, `--owner`,
`--path`, and `--note`; the owner defaults to `agent`. Repeat `--path`, or separate
paths with commas or whitespace, to list several files or directories you
expect to edit. Paths do not grant or refuse access. A successful
claim prints its generated `ticket`; keep it for notes and release.

For compiler work, claim the board item and note the program showing its
current state, remaining acceptance, observed failure and next action. A
sample and the compiler repairs it needs share that claim. Claim board items,
not board-file paths, so boards stay shared.

## Lifetime and notes

A claim lasts two hours. Renew it after each push. If it lapsed, `renew` from
the worktree that took it restores it under the same ticket, item, owner and
paths, and lists any live claim whose paths now overlap; check what is in
flight there before editing.

```text
./target/release/xtask claims renew
./target/release/xtask claims note --ticket TICKET --text "Outcome; acceptance; failure; next action; dependencies"
./target/release/xtask claims release --ticket TICKET
```

`claim` records the published claim in the worktree's git directory
(`omega-claim-tickets`, never committed). `renew` with no `--ticket` renews or
restores every claim that worktree took; repeat `--ticket` to name claims
instead. A claim the worktree never recorded, or recorded only by ticket,
cannot be restored.
`note` requires one ticket and nonempty text, appends a UTC-stamped note and
renews that claim. A note lasts only as long as its claim, so it is a status
line, not a record: put findings and what the next session needs in the pull
request, the commits, or the tracking GitHub issue. `release` removes the claim and forgets its ticket. Release
your claim when the original outcome completes; a checkpoint merge keeps its
owner and claim. If the session stops, first record the unfinished outcome and
handoff under [the law of completion](../../AGENTS.md#law-of-completion), then
release the lease. Expiry does not mean
the work finished or its owner stopped; check what is actually in flight
before taking it over, and never release another session's claim just for
overlap.

## Cross-stage handoffs

Send a reproducer to the stage that can fix it. Handoffs survive claim
expiry and release. Keep the returned ID until the receiving stage verifies
the fix and resolves it.

```text
./target/release/xtask claims handoff --to source/foo --repro "omega run example.omg" --reason "The lowered call loses its result" --owner "Sender"
./target/release/xtask claims handoffs --for source/foo --json
./target/release/xtask claims resolve-handoff --id ID
```

`--owner` is optional. `handoffs` lists all unresolved entries by default.
`--for` uses the same directory boundaries as `check-overlap`. The reproducer
is stored as text and never executed by the registry.

## Stored history and concurrent writes

The wire format is still `omega-claims-v1`. Every write publishes the whole
record again and drops ended claims and the notes of any ticket without a
live lease. Older writers discard unknown top-level keys, so while the
queue has entries it occupies one tagged, pathless record in `claims`.
Older status clients can display this queue marker. Updated clients show
its contents only through `handoffs`. Pruning does not rewrite the
reference's history: each earlier record is the message of an earlier commit,
so a dropped note can still be read with
`git fetch --depth=<count> origin work/claims` and
`git show -s --format=%B <commit>`. The branch continues the coordination
ref's history, so older records are its ancestors. The last record before
pruning began is commit `c5e5deebd226ac4eb3b35065eed81607c06d97f1`.

Help and malformed requests are answered before workspace discovery or Git
access. A help flag after the subcommand works too. A consumed value, as in
`claims note --ticket example-ticket --text --help`, stays ordinary text.

A valid command fetches only the registry commit the remote advertises
(`--depth=1`): each commit's message holds the whole record, and the history
has tens of thousands of them, so a full fetch could exhaust a cloud session's
memory. The history stays on the remote. Fetching that exact commit stops a
concurrent writer from changing which record the lease is based on. Only a
successful remote read that finds no registry reference starts an empty
registry. Remote read, fetch, commit-message and record-format failures exit 1;
they never report an empty registry or proceed to a write.

Claims and worktree fetches share an OS-owned lock in the repository's common
Git directory. Linked worktrees therefore update shared fetch and shallow metadata one at a
time; separate repositories do not wait. The lock is held
only for the fetch and released on return or process exit; the lock file
itself stays. The shared fetch operation disables automatic maintenance
and caps packing and indexing at one thread for that process and its Git
children. It never changes repository or global Git settings. Worktree network
access still happens before the pool-state lock is taken.
Direct Git commands and older xtask binaries ignore this lock.

A change reads the registry, creates a new Git commit whose parent is the tip
it read, and pushes it without force. The remote accepts the push only while
that tip is still current; a concurrent writer turns it into a
non-fast-forward, which Git refuses. The change is then reapplied to the newer
record on top of the new tip, up to five attempts. Exit 0 reports success, exit 2 reports an invalid
subcommand or a missing required claim/note/release argument, and reported clock
or Git failures exit 1. Claims are cooperative coordination, not
access control.

## Validation

`omega run --tests --exclude-tag host tools/xtask/build.omg` runs frozen-clock unit tests without accessing the
remote registry. They check the two-hour lease and its renewal, the cap on
recorded expiries, calendar and offset boundaries, exact expiry filtering,
keeping claims with unreadable expiry, and pruning on write.

Run the [xtask host tests](testing.md#xtask-host-tests) to exercise claim,
note and release against a local bare origin. Local temporary Git remotes also exercise absent, unreadable and malformed registries, concurrent reference updates, and fast-forward writes without contacting the shared registry.
