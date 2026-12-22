# Compiler integration CI

A pull request merges by squash once its `admission` check passes.
[Landing](../../wiki/development/landing.md) is the author procedure; there is
no merge queue. No workflow builds, tests or lints the compiler: heavy checks run on
the LAN VMs ([AGENTS.md](../../AGENTS.md#heavy-checks-run-on-the-lan-vms)).

## Admission

[Admission](../../.github/workflows/admission.yml) requires the shared
specification under `wiki/spec/`. It checks Omega run examples in Markdown
and Omega source, and checks the arguments passed by application integration
fixtures for retired selectors.

## Branch cleanup

`.github/workflows/branch-cleanup.yml` deletes stale branches; it runs only
when started by hand (Actions, Branch cleanup, Run workflow) and by default
only reports. Uncheck `dry_run` to delete. It exists because cloud agent
sessions cannot delete refs. `./target/release/xtask branch-cleanup`
(`tools/xtask/worktree/branch_cleanup.omg`) holds the rules: it
keeps protected branches, branches with an open pull request and branches
newer than `min_age_hours`, and deletes a branch whose merged or closed pull
request still ends at its tip, or whose tip is already in main. Branches with
unmerged commits and no pull request are deleted only with
`include_unmerged_no_pr`. The run summary and uploaded artifact list every
branch by category.

## LAN VM advisory and qualification runs

No GitHub Actions workflow uses self-hosted runners. Advisory cross-revision
complexity reports run via `./target/release/xtask vm complexity` or the pure-Omega
[complexity runner](../complexity/README.md) (`tools/complexity/build.omg`),
and Wasm/Psi differential qualification runs on the LAN VMs through
`./target/release/xtask vm qualify` under `~/omega-agent/bin/vm-heavy`.

## Administration

Branch and ruleset protection for `main` lives in GitHub repository settings,
not in this directory. Before applying a ruleset, list the existing ones (for
example with `gh api repos/:owner/:repo/rulesets`) and update the named ruleset
instead of creating a duplicate. Configuring rules needs admin access; opening
and merging pull requests needs only write access. Only the owner or an admin
changes protection; an author must not change it to get a pull request merged.
