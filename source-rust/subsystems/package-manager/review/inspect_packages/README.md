# Package inspection

`omega packages audit [--project <dir>] [--target <name>]... [--details] [--offline] [--build-input <path>]... [--optional-build-input <path>]...`
reports the project dependency graph, exact source pins, and compiler API and
permission findings alongside the lock's accepted policy. It never accepts
changes, certifies an audit, or publishes native artifacts.

```text
inspect_packages/
├── inspect_packages.rs  transaction, target admission, policy/report joins and completion
├── sources.rs       executed source custody, review and comparison
└── report/
    ├── report.rs        bounded graph and policy presentation
    ├── policy.rs        typed policy summary and full-detail delegation
    └── policy/callables.rs  callable reach, invocation, and checked behavior
```

The [inspection transaction](inspect_packages.rs) takes a project Build session
from its caller, which runs shared source Builds and requests each target's
review in order. Each selected source Build runs once before target reviews;
review passes reuse that result without extra execution or grants. Inspection
shares the source resolver and review executor with install/update, finishes
every requested target in order, and rechecks the original project files before
returning. A failed target reports unavailable findings without hiding later
targets, while a reporting error stops further work.

With a lock, dependency requests and content stay pinned: Git may fetch a
missing recorded commit, but never refreshes branches or tags. The project root
stays editable, matching ordinary compilation. Without a lock, inspection
resolves the written graph and checks it as unaccepted source without creating a
lock.

`--build-input <path>` and `--optional-build-input <path>` select the root's
fixed input files using compilation's relative paths and capture checks. A
directory includes its subtree; list every root source file checking reads,
repeating flags as needed. The set applies to all requested targets and both
discovery and review passes, while dependencies keep their own inputs. A missing
required entry reports unavailable analysis rather than an empty policy or wider
fallback. Pass audit and compilation the same set. Inspection cannot accept
policy changes, grant restricted host access, or publish staged outputs.

`--offline` uses cached accepted Git pins and allows local sources. Missing
cached content reports unavailable fresh analysis without network access or lock
edits. Without a lock, any Git dependency requires online resolution first; a
cached branch name is not an accepted exact pin.

Without `--target`, inspection covers all accepted lock targets, or the host
target when no lock exists. Requesting a target absent from an existing lock
fails before acquisition; add new targets with
`omega packages update --target <name>`.

Default output summarizes callable reach, permissions, and assumptions;
`--details` adds the full fresh normalized policy. The lock keeps only compact
risk-bearing rows, not past API or representation snapshots, so comparison
matches those rows against the fresh report's risk rows. Accepted policy keeps
its recorded meaning even when source cannot be fetched or checked, reporting
`fresh-analysis unavailable` rather than empty capabilities. Distinct packages
with the same name keep separate source-qualified identities, edges, and
aliases, and fresh reports show root-to-package dependency paths.

Exit status:

- `0`: selected targets checked; no policy decisions needed.
- `1`: inspection or fresh checking unavailable.
- `64`: invalid command arguments.
- `3`: checking finished, but policy changes need review via install/update.

Inspection holds the project transaction lock while loading and checking
accepted state. An ordinary package command must recover any interrupted
publication first; inspection never finishes that write and leaves pending
proposals and review files untouched. Builds still run through the scoped
evaluator and may write disposable diagnostics under `build/package-manager/`,
which are deleted on return; inspection is not parse-only. Multi-target reports
are capped at 64 MiB, with source strings kept escaped.
