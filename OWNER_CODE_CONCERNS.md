# Code Repair Queue

Agents fix obvious code-quality and architecture defects without waiting for
the owner. This queue lists concrete structural problems found outside an
agent's current repair, so another agent can fix, validate and land them. An
entry is neither a new language rule nor a reason to stop the current work.

Use [OWNER_QUESTIONS.md](OWNER_QUESTIONS.md) only for truly unsettled language or
high-level architecture choices. Apply the existing
[architecture rules](AGENTS.md#conventions-and-workflow) directly; wide scope,
conflicting edits and difficulty need no decision. Plain missing functionality belongs in its existing outcome in
[TASKS.md](TASKS.md), not here. Refusing with "not implemented yet" fails
closed; it is not an unsound acceptance.

## How to add one

Add an entry when something would mislead the next agent, or when fixing it
properly reaches beyond the crate you are in. An ordinary bug, a style
preference, or anything you can repair inside your own task does not belong
here: just fix it.

The best time is your first hour in an area, before you have your own change to
defend. Name the broken mechanism and what it costs, not a speculative
framework or a list of unimplemented features.

- Add the entry at the top of the list under "Entries"; the list is flat, newest first.
- Name one category from the list below on its `Category` line.
- Keep it to the lines of the template. Link the file and line.
- Add it in the pull request you are already landing; never open one for it.
- Merge overlapping reports into one entry for the defect that remains. If an
  active `TASKS.md` item already owns the repair and its acceptance checks,
  add the structural evidence there.
- Whoever fixes it removes the entry when the fix lands. Remove a stale report
  after checking that its code or premise is gone; keep no log of finished
  work, and do not mistake deleting a report for implementing its feature.

```markdown
### <one line naming the concern>
- Category: <one of the ten below>
- Where: <path:line, crate, or tool>
- Saw: <what is there, concretely>
- Cost: <who it misleads or what it makes expensive>
- Reported: <date>, <agent>, while <what you were doing>
```

## Categories

**Structure**

1. **One idea, several implementations.** Your fix had to be applied in more
   than one place to work.
2. **Knowledge crossing a boundary.** A stage imports something other than its
   input representation, its output representation or a foundation crate.
3. **Branch per shape.** Logic keyed on where a value sits (local, field,
   parameter, match arm) instead of what it is.
4. **Re-deriving.** A later stage recomputes what an earlier one knew, or a
   stage checks its own output again.
5. **Too big to read.** You had to search the file because you could not read
   it.

**Honesty**

6. **A verdict with nothing behind it.** Something is accepted by default, by
   a fallback, or because a lookup returned nothing.
7. **Tests that pin the bug.** A fixture that would still pass if the feature
   were broken, or a check that quietly stopped running.
8. **Zombie machinery.** Code that only tests call, a retired path that still
   receives input, a fallback nobody can remove.

**Direction**

9. **The documents disagree.** You can cite a rule for either answer, or a
   document approves code that is decaying.
10. **Verifying costs more than writing.** You waited longer than you worked.

## Entries

### The fact transport audit requires a standalone function after call inlining
- Category: Verifying costs more than writing.
- Where: [Selected function inventory](source-rust/subsystems/compiler/psi-to-code/verification/published-objects/src/fact_transport.rs#L405) and [resident descriptor fixture](source-rust/application/tests/fixtures/simd/positive/resident_descriptor_edges/build.omg#L7)
- Saw: With the unmodified compiler at `b62ed3e73a1f`, `omega build --offline --every-validator --target linux_x86_64 source-rust/application/tests/fixtures/simd/positive/resident_descriptor_edges/build.omg` reports 11 violations starting with a missing selected function for machine 2. Disabling only `SelectedAcyclicCallInlining` passes all validators. The macOS Arm64 forwarded_views_record_result fixture shows the same split.
- Cost: The audit needs evidence that every removed callee survives in its callers to distinguish intentional inlining from lost facts. Omitting the inventory check would hide real losses.
- Reported: 2026-12-15, Codex, while validating loop-invariant vector loads.

### Omega compiler and interpreter imports cross the enforced package boundaries
- Category: Knowledge crossing a boundary.
- Where: [Build](source/subsystems/compiler/build/build.omg#L9) and [interpreter](source/subsystems/interpreter/engine.omg#L35)
- Saw: With the Omega sources and boundary rules at `8a8247a6444`, `mbx xtask check-boundary` flags 204 imports and dependency registrations across 65 files, including Build importing source custody and the interpreter importing compiler work records.
- Cost: The repository check cannot distinguish a new violation by exit status until the existing package edges conform to the rules.
- Reported: 2026-12-15, Codex, while qualifying optimizer proof lineage.

### Reviewing the bundled system package blocks unrelated console samples
- Category: Verifying costs more than writing.
- Where: [Callback admission](source-rust/subsystems/compiler/psi/artifact/codec/synchronization.rs#L528) and [package review](source-rust/subsystems/package-manager/review/package_change/error.rs#L37)
- Saw: At `5533d7cac049`, run `mbx xtask sample-gate --filter samples/programs/basics/text_greeting --no-cache` on Windows x86-64. Package update refuses machine 0, tag 152 in system before running the sample. The same happens for linear_drag with either Windows or Linux x86-64 selected. Direct Linux-target Psi and Windows native builds run linear_drag successfully.
- Cost: The gate cannot compare these console programs. Trace which callback applications reach package review and preserve admission checks for any executable callbacks.
- Reported: 2026-12-15, Codex, while testing linear drag.

### Preserving a file timestamp can leave the compiler build identity stale
- Category: A verdict with nothing behind it.
- Where: [Cargo input watches](source-rust/subsystems/compiler/foundation/compiler-identity/build.rs#L64) and [checksum freshness](.cargo/config.toml#L26)
- Saw: On Windows at `af1241737285`, add `tests/identity-rebuild-control.txt` under `compiler-identity` with bytes `alpha`. Run `mbx build --release -p compiler-identity`, replace the bytes with `bravo`, restore the original modification time and repeat. The second build compiled zero units and retained the same `compiler-identity.bin`. Adding and removing the file both triggered builds.
- Cost: A build can keep identifying earlier input bytes after a timestamp-preserving edit. Check the build script freshness decision in the pinned build tools before reducing the watch list.
- Reported: 2026-12-14, Codex, while measuring release compiler construction.

### A domain with the wrong owner reaches lowering as a missing theory
- Category: Verifying costs more than writing.
- Where: [Stage 05 domain lookup](source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/read/typing/types/domains.rs#L130)
- Saw: With `data Workspace { count: u64; }` and `domain Other::Storage;`, `size_of::<|run|::Run<Workspace in Other::Storage, Workspace>>()` reports an internal error on the debug and alpha.5 compilers. Declaring and using `Workspace::Storage` or generic placement passes.
- Cost: The error hides the mismatched domain owner in a generic application. A hosted CLI build spent 92 seconds reaching it. Diagnose the operand at its source span before lowering.
- Reported: 2026-12-14, Codex, while connecting hosted Build selection.
