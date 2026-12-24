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

### `checked_calls_after_nested_inlining` pins deleted Stage-02 call-inlining provenance and stale marker-328 `checked.psi`
- Category: Tests that pin the bug
- Where: `source-rust/subsystems/compiler/psi-to-code/tests/physical_publication/call_paths.rs:297` and `source-rust/subsystems/compiler/psi-to-code/tests/fixtures/physical_publication/positive/call_paths/checked.psi`
- Saw: `checked.psi` still carries semantic format marker 328 (current is 329 after `#27191`), and even when re-emitted at marker 329, `call_paths/placement.rs` and `call_paths.rs` assert the deleted Stage-02 `call_inlining.rs` provenance shape (root-wrapper `CopyI64` ordering, `CallSiteOwner::Operation(root)`, and non-empty `inline_path`), whereas `#26505` moved `SelectedAcyclicCallInlining` to Stage-01 `abstract_inlining.rs` (`inlined_origins`, fresh synthetic `OperationId`s, and empty `inline_path`).
- Cost: Fails `native-compiler` lib tests even after restoring `--all-targets` compilation, and either hides missing `inline_path` propagation from Stage-01 `abstract_inlining` or leaves a retired Stage-02 expectation in the suite.
- Reported: 2026-12-24, Antigravity, while restoring `native-compiler` `physical_publication` test compilation after the `MachineRows` SoA refactor
