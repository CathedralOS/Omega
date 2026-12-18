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
### The raw identity negative twin publishes opposite signed zeros
- Category: A verdict with nothing behind it.
- Where: [Raw identity negative twin](source-rust/subsystems/compiler/source-to-psi/driver/side_table_pipeline/tests.rs#L1012)
- Saw: At 16c9d9cbdfa, `mbx test --release -p source-compiler --lib -- named_issuer_and_raw_identity_contract_twins` publishes float_signed_zeros_bad.omg despite its raw identity postcondition on positive and negative zero. The fixture leaves the machine uncalled.
- Cost: The suite cannot demonstrate rejection. Check whether the machine reaches proof checking before diagnosing float identity.
- Reported: 2026-12-18, Codex, while checking generic boundary publication.

### A nested generic boundary call accepts a different domain index
- Category: A verdict with nothing behind it.
- Where: [Synthetic conformance negative twin](source-rust/subsystems/compiler/source-to-psi/driver/side_table_pipeline/tests.rs#L6324)
- Saw: At 3c456a8fd31, `mbx test --release -p source-compiler --lib -- synthetic_conformance_body_resolves_nested_generic_boundary_calls` accepts a payload tagged with Word where the selected identity requires Other. Reproduced with the boundary naming patch removed.
- Cost: A provider body can cross the generic domain boundary without the required proof.
- Reported: 2026-12-18, Codex, while checking generic boundary publication.

### Reviewing the bundled system package blocks unrelated console samples
- Category: Verifying costs more than writing.
- Where: [Callback admission](source-rust/subsystems/compiler/psi/artifact/codec/synchronization.rs#L528) and [package review](source-rust/subsystems/package-manager/review/package_change/error.rs#L37)
- Saw: At `5533d7cac049`, run `mbx xtask sample-gate --filter samples/programs/basics/text_greeting --no-cache` on Windows x86-64. Package update refuses machine 0, tag 152 in system before running the sample. The same happens for linear_drag with either Windows or Linux x86-64 selected. Direct Linux-target Psi and Windows native builds run linear_drag successfully.
- Cost: The gate cannot compare these console programs. Trace which callback applications reach package review and preserve admission checks for any executable callbacks.
- Reported: 2026-12-15, Codex, while testing linear drag.

