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

### Instruction families can omit implicit machine state from admission
- Category: Knowledge crossing a boundary
- Where: [Family catalog](source-rust/subsystems/compiler/psi-to-code/representations/selected-instructions/src/effects/catalog/catalog.rs#L846), [installation admission](source-rust/subsystems/compiler/psi-to-code/verification/installation-admission/src/cpu.rs#L601), [entry planning](source-rust/subsystems/compiler/psi-to-code/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/entry-planning/src/body_cpu.rs#L295), [image emission](source-rust/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/src/entries/callable_entry_transport/body_footprint.rs#L281)
- Saw: Admission adds implicit register-family state through a partial match. Both entry planning and image emission call that same match. A new family gets no extra state by default.
- Cost: Both footprints can agree while missing a control or segment clobber. Require each catalog family to declare its implicit state, including an explicit empty set, and check decoded effects independently.
- Reported: 2026-12-19, Codex, while auditing compiler stage contracts

### Connected datagram sends inherit stream limits and inconsistent socket checks
- Category: One idea, several implementations
- Where: [Windows send](source/library/system/network/platforms/windows/network_adapter.omg#L745), [Winsock staging](source/library/system/network/platforms/windows/network_native.omg#L543), [POSIX send](source/library/system/network/platforms/posix/network_adapter.omg#L739)
- Saw: For a valid unconnected socket, `send_datagram` returns `InvalidInput` on Windows and `Closed` on POSIX. Windows also routes a connected datagram through the stream helper that clamps to 16 KiB before sending. The addressed datagram path instead stages up to 64 KiB.
- Cost: A portable caller can see a different error or send just a prefix of a message. Check connection state consistently and preserve datagram boundaries. Exercise a valid unconnected socket and a 16 KiB + 1 byte connected send on both implementations.
- Reported: 2026-12-19, Codex, while checking system service selections


### Wasm and interpreter dependencies disagree with the subsystem audit
- Category: Knowledge crossing a boundary
- Where: [Wasm build](source/subsystems/compiler/psi-to-code/targets/wasm/build.omg#L18), [interpreter build](source/subsystems/interpreter/build.omg#L17), [boundary rules](tools/xtask/src/boundary.rs#L1750)
- Saw: On clean main at 768b0817db2, `xtask check-boundary` rejected eight registrations and imports involving `selected_analyses_dataflow`, `operation_operands` and `psi_wire_service_schema_wire`.
- Cost: The audit reports forbidden cross-pipeline imports even for these backend representation and Psi wire packages, obscuring new violations.
- Reported: 2026-12-18, Codex, while validating the software rasterizer
