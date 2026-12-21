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

### Run custody assumes every address occupies 64 bits
- Category: Re-deriving
- Where: [address_scalar](source-rust/subsystems/compiler/psi/semantics/src/storage/activation/run_custody.rs#L543) and [Extent](source/library/core/memory/extent.omg#L23)
- Saw: The shared Psi contract recognizes an address by testing for 64 integer bits. The library uses target-sized `address` for the base and `u64` for length.
- Cost: Adding a `wasm32_wasi` entry to `registered_run_slice` fails in both Psi and native admission before target lowering. The same test passes on `wasm64_wasi`. Check the admitted address carrier independently from the count width.
- Reported: 2026-12-21, Codex, while verifying Wasm run lowering

### A live run can lose its element's loan on initialization
- Category: A verdict with nothing behind it.
- Where: source-rust/application/tests/fixtures/collections/run_cells/loan_conflict.omg:5; source/library/core/memory/run.omg:171.
- Saw: With the run_cells host and support (as in tests/library/run_cells.rs), append loan_conflict.omg instead of loan.omg. On 37f3c20ee4599 Psi accepts writing 11 to the lender while the run holds a shared loan and exits 11 through the extracted reference.
- Cost: The owner can change the borrowed value before extraction. Preserve the lender through the access outcome and live cell; require a loan-conflict diagnostic for this input alongside the valid loan transfer.
- Reported: 2026-12-20, Codex, while retiring the growable vector.

### Forwarding a mutable sample slice through a provider loses the access frame
- Category: Branch per shape.
- Where: [operation permissions](source-rust/subsystems/compiler/psi/semantics/src/structural/declarations/structural_qualifications/operation_permissions/operation_permissions.rs#L3060), [PCM](source/library/audio/pcm.omg).
- Saw: In NativeInput::read and its ALSA provider, change pointer: u64 to samples: @mutable [i16], require samples.length > 0 and frames <= samples.length, and take the address in the adapter instead. Building the audio/run/stream fixture for linux_x86_64 reports an internal error: a helper's memory accesses are unresolved in read.
- Cost: A checked provider cannot keep the slice loan through the last call; the library must lower to an address earlier.
- Reported: 2026-12-20, Codex, while testing ALSA capture.

### Restored bundled packages can reach product opening without a planning source
- Category: Verifying costs more than writing.
- Where: [project_build.rs:244](source-rust/subsystems/compiler/build/project_build.rs#L244), [package-manager project.rs:173](source-rust/subsystems/package-manager/project/project.rs#L173)
- Saw: `omega build --target linux_x86_64 source-rust/application/tests/fixtures/linux_window/run/portable/build.omg` repeatedly refused “restored bundled Build has no live planning source” with the existing worker-78 `OMEGA_CACHE_DIR=target/xfinal` after selection/paste builds. The input fixtures failed there too. Fresh caches passed cold, warm, sequential and concurrent builds; the offending cache creation sequence is unconfirmed.
- Cost: Reusing a cache can break valid projects. Replan when restoration cannot support the requested product opening; preserve admission checks.
- Reported: 2026-12-20, Codex, while checking Linux clipboard transfers.

### Native selection refuses an inline zero record with a nested u128
- Category: Branch per shape.
- Where: [clear_plan_outputs](source/subsystems/compiler/build/manifest-planner/manifest_planner.omg#L2101), [instruction selection](source-rust/subsystems/compiler/psi-to-code/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/src/instruction_selection/selection/model.rs#L46).
- Saw: In a linux_x86_64 comparison, assign `output.record = Record { .. }` through a mutable view with `Record [copy] { count: u64; selections: Selections; }` and `Selections [copy] { mask: u128; }`. Reading back the cleared count fails native staging with `SourceCustodyMismatch`. Changing only the mask to u64 or assigning a zero-initialized local passes both engines.
- Cost: Callers must know the widths inside a nested record to choose a working reset expression. Test both forms through instruction selection.
- Reported: 2026-12-20, Codex, while clearing failed manifest plans.

### Field-entry assignments collapse to a flag before access policy publication
- Category: A verdict with nothing behind it.
- Where: [policy.rs:325](source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/views/policy.rs#L325), [views.rs:126](source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/views.rs#L126), [qualifications.rs:698](source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/publication/qualifications.rs#L698).
- Saw: The policy reader records writes to `plan.fields` and `field_count` as `has_field_entries`, but view selection tests observations alone. The saved UEFI handoff's runtime table domain has no operation rules despite 14 explicit read-only entries.
- Cost: The shared loan prevents writes here, but a downstream consumer cannot distinguish these field restrictions from a plain marker. Preserve the evaluated entries through publication and check a denied read alongside an allowed sibling on the same layout.
- Reported: 2026-12-19, Codex, while reopening the UEFI handoff artifact.

### Instruction families can omit implicit machine state from admission
- Category: Knowledge crossing a boundary
- Where: [Family catalog](source-rust/subsystems/compiler/psi-to-code/representations/selected-instructions/src/effects/catalog/catalog.rs#L846), [installation admission](source-rust/subsystems/compiler/psi-to-code/verification/installation-admission/src/cpu.rs#L601), [entry planning](source-rust/subsystems/compiler/psi-to-code/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/entry-planning/src/body_cpu.rs#L295), [image emission](source-rust/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/src/entries/callable_entry_transport/body_footprint.rs#L281)
- Saw: Admission adds implicit register-family state through a partial match. Both entry planning and image emission call that same match. A new family gets no extra state by default.
- Cost: Both footprints can agree while missing a control or segment clobber. Require each catalog family to declare its implicit state, including an explicit empty set, and check decoded effects independently.
- Reported: 2026-12-19, Codex, while auditing compiler stage contracts
