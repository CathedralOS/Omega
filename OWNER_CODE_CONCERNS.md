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

### Build diagnostics lose Product references before they reach export admission
- Category: A verdict with nothing behind it.
- Where: [Resolution](source-rust/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/src/side_table/bodies.rs#L2809), [Build planning](source-rust/subsystems/compiler/build/planning/source/source.rs#L628), [lowering](source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/build_ops.rs#L233) and [Product policy](source-rust/subsystems/compiler/source-to-psi/driver/compile_product/policy/product_policy.rs#L98).
- Saw: At `4aa3191b`, Build preparation refuses all eight qualified `export_native` operands in Prism Netpbm as undeclared host names. Planning hides the spans behind a retired feature message. Lowering records a call site for the export but no executable request, and Product admission returns two empty export lists.
- Cost: Valid shared libraries cannot publish their symbols. Carry each designated declaration through [Product selection](wiki/spec/build/scoped_execution.md#selecting-product-declarations-without-executing-them) and preserve refusals. Check the positive and unknown-export cases with `mbx test --release -p omega --test foreign_shared_library_end_to_end` and verify Mach-O exports.
- Reported: 2026-12-16, Codex, while qualifying AArch64 half widening with Prism.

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
