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
### Stage 05 misses atomic cell types used only in locals
- Category: Branch per shape.
- Where: [Atomic record registration](source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/side_table_lowering/declarations.rs#L3635) and [Wasm atomic local](source-rust/application/tests/wasm_compare_tests.rs#L1011)
- Saw: On clean `032fb84a7`, `mbx test --release -p omega --test wasm_compare_tests wasm32_wasi_simd_and_atomics_agree` stops before emission with `data declaration not lowered to RecordType`. Registration visits fields, variant payloads and signatures. An isolated local `AtomicU32` fails until an unused record field mentions the same type, then Psi and Wasmtime agree.
- Cost: Unrelated declarations decide whether a valid local cell lowers. Resolve builtin cells from the typed references for every placement, keeping user declarations distinct.
- Reported: 2026-12-17, Codex, while checking Wasm SIMD128 loops

### Exact arithmetic loses the identity of a register-backed field read
- Category: Re-deriving.
- Where: [Fragment reads](source-rust/subsystems/compiler/psi-to-code/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/src/instruction_selection/selection/structural/storage/primitive_locals.rs#L427), [copy propagation](source-rust/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/src/selected_rewrites/vector_promotion/cleanup/cleanup.rs#L2756), [operand audit](source-rust/subsystems/compiler/psi-to-code/verification/published-objects/src/fact_transport.rs#L3150)
- Saw: At `30a44272f43` on macOS arm64, pass a two-`u32` record by value and return `(pair.first % 65521u32) +% (pair.second % 65521u32)`. Selection passes an ABI register to each exact remainder without a source value ID. The image driver also loses a `u64` field read before an exact add. Both failures precede inlining and occur with aggregate sharing disabled.
- Cost: `omega build --every-validator` rejects the image driver. Preserving a typed copy at selection alone still loses the field binding during structural rewrites. Carry the field identity through substitutions and reject a different field or storage version.
- Reported: 2026-12-17, Codex, while measuring TIFF Predictor 2

### Some x86 byte copies still select AVX without a deployment guarantee
- Category: One idea, several implementations.
- Where: [Inline copies](source-rust/subsystems/compiler/psi-to-code/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/src/instruction_selection/selection/structural/views_and_bytes/byte_copy.rs#L36) and [streaming fallback](source-rust/subsystems/compiler/psi-to-code/targets/isa-x86_64/src/selected_form_encoding/byte_loops/copy_bytes.rs#L214)
- Saw: Inline copies select YMM registers based on the architecture and copy policy. The streaming fallback calls the AVX copy encoder for unaligned inputs. Both decisions bypass the feature check in bulk byte promotion.
- Cost: A deployment that guarantees only SSE can receive instructions it cannot execute.
- Reported: 2026-12-17, Codex, while checking SSE4.1 counted loops

### Stage 06 unit tests still depend on the retired cloned-tree pipeline
- Category: Zombie machinery.
- Where: [Checker fixture setup](source-rust/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/src/lib.rs#L57), [boundary calls](source-rust/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/src/tests/calls/boundaries/boundary_calls/boundary_calls.rs#L361) and [storage fixture](source-rust/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/src/storage/places/observation_tests.rs#L611)
- Saw: The test harness calls `prepare_typed_trees` and includes fixtures removed in #20204. The production checker consumes side tables. At `18d8fcbbc223`, all-target Clippy also fails on `lowering::Compilation` and the deleted fixture `tests/fixtures/calls/run/operational_contracts/main.omg`.
- Cost: `mbx test --release -p lowered-program-to-checked-program --lib` fails before running any proof tests. Port the fixtures and harness to the current pipeline while preserving positive and negative assertions.
- Reported: 2026-12-18, Codex, while verifying inline exact arithmetic and mathematical substitution reuse

### Reviewing the bundled system package blocks unrelated console samples
- Category: Verifying costs more than writing.
- Where: [Callback admission](source-rust/subsystems/compiler/psi/artifact/codec/synchronization.rs#L528) and [package review](source-rust/subsystems/package-manager/review/package_change/error.rs#L37)
- Saw: At `5533d7cac049`, run `mbx xtask sample-gate --filter samples/programs/basics/text_greeting --no-cache` on Windows x86-64. Package update refuses machine 0, tag 152 in system before running the sample. The same happens for linear_drag with either Windows or Linux x86-64 selected. Direct Linux-target Psi and Windows native builds run linear_drag successfully.
- Cost: The gate cannot compare these console programs. Trace which callback applications reach package review and preserve admission checks for any executable callbacks.
- Reported: 2026-12-15, Codex, while testing linear drag.
