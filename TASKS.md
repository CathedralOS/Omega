# Tasks

Concrete, closable engineering work only. Every item has a finite finish line and is deleted when verified. Standing workflows and invariants belong in [AGENTS.md](AGENTS.md), host-only verification runs belong in [Rust compiler completion](wiki/drafts/reference/rust_compiler_completion.md#pending-host-qualification-runs) (opening a concrete item here only when a run fails), and structural dead-code cleanups belong in [OWNER_CODE_CONCERNS.md](OWNER_CODE_CONCERNS.md).

Use the [sample loop](AGENTS.md#the-sample-loop) for a repair. Find Rust owners in the [compiler map](source-rust/README.md#where-code-belongs). The [bootstrap board](TASKS_BOOTSTRAP.md) owns the bootstrap implementations.

## Priority (human-set only)

## Compiler and proof closure

- **X86-EXACT-CONTROL-TRAP-ENTRY.** Implement the remaining x86/x86-64 checked-assembly and interrupt-installation pieces governed by [assembly.md](wiki/spec/language/assembly.md#privilege-and-trap-frame-instructions), [interrupt_obligations.md](wiki/spec/build/interrupt_obligations.md), and [hardware_materialization.md](wiki/spec/build/hardware_materialization.md#checked-instructions) so freestanding kernels (including Cathedral's Ring-3 trap/syscall entry) write trap-frame capture and context switches in checked `asm` without a compiler-hardcoded `TrapFrame` in `core`:
  - Realize exact-control hardware-entry `asm machine` lowering (zero uncontracted prologue/epilogue, modeled hardware arrival frame on entry, linear `InterruptAcknowledgement in Pending` discharge across modeled exit instructions).
  - Model the remaining x86/x86-64 machine-control instructions with reach, state, and linear obligations: `mov reg, cr2`, `swapgs`, full-context non-returning `iretq`/`sysretq` exits, and `wrmsr` accepting a compiler-sealed entry-stub identity for `IA32_LSTAR`.
  - Allow OS-validated `DPL = 3` (`0xee`) IDT gates in [table.rs](source-rust/subsystems/compiler/psi-to-native/pipeline/01_select/05_target-operations-to-selected-instructions/src/instruction_selection/selection/structural/interrupts/interrupt_installation_guards/table.rs) instead of hardcoding `0x8e` (`DPL = 0` only).

- **RETIRE-PROVISIONAL-ARITHMETIC-RULES.** Replace the remaining provisional proof rule (`AcceptedProofRule::FloatMeaningNormalization` in [classicality.rs](source-rust/subsystems/compiler/psi/semantics/proofs/bounded/proof/classicality.rs)) and the `cites_semantic_axioms()` / unmarked `rule_instance` fallbacks in `bounded_denotation/elaboration.rs` with checked `mathematical-kernel` theorems or proved-sound reflected decision procedures per [foundation.md](wiki/spec/proofs/foundation.md#admitting-an-arithmetic-rule).

- **SELFHOST-SAMPLE-VERDICTS.** Close the remaining source-checking disagreements between the Omega-written compiler and the Rust sample gate (baseline [audit #8468](https://github.com/CathedralOS/Omega/pull/8468)), verifying each valid partner and its negative rejection reason:
  - Form contract arithmetic from independent guards in either written order (`10u16 / v > 0 && v != 0` alongside `v != 0 && 10u16 / v > 0`), keeping a rejection control for circular or missing evidence.
  - Forward proof-only mathematical applications in clauses on unchanged arguments (matching `|extent|::no_wrap(base, length)` in `extent_no_wrap_denotation`), preserving refusal without the premise.
  - Prove byte-observation clauses over actual views (`ascii_only(@self[..])` in [text_greeting](samples/programs/basics/text_greeting), [status_report](samples/programs/systems/status_report), and UTF-8 branch/literal views), with invalid counterparts.
  - Preserve input paths containing spaces in [cli_live.omg](source/application/cli_live.omg) by reading [indexed process arguments](source/library/system/arguments.omg) instead of splitting a reconstructed command line.

- **PACKAGES-UPDATE-TIMEOUT.** Fix why `packages update` exceeds the 1,800-second timeout on [pump_network_operating_point](samples/programs/scientific/pump_network_operating_point) and [vapor_liquid_flash](samples/programs/scientific/vapor_liquid_flash), then pass both full Linux x86-64 gates against their frozen cases.

- **REMAINING-RECURSIVE-TERMINATION.** Run `mbx xtask sample-gate --source-only` to check whether any of the four unidentified recursive-cycle projects from the [0b040607 scan](https://github.com/CathedralOS/Omega/pull/8430) still fail termination, fix any that remain, and delete this item.
