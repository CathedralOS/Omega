# Owner Questions

Only the two owners, Zac and Jarod, answer an entry. An owner's word in a
session is the ruling. To close an answered question at the owner's direction,
update the governing documentation or specification, point existing references
there, and remove the question from this queue in the same PR. Track any
remaining implementation work in the owning task.

Only unresolved owner-level language or architecture decisions belong here.
Settled decisions live in the specification and language guide; implementation
and deliberately deferred research live in `TASKS.md`. Questions are numbered
consecutively; pruning or adding one requires updating every repository
reference in the same change.

Question numbers are mutable queue positions, not permanent decision identities.
Code, canaries, and settled documentation must cite a stable named decision or
the governing guide section rather than an owner-question number. A settled
decision's durable identity does not change when this queue is pruned.

Psi representation and encoding design is delegated; human review is deferred
under [the current policy](source-rust/subsystems/compiler/psi/README.md#changes-to-psi).
Missing IR operations or a schema change needed for accepted behavior are
implementation work, not owner questions.

Before a proposed surface becomes an owner question, audit whether it is
implemented, whether any authored source uses it, and whether ordinary Omega
already expresses the customer. An unimplemented, unused spelling that adds no
capability beyond existing checked machines is retired rather than redesigned.
Hypothetical future utility does not by itself preserve syntax; a concrete
customer requiring a distinct capability may propose a new surface later.

Every `OWNER-BLOCKED` escalation must name an independently motivated product
requirement or credible external use case. Existing corpus use is not required.
A test, experiment, benchmark, or implementation task cannot be the sole
motivation, and machinery introduced only to support such work is removed or
kept non-authoritative rather than promoted into an owner decision.

Application ports, including Squalr, are implementation customers, not a separate
class of owner questions. Port shape, API adaptation, missing library operations,
and compiler rejections stay with the implementer under the existing contracts.
Escalate only a specific unresolved language, architecture, or trust rule, citing
the contracts that leave it open. The application may motivate that question;
its name or a workaround does not establish one. Do not ask the owner to approve
ordinary port choices or treat a workaround as permission to reduce acceptance.

Apply the same test to security machinery. Omega owns only claims it can
enforce at its actual compiler, package, and artifact boundaries. A proposal
that merely restates host operating-system, credential, transport, or operator
trust must be deleted or delegated to that owner rather than dressed as an
Omega guarantee. If the boundary or enforceable claim is genuinely ambiguous,
promote that narrow ambiguity here before adding machinery.

Bootstrap construction follows the owner's [variant mandate](bootstrap/MINIMIZATION.md).
Architecture exploration and implementation within that mandate are delegated.
Unresolved changes outside it belong in [OWNER_QUESTIONS_BOOTSTRAP.md](OWNER_QUESTIONS_BOOTSTRAP.md).
This file continues to own product-language questions.

Name the contracts checked and found silent. A question that cannot cite them
has not shown its decision is open. Specifications are organized by mechanism
while questions arrive by symptom, so the answering clause is routinely in a
document whose subject is not the question's: a containment rule sits with
activation inputs rather than with the vocabulary it confines, and an
instantiation rule sits with contract import rather than with the value class
it instantiates. A reviewer verifies those citations before the framing.

## Open questions

### 1. How should freestanding x86-64 kernels capture Ring-3 trap frames and switch contexts on interrupt or syscall entry?

**Product requirement.** Cathedral's pure-Omega UEFI kernel now boots live under QEMU/OVMF with persistent strict W^X 4 KiB kernel page tables (`W^X active`), a 7-entry Ring-0/Ring-3 GDT (`0x2b`/`0x33`), checked `iretq`/`sysretq` privilege-exit primitives, and live `fxsave64`/`fxrstor64` round-trips (`FX ready`), and Cathedral's entire kernel core (scheduler, 93-opcode syscall dispatcher, IPC, notifications, and user-task memory regions) already compiles and passes tests in pure Omega. The sole remaining language and ABI gap preventing retirement of Cathedral's Rust kernel (`source-rs/kernel/arch/isa/x86_64/interrupts/entry.S`, 156 lines) is Ring-3-to-Ring-0 trap and syscall entry with context switching: capturing an interrupted task's full CPU state (15 GPRs, 512-byte FX state, vector, error code, `CR2`, and the 5-qword hardware `IRET` frame), switching from user `CR3` to kernel `CR3`, handing that mutable frame to the kernel scheduler, and resuming a different task's saved frame and `CR3` via `iretq`.

**Contracts checked and found silent.**
- [assembly.md — Privilege and trap-frame instructions](wiki/spec/language/assembly.md#privilege-and-trap-frame-instructions) admits `mov cr3`, `iretq`, `sysret`/`sysretq`, and `fxsave64`/`fxrstor64` for privilege exits and state transitions, while stating that the kernel owns its trap-frame layout, `TSS.RSP0`, user-`CR3` trampoline mapping, and scheduler policy. It does not specify how an inbound hardware vector or `SYSCALL` enters checked Omega code with access to the interrupted registers or swaps stacks before `iretq`.
- [interrupt_obligations.md](wiki/spec/build/interrupt_obligations.md) says freestanding kernels write Ring-3 and context-switch stubs using those checked instructions alongside pending acknowledgements, but defines only two entry dispositions: returning handlers that resume the exact interrupted activation, and non-returning `OpaqueFatal` handlers that never inspect or resume the CPU frame.
- [hardware_materialization.md — Resolution and phases](wiki/spec/build/hardware_materialization.md#resolution-and-phases) forbids source-visible numeric code addresses (`Toolchain-known code identities never become source-visible numeric addresses`), so a kernel cannot populate Ring-3-callable IDT gates (`DPL = 3`, e.g. `int 0x80` / `int 0x81`) or `IA32_LSTAR` (`SYSCALL`) without a compiler-sealed symbolic entry-stub identity.
- [static_interrupt.omg](source/library/core/static_interrupt.omg) and `source-rust/subsystems/compiler/psi-to-native/targets/runtime-abi/src/static_interrupts.rs` confirm the current implementation exposes only `InstalledInterruptProtocol::Acknowledgement` (zero-argument `X86StaticInterruptArrival::enter()` returning unconditionally to the interrupted context) and `InstalledInterruptProtocol::FatalContext` (non-returning `OpaqueFatal`).

**Options.**

1. **Extend `X86StaticInterruptScope` with a trap-frame / context-switch arrival protocol plus a sealed `IA32_LSTAR` entry symbol (Recommended).**
   - Add a `StaticInterruptFrame::TrapSwitch` (or `TrapFrame`) arrival class admitting `DPL = 3` software-interrupt gates (`int 0x80` syscall, `int 0x81` yield), Ring-3 fault vectors (0..31 with `CR2`, vector, and error code), and preemptive IRQ vectors (carrying a linear `InterruptAcknowledgement in Pending` that must be settled before exit).
   - The compiler-generated arrival stub saves the 15 GPRs and 512-byte FX state onto the kernel/IST stack, switches from user `CR3` to the installed kernel `CR3` when configured, invokes the checked Omega handler with `@mutable TrapFrame` (and any `Pending` acknowledgement), receives the target task's saved `@TrapFrame` and target `CR3`, and restores target `CR3`, FX state, 15 GPRs, and `iretq`.
   - Expose a sealed symbolic entry-stub target accepted by `wrmsr` for `IA32_LSTAR` so `SYSCALL` reuses the same checked arrival contract without revealing numeric code addresses.
   - *Tradeoffs:* Keeps register/FX saving, stack-pointer switching, and interrupt-acknowledgement linearity compiler-verified with no raw `mov rsp, rax` in user source, matching `hardware_materialization.md`. Fixes one canonical trap-frame record layout in `core` for x86-64.

2. **Checked naked/bare entry stubs authored in kernel `asm` with sealed symbol materialization.**
   - Allow a kernel package with `MachineControl + InterruptControl` to declare a bare entry stub whose sealed code identity can bind into `PrivateCallbackSlot` (with `DPL = 3` allowed by the OS table validator) or `IA32_LSTAR`, while the kernel writes the entire save/switch/restore prologue and epilogue (`push` GPRs, `fxsave64`, `mov cr3`, `mov rsp, target`, `fxrstor64`, `pop` GPRs, `iretq`) in checked `asm`.
   - *Tradeoffs:* Avoids fixing any trap-frame struct in `core`, but requires extending the checked `asm` verifier to prove soundness across naked entry frames and arbitrary stack-pointer swaps (`mov rsp, target_frame`).

**Recommendation.** Option 1. It preserves Omega's boundary model (the compiler checks mechanical register/FX/stack/acknowledgement framing while the kernel owns `CR3`, `TSS.RSP0`, IDT `DPL`/IST policy, and scheduling) and directly unblocks Cathedral's pure-Omega Ring-3 microkernel without weakening checked-assembly stack safety.

