# Interrupt entry obligations

Interrupts use ordinary inbound boundary machines and
[installed external roots](external_roots.md), not a new machine kind. Target
packages choose stack and nesting, acknowledgement, state, service, suspension,
and blocking contracts. Omega checks those contracts; it does not choose
exception coverage, IST policy, masking, controllers, timer handoff, or
fatal-fault policy. Table construction and publication follow
[hardware materialization](hardware_materialization.md).

An installed fatal handler proved to never return normally does not resume the
interrupted activation. Its state plan may therefore leave interrupted, saved,
and restored sets empty, while its permitted-use ceiling still covers the full
handler closure. Generated arrival code keeps its own validation obligations;
the handler's footprint does not establish adapter effects. The admitted fatal
protocol must halt if the body unexpectedly returns and must never resume an
opaque hardware frame. This disposition belongs to the exact admitted body and
installation—calling policy or frame shape alone cannot establish it. Returning
interrupt entries keep their full save, restore, and acknowledgement
obligations.

Freestanding kernels that enter Ring 3, capture Ring-3 trap/fault/IRQ or
`SYSCALL` frames, or switch between saved user/kernel contexts and address
spaces (`CR3`) write those stubs as exact-control `asm machine` entries in
checked x86/x86-64 `asm` using
[privilege and trap-frame instructions](../language/assembly.md#privilege-and-trap-frame-instructions)
(`iretq`, `sysret`, `mov cr3`, `mov register, cr2`, `swapgs`, `wrmsr`,
`fxsave64`/`fxrstor64`), discharging each instruction's checked reach, state,
and innate linear obligations alongside any pending interrupt acknowledgement.
Omega defines no compiler-hardcoded OS `TrapFrame`, `FXSAVE64`, or
`CR3`-switch protocol in `core` or `X86StaticInterruptScope`, and IDT gate
privilege level (including `DPL = 3` software-interrupt gates such as
`int 0x80`) belongs to the OS's
[interrupt-table validation](hardware_materialization.md#interrupt-table-validation)
policy rather than being hardcoded to `DPL = 0` by the installer.

## Delivery and nesting

Every installation must cover all possible arrivals, including an
installation where every handler returns. Derive the set at each phase
from target rules, the installed routes, reachable program state and
[external conditions](external_roots.md#external-installation-conditions).
Account for synchronous faults, software entries and asynchronous sources.
A target package may cover its full exception profile or prove a narrower
set. Excluding an arrival requires evidence for the whole interval where
the exclusion is used.

Check delivery during entry, stack switches, the handler and its callees,
completion and exit. Apply mask, priority and blocking changes at the point
the architecture makes them effective. On x86, clearing IF alone excludes
neither NMI nor machine checks. A fatal disposition removes the need to
restore an interrupted activation only as described above. Account for
possible nested arrivals until the processor actually stops accepting them.

Close the [reentry checks](../language/concurrency.md#execution-contexts-and-reentry)
and [stack bounds](../resources/entry_stacks.md#domains-and-epochs) over
all permitted nesting, including reentry through a different root. Prove
that hardware and adapter writes preserve every live frame and context.
For example, two deliveries that reload the same stack top can overwrite
the first frame even if the stack has space for both. Reject unresolved
delivery, overlap with live storage or unbounded stack demand.

## Mask providers and initial authority

Interrupt-mask save/restore providers are ordinary platform packages built from
contracted target `asm` or admitted native operations. Exact compiler primitives
and entry/exit bridges stay narrowly identified where needed; an authored
`CompilerIntrinsic` locator never grants their implementation or custody.

`InterruptMaskControl::save_and_mask` takes an explicit controller-authority
value or borrow whose protected qualification authorizes that mask scope and
execution context before changing state. The returned
`InterruptMaskGuard in Active` carries the obligation and authority to restore
the prior state—it does not authorize the initial mask. Restricting Active
issuance alone cannot protect a public zero-argument masking call. Enforce
[initial-call authority](../resources/authority.md#initial-call-authority) on
every lower-level callable route as well as the public wrapper.

The provider must actually perform the checked or admitted mask transition and
prove the issued guard came from it; constructing a guard or asserting Active
proves neither hardware action nor obligation. Save and restore must share
representation, provider provenance, scope, and CPU/activation-context
relationship. Restoration consumes the matching guard and restores the exact
prior state—including initially masked and nested calls—without unconditionally
enabling interrupts or restoring unrelated state after CPU migration. For
CPU-local masks, the provider must ensure restoration runs on the originating
CPU; when protection spans an interval, placement must hold throughout,
including across preemption. Neither a matching guard nor a non-suspending call
establishes a scheduler guarantee. If parking could expose incomplete state,
keep the guard private to a scoped operation with a `suspends false` callback;
exposing raw save/restore to callers requires proving the same guarantees across
the full interval.

Package or default selection grants no machine-control authority. Configurations
lacking the demanded realization reject explicitly instead of succeeding as a
no-op. Model checks verify bookkeeping, while privileged target or emulator runs
verify that the actual mask instruction is emitted and behaves as specified.

## Enabling interrupts after x86 table publication

The bundled x86 installer verifies that maskable interrupts are disabled and
keeps them disabled while publishing the interrupt table. On success, it calls
`Work` with the mask unchanged and the table, stacks, and context still live.
If validation rejects the table, the installer returns without publishing it or
calling `Work`.

`Work`, or a callee, may explicitly enable maskable interrupts through the
target's provider by establishing both controller authority for the current CPU
and target readiness—including installed handlers and stacks for deliverable
interrupts. Lower-level instruction routes enforce the same checks. The target
architecture defines the mask transition; the target package defines kernel
readiness. Restoring a saved mask follows the
[guard rules](#mask-providers-and-initial-authority).

The installer's reach covers its own hardware operations plus the callback's
checked reach. Enabling interrupts contributes `InterruptControl` through `Work`
to the installer; work whose checked reach excludes `InterruptControl` adds no
such service. Permission to act on this CPU still comes from controller
authority.
[Static callback reach](../language/effects.md#static-callback-reach-dependencies) ·
[Privileged services](permissions.md#privileged-services)

For timer deadlock checks, match the installed timer and CPU to the interval
where that timer can interrupt the work. Publishing a table leaves the CPU mask
unchanged; an interval begins only when both mask and timer configuration permit
delivery.

## Recovering the installed context

The target package defines how an interrupt entry recovers shared context.
[Build selects providers](provider_selection.md#declaration-and-choice)
for the declared boundaries. [Domain rules](../resources/authority.md#external-roots-and-issuance)
govern who may issue the required authority. Selection alone grants no
authority and proves no fact about the active hardware configuration.

Recovery grants no additional memory access, service reach or right to
establish a domain. Check provider calls and generated accesses under the
same ownership and authority rules as the rest of the installation. Any
reachable [unsafe operation](../resources/native_borrows.md#build-admission-and-diagnostics)
still requires explicit admission for its specific capability in the
product and on every dependency edge along that path. Reject installation
if any recovery obligation remains unproved.

For each entry that uses context, including a generated adapter or a
nonreturning handler, Omega must verify that every admitted arrival recovers
the shared context of that active installation. The
[installation record](external_roots.md#admission-and-removal) must bind
the recovery steps to the owning machine and installation operation, exact
entry, selected provider, emitted code and backing storage. Check CPU placement,
access rights and lifetime through the last possible use. Account for
hardware writes, adapter and handler storage, and allowed nesting under
the [entry stack rules](../resources/entry_stacks.md). Recovery must preserve
[exclusive work state](#interrupt-work-state) and the arriving entry's
[acknowledgement obligations](#mask-and-acknowledgement-custody).

An installation need not have a timer or a distinguished gate. For example,
two device handlers may each recover the same context from CPU-local storage
if both routes satisfy these checks. Neither handler takes precedence.

If a provider uses a particular x86 gate to locate context, its plan must
identify the exact [private callback destination](private_callbacks.md#declared-native-destinations)
in that installation. Resolve it uniquely from the declared binding.
Handler names, declaration order and matching signatures cannot select it.
For example, a provider may store a control block pointer below the top of
an interrupt stack. Verify the IDT gate to be published, its interrupt
stack table (IST) index, the active task state segment and the resulting
stack address. Prove that the pointer leads to the live control block for
this installation and that no permitted frame or nested arrival can
overwrite it. Using another entry's gate to find shared context never
transfers that entry's authority or acknowledgement.
Reject an ambiguous destination or an unproved recovery path before
publication, even if the table passes its semantic validator.

## Interrupt work state

[`X86StaticInterruptScope::run_with_state`](../../../source/library/core/hardware/static_interrupt.omg)
applies the [exclusive state rule](external_roots.md#exclusive-state-during-an-installation)
to `Work::run`. The installer passes `@Context` and the exclusive
`@mutable State` to work. An interrupt handler can obtain only the shared
context for its own active installation through `view_static_interrupt_context`.
Neither the handler nor its callees may access the work state, including
through a saved alias or a nested interrupt. This also applies to completion
callbacks and generated entry code.

For example, work and a timer handler may communicate through an atomic
counter in the shared context under its declared access rules. Admission
must reject a context whose slice refers into the work buffer, even if the
handler only reads it. The installation must also keep the work loan separate
from the live interrupt table, descriptor storage and interrupt stacks.
If validation refuses the installation, work must never receive the loan.

## Mask and acknowledgement custody

`InterruptMaskGuard` and `InterruptAcknowledgement` are independent opaque
linear boundary types, each with its own target-closed
`OpaqueRepresentation<Opaque, Representation>` selected before calling-policy
evaluation. Representation choice affects neither linearity nor named
discharge, and package code cannot inspect or reconstruct either private
representation.

| Obligation | Required qualification and terminal operation |
| --- | --- |
| Saved interrupt mask | Routed `Active`; consuming `restore` restores the exact prior state. |
| Interrupt acknowledgement | Routed `Pending`; consuming `complete` settles the exact policy debt. |

Provider occurrence evidence binds exact root, installed code, provider
execution, invocation, and either control/guard/prior/masked state or
acknowledgement policy/token lineage. Equal compact IDs cannot substitute
another root's occurrence, and replayed evidence rejects. Nested mask guards
restore only the newest saved state. Deriver-owned exit requires the entry mask
state and exact completed acknowledgement. Forgotten settlement or double
completion violates linearity; active entries pin root retirement.

`Pending` authorizes one core-owned semantic acknowledgement-entry requirement.
Multiple target roots may inherit it and refine their physical plan, ABI
and bounded installation reach. Each retains its own entry identity.
Inheritance never selects a gate for [context recovery](#recovering-the-installed-context).
Installation introduces the qualified parameter. Ordinary calls require
that qualification as a precondition. Joined evidence binds requirement,
semantic and ABI positions, domain, plan, and admitted occurrence—no authored
entry marker or parameter selector substitutes for it.

## Completion effects by arrival

The platform package specifies the completion policy in the installed
entry's contract. Each case pairs a predicate over arrival origin and
controller state with an ordered sequence of required effects or an
explicit requirement for no device action. Specify the modeled location,
operation, width, operands, ordering and state transition as applicable.
The selected completion provider must satisfy this policy. Its own body
cannot define what counts as success.

The package owns routing and device protocols. The correspondence between
the declared protocol and the physical device in the selected mode is an
explicit [boundary assumption](external_roots.md#external-installation-conditions).
This includes any claim that the device requires no action. Record the
exact correspondence relied on, even if every case requires no action.
Acceptance cannot establish that program code configured that mode,
selected the right case or performed the required actions.

Use ordinary contracts, domain issuance, linear ownership and the target's
[instruction effects](../language/assembly.md#instruction-obligations)
to check these obligations. Omega checks the configured routes and proves
the implementation against the policy. No controller-specific compiler
rule or independent trust mechanism is required.

Before publication, prove that the installed routes and checked dispatch
determine exactly one applicable case for every deliverable origin and
state. A shared completion operation may serve multiple cases. If a device
and a software entry can use the same vector and require different actions,
the vector alone cannot distinguish them. Require checked evidence of the
origin or prove that the conflicting delivery is impossible. Reject a
missing or ambiguous case.

Record the cases and their dispatch proofs in the installed plan. Bind
the obligation to the exact root, provider execution, policy, invocation
that introduced `Pending` and any relevant controller instance and
configuration. A later observation may distinguish cases only if it
provably identifies the case for that arrival despite intervening actions.
Preserve that relationship across calls, nesting and any
[deferred transfer](#completion-reach-and-lifetime). An ordinary argument
or domain qualification alone cannot select a less demanding case.

On every path to settlement prove that exactly the prescribed effects
occurred for this invocation, in order and with the required multiplicity.
An earlier helper may perform an effect if its evidence reaches the consumer
under exclusive custody. A write before arrival, an unrelated register
write or an effect credited to another invocation cannot count. Account
for all accesses that can change the relevant controller state, including
aliases, raw instructions, nested handlers and calls after settlement.
Prove that none can duplicate or invalidate the action.

For example, a device interrupt may require one command while a software
entry sharing its callback requires none. The device path must issue that
command exactly once. The software path must establish the no-action case
and issue no such command. Both paths must consume their own `Pending`
exactly once. Neither a service row nor an arbitrary write proves completion.
An architectural return cannot discard an outstanding obligation. A
permitted handoff transfers exclusive custody of the same obligation and
any progress toward it. It does not count as settlement.

## Completion reach and lifetime

Mask-only restoration reaches `InterruptControl` under
[privileged services](permissions.md#privileged-services). Acknowledgement uses
a provider-neutral bounded abstract row under `MachineControl + PortIo`: PIC may
select `PortIo`, LAPIC/x2APIC `MachineControl`, and another admitted mechanism
both or empty when its contract warrants it. This upper bound grants neither
authority nor a Boolean choice algebra.

Entry and completion are distinct operation rows; matching rows neither identify
a provider nor authorize cross-provider settlement. The installed route binds
exact entry, completion operation, provider execution, policy, and token
lineage, replaying provider-selected completion reach at settlement.
Installation closure substitutes every bounded row and rejects unresolved rows;
exported callable contracts bind providers first or publish a fixed conservative
ceiling.

A deferred acknowledgement leases the installed root and controller
configuration until completion. Reconfiguration, shutdown, CPU removal, relevant
power transitions, and retirement must drain outstanding acknowledgements first.
Handing off to a bottom half must preserve exclusive custody and satisfy the
controller's completion-context requirement—there is no breakable pin or
asynchronous revocation.
