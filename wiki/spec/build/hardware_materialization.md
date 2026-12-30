# Symbolic hardware materialization

Runtime-known addresses are plain data requiring separate
[backing authority](../resources/memory.md). Toolchain-known code identities
never become source-visible numeric addresses. A closed symbolic vocabulary
separates sealed data symbols from entry-stub identities, and normalized layouts
place those sources—including split fragments—without user address arithmetic.

## Resolution and phases

Each source declares its consumption phase and resolves at the latest legal
phase: fixed-image layout, native relocation, loader relocation, or a generated
runtime writer. Fields consumed by the loader before Omega runs must fit native
relocations; post-handoff tables may use a runtime writer.

Materialization plans bind range, alignment, consumption phase, machine regime,
and scoped artifact-installation authority. Policy and layout alignment must
agree, and concrete-site validation checks the full occupied range before use.
Valid layout alone grants none of those authorities.

## Generated writers and publication

The compiler derives checked writers from normalized layouts and sealed sources.
A writer receives one mapped, pinned, writable, unpublished placement and a
resolver restricted to the admitted artifact. It validates placement and
resolves each sealed target once before writing fragments directly, exposing
neither numeric entry addresses nor arbitrary-offset writes. Target lowering
keeps the complete plan, placement, source identities, final-content validation,
and derived footprint; compact report or cache keys grant no authority.

Failure establishes no consumer value, and partial bytes never become
hardware-visible just by occupying storage. Publication is atomic; writers need
not transactionally restore original bytes. Before observation, consumer
validation compares complete current bytes against exact writer output—compact
digests cannot bridge that join.

Consumer packages define their semantic validators and established values. For
an IDT, the OS checks admitted roots, selectors, gate kinds, privilege, IST
choices, reserved bits, and canonical base and limit. Layout validity never
establishes hardware-table admissibility, and these policies are not compiler
types.

Materialization and installation carry separate authorities and receipts:

- Writers may write the destination and query their sealed resolver, but cannot
  publish a table.
- Installers require the consumer-established value and independent publication
  authority, but cannot manufacture bytes. They record
  [external roots](external_roots.md) before the checked publication instruction
  makes them reachable.

Shared establishment, content, and linearity machinery does not imply a
universal hardware-table or executable typestate algebra.

## Interrupt-table validation

[`StaticInterruptTableValidation::validate`](../../../source/library/core/hardware/static_interrupt.omg)
declares `reaches none` and no crash routes, returning a Boolean satisfying
`Valid(result, table)`. A policy-justified `false` causes
`X86StaticInterruptScope::run` to return `false` without publishing the table or
calling its work callback; the caller decides whether that refusal is fatal. A
`true` result permits remaining publication checks without establishing
materialization or installed-root admission. For entries that use shared
context, admission also checks [how each entry recovers that context](interrupt_obligations.md#recovering-the-installed-context)
under the hardware configuration that will be published.

Selected validators must prove the policy relation for both outcomes; turning a
failure into `false` does not satisfy it. Under
[guarded crash rules](../language/effects.md#guarded-crashes), potentially
trapping operations are legal only when admitted inputs exclude their trap. Any
remaining `Trap` route fails conformance even though the enclosing scope permits
`Trap` for its work callback and invocation-sequence exhaustion; scope ceilings
never widen the validator's contract.

Executable validation carries no termination promise: logical `Valid` keeps its
termination requirement, while executable `validate` opts out with
`terminates?`.

## Bootstrap safety

Ruling out deterministic software faults in a post-firmware writer requires
mapped, pinned, writable destination and stack memory, WCSU provisioning,
checked offsets and fragment tiling, admitted CPU support, and bounded work. The
writer must exclude suspension, blocking, allocation, dynamic dispatch, and
unsupported instructions. Any reliance on the absence of NMI, machine
checks or physical failures during bootstrap requires explicit
[external installation conditions](external_roots.md#external-installation-conditions).
Check later delivery separately under the installed configuration.

## Checked instructions

[Checked assembly](../language/assembly.md) owns source syntax, block assertions
and clobbers, instruction requirements, regime changes, and control flow.

Checked target `asm` admits x86/x86-64 machine-control, privilege-transition,
address-space, and FPU-state instructions (`iretq`, `sysret`/`sysretq`,
`mov cr3`, `mov register, cr2`, `swapgs`, `wrmsr`, and `fxsave64`/`fxrstor64`) under
explicit compiler-checked reach, state, and linear-obligation contracts rather
than hardcoding an OS trap-frame layout in the deriver (see
[privilege and trap-frame instructions](../language/assembly.md#privilege-and-trap-frame-instructions)).
Sealed entry-stub identities materialize into OS-validated tables (including
`DPL = 3` IDT gates certified by the OS table validator) and into modeled MSR
writes such as `wrmsr` for `IA32_LSTAR` without exposing numeric code
addresses. Provider-only checked `lidt` requires consumer CPU and table
publication authority and accounts for its descriptor read, scratch clobber,
state change, and reach. The compiler owns each instruction's architectural and
linear contract, not the OS's IDT, trap-frame, or scheduler lifecycle; the
backend accounts for its
[machine-state effects](machine_state_evidence.md) during realization. Prebuilt
foreign code uses provider admission.
