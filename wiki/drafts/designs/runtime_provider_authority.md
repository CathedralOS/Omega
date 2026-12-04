# Runtime providers and pre-call authority

Ratified 2026-11-12 as `sealed-runtime-providers`. Task runtimes and interrupt
providers are ordinary packages using compiler-backed activation primitives,
contracted target instructions, and admitted native boundaries. Callers must
prove authority before calling — even at the lowest dangerous primitive. A task
handle or mask guard returned afterward never grants retroactive authority.

Rules live in [task activation](../../spec/build/task_runtime.md#runtime-providers-and-call-authority),
[interrupt obligations](../../spec/build/interrupt_obligations.md#mask-providers-and-initial-authority),
[initial-call authority](../../spec/resources/authority.md#initial-call-authority),
and [sealed bindings](../../spec/build/foreign_bindings.md#sealed-compiler-intrinsics).
They finish [owned-activation design](owned_activations.md) rather than adding
a second runtime model. No implementation, hardware test, or compiler run is
claimed here.

## Responsibilities and evidence

| Responsibility | Owner |
| --- | --- |
| Activation lowering, preservation, plan checking, control transfer | Exact compiler-backed primitives. |
| Runtime queues, scheduling policy, pools/capacity, task lifecycle | Ordinary selected runtime packages. |
| Interrupt mask transitions, exact saved state, restoration | Ordinary platform providers using checked target operations. |
| Implementation selection and admitted external assumptions | Existing Build/provider and package-boundary machinery. |
| Caller authority over a specific runtime or controller | Explicit qualified inputs, checked provenance, existing access rules. |

"The compiler provides" states a responsibility to build, not finished code.
Cataloging core task startup requirements supplies no scheduler and makes no
authored provider compiler-backed. A generated activation descriptor grants no
stepping control, allocates no memory, and does not prove a runtime finishes
work.

Runtime packages use the public activation protocol, never private frame
layouts or raw continuation addresses. Add missing primitives only for specific
operations while keeping the surrounding package in ordinary Omega — no blanket
compiler escape hatch.

## Protecting initial calls

Startup takes an explicit runtime-authority value or borrow; mask saving takes
an explicit controller-authority value or borrow. The compiler checks
qualification, provenance, and instance match before the call. Type and domain
names are library choices, not keywords; reuse runtime/controller handles where
suitable.

Restricting guard creation does not restrict who calls the creator. Every
dangerous entry needs its own input check — a public zero-input masking call
cannot be secured merely by restricting its output. Use `AccessPlan`, exact
`Issuance::Only` routes, and checked preconditions. An unrestricted Authorized
domain, equal fields, or linearity alone grants no provenance.

Every callable low-level path needs matching authority or must be unreachable
outside a checked restricted path. A guarded wrapper over an unguarded core or
native primitive fails this rule. Admitted entries establish initial authority
and checked helpers delegate it within scope — no endless token-minting chain.

Provider selection, shipped defaults, and `reaches` grant no caller authority.
Foreign admission binds actual behavior and resources to an exact contract;
provider selection requires checked conformance.

Authority and capacity are separate. `start` reserves backing and takes
ownership before running; `try_start` may fail and returns unconsumed inputs.
Authority handles never create storage. Startup and lifecycle must agree on
runtime, activation, storage ownership, and settlement — forged `Task` records
or matching IDs are not real lifecycle handles.

## Masking and restoration

The provider executes the actual mask change under the target's admitted
instruction or native contract and ties the guard to the real prior and masked
states; type qualification cannot replace the instruction. Save and restore
match on representation and provenance: restore consumes the guard, respects
nesting, and restores the exact prior state, including already-masked states
(unconditional enable is wrong).

Mask scope and CPU/activation affinity remain contracted; moving a guard cannot
authorize restoring it elsewhere. Normal carry, opaque-type, linearity, and
entry/exit rules apply. Migrate old core source from retired issuance syntax to
access plans without treating its zero-input bootstrap signature as complete
authority.

## Two independent delivery obligations

1. Reject ordinary packages claiming fake compiler backing while keeping sealed
   primitives exact. Replace stubbed numeric/worker operations with real checked
   bodies where contracts permit; device/runtime leaves need real providers or
   explicit unsupported errors, never invented foreign symbols.
2. Ship runnable providers with real authority checks and coherent lifecycles.
   Rejection tests and activation plans alone do not finish this; drop fake
   runnable claims while building the runtime.

Compiler tests may check declarations or activation plans without running a
scheduler, but never present unrealized providers as working. Root profiles may
select default packages — no universal provider is needed. Unsupported requests
must fail, never return a no-op, fake guard, or dummy task.

## Acceptance

- A real selected runtime starts work and returns its result, with startup and
  `TaskLifecycle` agreeing on instance, activation, and ownership.
- Suspending/resuming preserves backing, carried values, loans, and exclusive
  stepping ownership (inline completion does not test suspension). Failed
  `try_start` returns unconsumed arguments/resources without forging a task.
- Calls to a valid provider reject when authority is missing, forged,
  unrestricted-label, wrong runtime/controller/context, duplicated execution
  ownership, or forged task/guard fields; authorized calls work.
- Direct low-level core, native, or control-transfer calls cannot bypass
  wrapper authority; test every exposed low-level path.
- Valid authority with insufficient backing cannot make `start` succeed.
  Storage plans stay explicit — no ambient allocation or inferred capacity.
- Interrupt tests on privileged targets or emulators verify mask change, exact
  restoration, initially masked state, and nested save/restore. Missing
  authority fails before masking; wrong representation/provenance, double
  restore, and bad context moves stay rejected.
- Keep model-only tests separate from hardware execution; never report
  planning/typechecking as a hardware pass.
- Ordinary packages gain no compiler backing by copying intrinsic names,
  signatures, files, or retired `CompilerIntrinsic` syntax; exact core
  primitives stay recognized.
- Audit `task_runtime_machine_selection_compile`,
  `task_runtime_provider_contract_narrowing`, `interrupt_table_canary`,
  `intrinsic_machine_param`, `rootless_numeric_provider_*`, and
  `device_extent_access` by real purpose: keep positive tests, add honest
  rejection tests, and ship real providers.
- Source checking, Psi interpretation, native lowering, and foreign admission
  agree on semantics and authority without new keywords, extra permission
  subsystems, or assumed-binding exemptions. This changes no fixture or ledger.
