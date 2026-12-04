# Machine-state realization evidence

Evaluated [call and state plans](calling_plans.md) define the public boundary
contract. Actual register and machine-state use is evidence about one provider
artifact, not an extra caller contract.

## Final-artifact obligation

Instruction selection, allocation, and emission must honor the state ceiling
across the entire final program—including inlined or specialized code, thunks,
veneers, stubs, and admitted indirect leaves:

```text
actual_transitive_footprint ⊆ permitted_transitive_use
actual_clobbers ∩ unsaved_interrupted_state = ∅
```

The backend accounts for every emitted instruction from its target specification
or checked-assembly catalog entry, covering operand loads, stack, flags, and
control transfers. Unknown instruction effects reject. Generated entry and exit
code must account for register reads and writes, stack and instruction-pointer
use, and calling the target body. The entry ceiling covers this wrapper code and
its synchronous callees; preservation depends on the clobbered subset.

The compiler may vary register allocation within those bounds, and contextual
specialization may emit a callee under a tighter ceiling without a generic type
parameter. Static and dynamic code obey the same limits. The trust report
separates effects derived from checked code from claims admitted for opaque
providers.

<a id="certificate-and-replay"></a>
<a id="final-artifact-validation-placement"></a>

## Native emission and backend testing

The native backend enforces these constraints while constructing the image—for
example, resolving branch targets and picking a fitting displacement. When
`omega build` produces a native executable, it publishes the emitted bytes
directly; publication and artifact identity never depend on a second pass or its
digest.

Backend regression tests check observable behavior or format rules against an
independent expectation. For example, a static Linux arm64 image must lay out
load segments so a 64 KiB-page kernel can map them separately; the
[ELF regression test](../../../source-rust/subsystems/compiler/psi-to-native/pipeline/15_objects-to-image/image-elf/src/static_executable/tests.rs#L54)
checks emitted headers even on smaller-page hosts. CI runs these in the backend
test suite. Keep a heavier test helper only when it catches a bug a simpler
assertion or execution test would miss. Whole-image replay stays outside build
validator options and is not a per-PR CI gate.

A receiver granting execute permission applies its own
[installation checks](executable_installation.md#placement-lifecycle) to the
actual placement.

## Exit realization

Return-control evidence must match `CallPlan::entry_control`, and restored state
must match `StatePlan`. Opaque providers supply accepted claims under a
root-reported trust receipt or adequate-hardware-isolation receipt. Missing,
unreported, or mismatched evidence rejects before provider execution forms.
