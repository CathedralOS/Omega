# Chi

Chi is Omega's structured program input for code generation. A generator
can describe a machine, its contracts and its calls without generating
Omega text. Source and generated machines can belong to one product.

| Boundary | Input | Result |
| --- | --- | --- |
| Source to Chi | Authored source and the selected compilation environment | Admitted Chi after source resolution, typing, specialization and preparation |
| External Chi admission | Builder output or decoded Chi and the receiving environment | Admitted Chi or a diagnostic |
| Chi to Psi | Admitted Chi | A checked [Psi product](../terminal-psi/product.md) or a diagnostic |
| Psi consumption | An appropriately admitted Psi product | Interpretation or native compilation under the existing target and provider rules |

## Program meaning

A Chi program describes declarations, typed operations, contracts and their
origins. Its internal form carries the full meaning required after source
specialization, including mathematical declarations, conformance information,
type and domain identities, ownership, qualifications, and the selected
entry and environment. Later stages must not consult source syntax to
recover missing semantics. Source locations can remain available for
diagnostics.

The public construction surface exposes concrete machines. It supports
scalar and aggregate values, fixed arrays, slices, records and sums, typed
places, projections, moves, borrows, calls, nested machines, local matches,
terminal transitions, checked SIMD operations and secret-qualified values.
Contracts express preconditions, postconditions, reach, crash routes and
termination measures under the same rules as source. No reach is granted
by default. A generator supplies concrete applications and explicit types.
It need not implement source inference, template expansion or trait search.
The internal handoff can carry more than the public construction surface
exposes, including proof declarations.

## Composition and identity

The receiving compilation establishes the visible declarations and
signatures before resolving references between bodies. Authored and generated
machines may call one another in either direction. Cross-origin recursion,
effects, contracts and ownership are checked across the combined call graph.
A generator may define fresh local types and request references to visible
host declarations. The compiler resolves each reference in the exact selected
package, specialization and target environment. It derives layout, field
visibility, invariants and multiplicity from the owning declaration.

A display name, matching layout, numeric handle or producer-supplied schema
alone cannot establish nominal identity or access. Reject missing, stale,
ambiguous, mismatched and inaccessible references. A generated call to a
host service needs the same [Build selection](../build/declarations.md)
and authority as a source call. An import grants no authority by itself.

## Admission and checking

Builder output and decoded bytes are untrusted, including output from a
bundled library or an accepted Build. Admission validates structure, scope,
references, types, contracts, control flow and operation eligibility against
the receiving environment. The compiler alone establishes admitted Chi.
It may reuse the facts it already established on the source path. Admission
is specific to the validated program and environment. Changes invalidate
the affected facts. Callers cannot mutate admitted storage during its use.

Admitted Chi is eligible for lowering. It carries no verdict of safety or
authority to execute. One shared lowering derives the storage relationships,
loans, cleanup and restoration edges, operation history, witnesses and proof
obligations required by the program. Producers cannot supply trusted
establishment facts, suppress checks, choose which obligations exist or
mark them discharged. The lowered-form checker is the sole verdict before
Psi publication. Apply the same [proof rules](../proofs/contracts.md) to
each input path.

For example, a generated load of `bytes[index]` from a shared byte slice
can declare `index < bytes.length` as a precondition. The compiler must
justify the load and enforce the precondition at every call or entry.
A mask alone supplies no fact about the actual slice length. If the bound
cannot be established, checking refuses publication. A shared loan cannot authorize a write through
that slice, even for an in-bounds index.

A refusal identifies the responsible declaration or operation and the
violated rule or unresolved obligation. Preserve source spans or generator
origins, such as a guest instruction address and operation index, where
supplied. Report a malformed artifact at its offending input position when
no operation exists. Origins have no authority.

## Storage and interchange

The [toolchain interfaces](../packages/toolchain.md#compiler-libraries)
support construction in caller-provided storage and borrowed, read-only
consumption for the lifetime of the input. A normal source build requires
no Chi serialization, duplicate whole-program representation or redundant
admission pass. The compiler may release storage after its last dependent
use. [Compiler storage rules](../build/compiler_storage.md) apply.

An explicit, optional versioned wire format carries the public construction
vocabulary for exchange between tools and standalone reproducers. It need
not encode every private source construct. Encoding a program outside that
vocabulary must report the unsupported construct. Never silently drop it.
For representable input, round trips preserve operations, contracts, origins
and import requests. Encoding is deterministic for the same ordered input
and version. No process address, live compiler handle, admission decision,
trusted witness or capability crosses the wire.

Decode the exact supported schema. Reject incompatible versions, bad tags,
malformed lengths, invalid references and trailing data. Check ranges and
arithmetic before accessing or allocating from declared lengths. Resolve
imports anew and apply the same external admission rules as for in-memory
construction. Pre-release revisions may change the encoding together with
its producers, consumers and test vectors. No compatibility decoder is
required.

Chi is independent of the [standalone source request](../build/compiler_request.md).
It creates no executable, loading or replacement authority. Existing
[component publication](../build/component_publication.md) and
[executable installation](../build/executable_installation.md) rules still
govern execution.
