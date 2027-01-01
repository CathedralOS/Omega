# Constants

A top-level `const` declaration has two forms. The presence of an ordinary
parameter list determines which rules apply, even when the list is empty.

```omega
public const PAGE_SIZE: u64 = 4096;
const EfiStatus::SUCCESS: EfiStatus = EfiStatus { code: 0 };
const page_size() -> u64 = 4096;
```

- A value constant such as `PAGE_SIZE` requests compile-time evaluation.
  An explicit value type follows `:`.
- A [mathematical definition](../proofs/mathematical_bindings.md#named-mathematical-definitions)
  such as `page_size()` names a checked symbolic term. Its result type follows
  `->`. Declaring it requests no evaluation, even for a concrete result type.

Use `let` for local bindings. Generic `const` parameters follow the
[value binder rules](generics.md#value-binders-and-const-requirements).

## Value constants

The rules below apply to value constants. Declare an immutable compile-time
value at package, module or type scope outside a `data` body.

Constants are not fields and add nothing to `size_of::<Value>()`. A constant's full
type must be recursively copyable with no cleanup obligation, shared ownership,
or interior mutability. Fixed arrays, records, and copy-eligible sums qualify;
an unrestricted active case does not make a structurally linear sum eligible. A
constant has no stable address and grants no authority. Borrowing a materialized
copy follows ordinary temporary/storage rules; its address is never the `const`
declaration's identity.

## Evaluation

Constant positions trigger semantic evaluation. Initializers may call ordinary
machines whenever the concrete call is admitted for evaluation; there is no
`const machine` kind. See
[semantic evaluation](evaluation.md#invocation-admission). Effectful
[build execution](../build/execution.md) is separate.

[Address exposure](counts_and_addresses.md#address-exposure) never turns a
runtime storage address, load-resolved entry address, or interpreter identity
into a canonical constant input. Entry relocations are realization dependencies,
not permission to bake evaluator addresses into `const` values.

Data `size_of::<Value>()` and `align_of::<Value>()` work as constants once the target
and validated layout are fixed. Native `code_layout::<Machine>()` is late
artifact metadata; its sizes cannot feed the same product's semantic constants
or layout decisions. See
[layout queries](../layouts/plans.md#size-and-alignment-queries).

Evaluation never makes an already-typed value anonymous. Anonymous numeric
initializers keep exact arithmetic, including rational division, until landing:
integer landing requires an exact in-range integer, and floating landing rounds
to the target format. The destination never selects integer division inside an
anonymous initializer. See [numeric values](numeric_values.md).

[Target-semantic observations](evaluation.md#target-dependent-applications) are
canonical constant inputs, including in array lengths and const-generic
arguments; their symbolic dependency, target closure, and provenance survive
folding. Constants never add fields, cases, multiplicity, or declarations.

## Materialization

Evaluation and runtime representation are separate checks. Values used only in
proofs, layouts, or evaluation need no runtime bytes. Materialization requires a
selected layout fixing every observable bit of the active value through its
active fields and case; failure names the offending component and producer.
Unobservable padding emits as zero.

Layout is necessary, not sufficient: the value must come from admitted
computation or a checked realization of its mathematical meaning. A member of a
nonempty subset of `u32` can exist in a proof without yielding materializable
bits. A condition computationally depending on an unrealized mathematical value
also demands realization even if both branch results are ordinary constants.
Admitted premises that only justify executable code are not missing algorithms.
No domain cast or carrier substitution discharges realization demand. See the
[foundation's separate judgments](../proofs/foundation.md#separate-judgments).

A NaN with an undetermined payload stays usable via `Float::meaning` in proofs
and compile-time expressions. Runtime materialization requires canonicalization,
explicit bits, or a realization fixing its exact representation; an arbitrary
evaluator choice cannot become stable image data.

Like runtime execution, a quotient keeps the operational representative picked
at construction. Opaque materialization may emit that representative without
canonicalizing, so equivalent quotients can emit different bytes.
Representative-independent consumers—stable serialization, public ABI
representation, canonical const-index identity, structural hashing/interning,
and reproducible raw bytes—require a proved canonical form. This distinction
never exposes the opaque representative to source code.

`const` implies no addressable image storage; exporting an immutable
`CLayout<Value>` or `LayoutStorage` value as a named image symbol uses the Build
export contract under
[foreign shared-library exports](../build/foreign_bindings.md#foreign-shared-library-exports).
Omega has no ambient mutable `static`. Long-lived entry state is
[one explicitly borrowed, provisioned occurrence](../build/entry_roots.md#entry-shape-and-arrival-bridge),
not a globally nameable object.
