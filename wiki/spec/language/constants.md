# Constants

`const` names an immutable compile-time value, not runtime storage. It may be
package/module-scoped or genuinely type-scoped, outside a `data` body:

```omega
public const PAGE_SIZE: u64 = 4096;
const EfiStatus::SUCCESS: EfiStatus = EfiStatus { code: 0 };
```

Symbolic mathematical definitions instead use
[parameterized top-level `let`](../proofs/mathematical_bindings.md#named-mathematical-definitions).
They name checked terms without requesting evaluation. This distinction does
not change local `let` or make `const` a noncomputability escape.

Constants are not fields and do not contribute to `size_of::<T>()`. Their complete
types recursively permit copying and have no cleanup obligation, shared
ownership, or interior mutability. Fixed arrays, records, and copy-eligible sums
are eligible; selecting an unrestricted active case does not make a structurally
linear sum eligible. A constant has no stable address and grants no authority.
Borrowing a materialized copy follows ordinary temporary/storage rules; its
address is not the identity of the `const` declaration.

## Evaluation

A constant position requests semantic evaluation. An initializer may call an
ordinary machine only when that concrete invocation is admitted for evaluation;
there is no separate `const machine` species. The evaluator's admission contract
is described in [semantic evaluation](evaluation.md#invocation-admission).
Effectful [build execution](../build/execution.md) is a separate operation.

[Address exposure](counts_and_addresses.md#address-exposure) does not make a
runtime storage address, load-resolved entry address, or interpreter identity
a canonical constant input. An executable entry relocation is a realization
dependency, not a license to bake evaluator addresses into `const` values.

Data `size_of::<T>()` and `align_of::<T>()` may be ordinary constants once the
selected target and validated layout are known. Native `code_layout::<Machine>()`
is instead late artifact metadata; its sizes cannot feed the same product's
semantic constants or layout decisions. See [layout queries](../layouts/plans.md#size-and-alignment-queries).

Evaluation does not make an already-typed value anonymous. Anonymous numeric
initializers retain exact arithmetic, including rational division, until their
landing boundary. Integer landing requires an integral in-range value; floating
landing rounds to the selected format. The destination does not select integer
division inside an anonymous initializer. See [numeric values](numeric_values.md).

[Target-semantic observations](evaluation.md#target-dependent-applications)
are canonical constant inputs, including in array lengths and const-generic
arguments. Their symbolic dependency, exact target closure, and provenance
survive folding. Constants cannot add fields, cases, multiplicity, or declarations.

## Materialization

Evaluation and runtime representation are separate judgments. A value used only
by proofs, layouts, or further evaluation need not occupy runtime bytes.
Materialization requires a selected layout determining every observable bit of
the realized active value, recursively through its active fields and case.
Failure identifies the offending component and producer origin. Semantically
unobservable padding is emitted as zero.

Layout is necessary, not sufficient: the value must come from admitted
computation or a checked realization of its mathematical meaning. A chosen
member of a nonempty subset of `u32` may exist in a proof without providing
materializable bits. A condition computationally depending on an unrealized
mathematical value also creates demand even if both branch results are ordinary
constants. Admitted premises used only to justify executable computation are
not themselves missing algorithms. No domain cast or carrier substitution can
discharge that demand. See the
[foundation's separate judgments](../proofs/foundation.md#separate-judgments).

A NaN whose payload is not determined remains usable through `Float::meaning`
in proof and compile-time positions. Runtime materialization requires
canonicalization, explicit bits, or a selected realization publishing the exact
representation. An arbitrary evaluator choice cannot become stable image data.

A quotient retains the exact operational representative selected at construction,
as runtime execution does. Ordinary opaque materialization may emit that carried
representative without canonicalization; equivalent quotient values may have
different bytes. Representative-independent consumers instead require proved
canonical form: stable serialization, public ABI representation, canonical
const-index identity, structural hashing/interning, or reproducible raw bytes.
The distinction does not expose the opaque representative to source code.

Addressable immutable image storage is not implied by `const`; emitting an
immutable `CLayout<T>` or `LayoutStorage` value as a named image symbol uses
the separate Build-declared export contract under
[foreign shared-library exports](../build/foreign_bindings.md#foreign-shared-library-exports).
Likewise, there is no ambient mutable `static`.
Long-lived entry state is [one explicitly borrowed, provisioned occurrence](../build/entry_roots.md#entry-shape-and-arrival-bridge),
not a globally nameable object.
