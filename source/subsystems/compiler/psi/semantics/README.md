# Psi semantics

Start with the question raised by a machine body. The [Rust module](../../../../../source-rust/subsystems/compiler/psi/semantics/src/lib.rs)
uses the same subject areas. Each Omega package registers its own tests in its local `build.omg`.
The [semantics tests](psi_semantics_test.omg) exercise integer layouts,
control flow, synchronization and the combined dataflow verifier.

| Question | Where to look |
| --- | --- |
| Can this operation run here? | [Execution](execution) covers control flow, reachability, evaluation and suspension. |
| What crosses this call? | [Invocations](invocations) checks calls, callable values, arguments and completion. |
| What can the program read or change? | [Access](access) checks permissions. [References](references) follows loans, origins and return paths. |
| Where does a view point? | [Descriptor dataflow](descriptors/dataflow) tracks contents through branches and calls. [Lifetimes](descriptors/lifetimes) tracks which backing can still be used. |
| Who owns the storage? | [Storage](storage) covers activation, borrows and affine use. [Synchronization](storage/synchronization) covers private cells, locks, waits and progress. |
| What value does an operation produce? | [Scalars](scalars) covers primitives and observations. [Structure](structural) covers aggregates, projections and content transformations. |
| Which facts justify the operation? | [Proofs](proofs) separates membership, bounded reasoning and mathematical proof checking. |
| Who supplies a service? | [Supply](supply) covers package witnesses, provider candidates and services. |

For a failure spanning several subjects, start with the corresponding
[verifier](verifiers). For encoded data start with the [wire format](../artifact/wire/README.md).
Return to the [compiler map](../../README.md) for the surrounding stages.
