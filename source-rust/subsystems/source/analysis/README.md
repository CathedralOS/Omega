# Static data and memory analysis

Developers can inspect what a checked program stores and which operations may repeat before deciding what to measure. The analyzer consumes Psi on request. It has no role in deciding whether to accept, optimize or execute the program.

## Capability matrix

| Question | Evidence in published Psi | Limits and additional context | Interface needed |
| --- | --- | --- | --- |
| Structure padding | Structural type and field IDs, storage descriptions and ordered fields | A target layout is needed. Compatibility with external data formats cannot be inferred from byte offsets. | Query the native target's existing geometry resolver. |
| Sparse field access | Storage uses, element views, runtime indices, projections, scalar block arguments and control edges | Calls, implicit aliasing and whole values obscure coverage. No dynamic path weights. | Reuse Psi storage visitors and control graph. |
| Repeated allocations | Cyclic regions, activation claims, bounds, invocation identities and contracts | Opaque allocators and actual heap effects are unknown. Activation storage has different lifetime rules. | Resolve direct calls and inspect operations in the same cyclic regions. |
| Large copies | Copy/move operations, place types, access modes and formal bindings | Physical traffic depends on home reuse, ABI and later copy elimination. | Start with logical volume, then correlate with native plans. |
| Redundant computation | SSA values, primitives, block parameters, dominance and contracts | A matching expression can trap or depend on changed storage. | Restrict value numbering to pure total operations with identical inputs. |
| Pointer traversal | Reference and view types, projected places, loan and restoration records | Physical locality, cache misses and runtime alias frequencies are absent. | Count dependent projections only, with separate measurements for locality. |

All six questions have a standalone Psi starting point. A checked source invocation additionally supplies transient declaration and operation origins. The tool owns its report schema, thresholds and scratch. It queries target layouts from outside the portable compiler and never writes analysis data into Psi. In particular a control cycle is a cyclic strongly connected component. Nested loops may share a component, and static membership implies neither a trip count nor unconditional execution.

## Next investigations

Keep candidate costs separate. For field groups, gather co-access sets first. Partitioning requires explicit weights for frequency, copying and separate storage, which static field counts cannot supply. For storage reuse, first establish escape, mutually feasible control paths, release points, alignment and capacity. Interval overlap alone cannot establish legal reuse of a loaned or escaping value. An external profiler could join observations on program and semantic identities without changing the compilation contract.
