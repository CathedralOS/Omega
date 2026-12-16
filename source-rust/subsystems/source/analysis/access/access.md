# Sparse field access

`access.sparse_fields` identifies a small union of directly indexed fields in a
cyclic control region. For example, the [sparse fixture](../../../../application/tests/fixtures/analyze/valid/sparse/main.omg)
reads one 8-byte key in a 64-byte record. Reading only the stamp inside
its metadata still counts the entire 16-byte metadata field.

The rule works over checked Psi and the same target layout queries as
padding. Source origins supply display names and a representative indexed
operation when available. A candidate requires an index with a possible
unit step. Follow block arguments backwards within the cyclic component.
Returning to the same scalar through forwarding edges and one exact addition
or subtraction of one supplies evidence for that step. Passing a value
unchanged or selecting a literal alone cannot qualify. This test does not
establish path feasibility, stride on every path, or a trip count.

The search visits a value at most twice, once before the step and once
after. It discards a second arithmetic step. Every accepted walk therefore
splits into two paths of plain forwarding around one step. Conversely, any
such split is reachable in those two states. Sorting the transfer edges
and using binary searches costs at most O(E log(E + 1)) per queried index
for E edges and O(E) scratch. The unit test enumerates all 19,683 labelled
three-value graphs with at most one edge per ordered pair and compares all
indices against an independent search for those two forwarding paths.
This models only scalar data flow. It assigns no cost to a memory access
and chooses no transformation.

For each record type, union the top-level fields named by direct scalar
reads and writes through fixed arrays or element views. Include other
constant and invariant selections once a qualifying index exists.
Conditional paths, collections of the same type and aliases contribute to
one union. These are possible accesses across the region. No field is
asserted to be touched on every iteration. Adding field sizes once in
declaration order avoids charging repeated uses twice. The denominator
includes the record's padding. By default the element must occupy at least
64 bytes and the union at most 25 percent, adjustable with
`--min-element-size` and `--max-access-percent`.

Whole-element moves, reborrows, structural call arguments, projected edge
transfers and other unsupported storage uses suppress the entire region.
This can miss useful reports, including loops with unrelated calls.
Memory-backed counters, non-unit steps and changing view bounds alone do
not identify a traversal. Indirect effects outside the direct projections
are unknown. The established observation covers the direct field union
only. Evaluating separate storage is a heuristic. Measure the complete
workload, including writes and other readers, before changing a layout.
The byte fraction predicts neither cache traffic nor speedup.

Run the CLI regressions with `mbx test -p omega --test source_analyze access::`.
