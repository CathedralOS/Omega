# Structure padding

A field order can make an array larger even when the fields store the same
values. `layout.padding` shows the current native offsets, a possible ordering
and the difference in bytes per element. Check interfaces, persistence,
reflection and cleanup order before changing any declaration. Only a benchmark
of the application can establish an effect on runtime.

## What the rule measures

The six hosted native targets use the same conventional record alignment
rules. The analyzer asks the native [geometry owner](../../compiler/psi-to-native/targets/calling-conventions/src/terminal_layout.rs)
for the shape and field placements of each ordinary Psi record
(`StructuralRecordStorage::Packed`). Despite that internal name, fields are
aligned individually. The per-invocation resolver uses the module's package
witnesses. It needs dense structural IDs. The field table also serves sparse
access analysis. Other target families have different or underspecified
geometry and the command rejects them for these rules.

Erased fields contribute no bytes. Each live field contributes its physical
size, including any nested padding. Interior padding is the end of the last
field minus the sum of field sizes. Trailing padding extends from that end to
the record size. The rule compares the **reduction** against both thresholds,
in bytes and as a percentage of current size. Forced padding alone never
qualifies. Array stride savings assume conventional contiguous storage.

The rule omits unresolved sizes, explicit storage and anonymous generated
types. It follows boundary arguments and results, ABI signatures, toolchain
contracts, layout applications, access plans and opaque carriers through
their nested types and referents. It withholds advice for all instances of a
declaration reached this way. This conservative test can hide an internal
record behind a purely local provider. Psi cannot reveal every external
consumer, serializer or dependency on declaration order. A candidate establishes
a geometric possibility only. It makes no claim that the source edit preserves
behavior.

## Minimizing one conventional record

Keep each field's geometry fixed, including array and nested record sizes.
Only the permutation varies. Records are solved independently. No estimate
combines a parent saving with hypothetical changes to a child.

Let the required alignment be the largest field alignment. Any legal footprint
is at least the sum of live field sizes rounded up to that alignment.
Sorting by decreasing alignment takes O(n log n). When all alignments are
powers of two and each size is divisible by its own alignment, every preceding
size is divisible by the next alignment. No interior gaps remain and the
permutation reaches the bound. Ties retain source order.

For arbitrary widths this argument fails. Two three-byte fields aligned to
four bytes, followed by two one-byte fields, need 12 bytes in sorted order.
Interleaving the bytes gives 8. If sorting misses the bound and there are
at most 12 live fields, the analyzer keeps the least end offset for each field
subset. Each transition aligns that offset and appends one remaining field.
The operation is monotone, so any greater end for the same subset can be
discarded. The chosen last fields recover a minimizing permutation in
O(n 2ⁿ) time and O(2ⁿ) space. Larger irregular records only get the sorted
candidate and may have a better unreported order.

[Unit tests](layout/tests.rs) retain the three-byte counterexample and compare
all 3,125 ordered five-field inputs drawn from five size/alignment pairs with
an independent search over all 120 permutations per input. The [command
fixtures](../../../application/tests/fixtures/analyze/layout/run) exercise
array and nested records, unavoidable tail padding, threshold boundaries,
a selected provider contract and a C layout consumer.

```sh
timeout 180 mbx test -p omega-source --features analysis --lib analysis::layout::tests < /dev/null
timeout 180 mbx test -p omega --test source_analyze layout:: < /dev/null
```
