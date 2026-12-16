# Omega analysis wire format, version 1

`omega source analyze build.omg --wire findings.omanalysis` writes one
self-contained report. Rust consumers use `omega_source::analysis::wire::decode(&bytes)`
to recover the same `Report` the CLI displays. The [codec](wire.rs) uses
the foundation wire cursor and fixed-width byte helpers. This schema has its
own version and adds no sections to Psi.

## Reading a report

Read the following rows in order with no alignment gaps. All integers are
unsigned and little-endian. A count, length or table reference occupies four
bytes. References are zero-based. A flag is one byte, 0 or 1. An optional
value starts with a flag and carries the value only for 1. Sizes, alignments
and offsets are measured in bytes.

| Row | Encoding in order |
| --- | --- |
| Header | Eight bytes `OMANALY\0` (final byte zero), u32 version 1 |
| Strings | Count, then each byte length followed by exactly that many bytes of UTF-8. Strings are in strictly increasing byte order. |
| Identities | Count, then tuples of u8 kind (1 record, 2 machine), u64 nonzero Psi ID, string reference for display name. Tuples are strictly increasing in that order. |
| Target | String reference for the target name |
| Configuration | Three flags for padding, sparse access and allocations. Four u32 values for minimum padding savings, minimum savings percent, minimum element size and maximum access percent. One u64 minimum allocation request. At least one rule is enabled and percentages are 0–100. |
| Counts | Four u64 values for structural types, machines, cyclic components inspected and duplicates removed, followed by optional u64 source line count |
| Findings | Count, then a u32 length and that many bytes per finding, in display order |

A finding's length excludes its own length field. The next three bytes are
the rule tag, confidence in the observation and confidence in the advice.
Both confidence tags use 1 established, 2 opportunity, 3 heuristic. Read one
subject identity reference and an optional source location. The location
contains a path string reference followed by a one-based u32 line and
one-based u32 Unicode scalar column. The remaining bytes carry the rule's
evidence. Psi IDs are local to this checked module. Cycle IDs identify
representative blocks and imply no iteration count.

## Evidence by rule

1. **`layout.padding`** has a record subject. Read six u32 values for size,
   alignment, field storage, interior padding, trailing padding and candidate
   size. Read the field count, then for each physical field a name string
   reference, u32 offset, u32 size and u32 alignment. Finally read one u32
   per field giving the candidate permutation of zero-based field positions.
   The fields are ordered, nonoverlapping and in bounds. Storage plus both
   padding counts equals the original size. The candidate fits the field
   storage and is smaller than the original.
2. **`access.sparse_fields`** has a machine subject. Read a record identity
   reference for the element, u64 cycle ID, u32 element size, u32 accessed
   bytes, then a nonzero count and that many field name string references.
   Accessed bytes are positive and strictly below the element size.
3. **`allocation.in_loop`** has a machine subject. Read nonzero u64 block,
   operation and cycle IDs, then u8 allocation kind and u8 lifetime. Read an
   optional u64 requested size, optional u64 storage bound, optional string
   reference naming a call and optional u64 maximum site visits per invocation
   of the subject machine, in that order. This last field records an upper
   bound from a natural-number rank with literal entry values when available.
   A visit need not result in allocation. Sizes and visit bounds must be
   positive when present and a known request must fit its storage bound.

Allocation kind 1 identifies activation storage with a required bound.
Lifetime 1 identifies a named helper call, 2 a direct activation claim and
4 a direct claim released within the iteration. Lifetime 3 means the
claim lifetime is unknown, as with standalone artifacts lacking compiler
checking context. Direct claims omit the call name. Kinds 2 (bump),
3 (collection growth) and 4 (virtual memory)
name a call, omit the bound and use lifetime 3 (unknown) or 5 (result may
leave the cycle).

## Compatibility and bounds

Readers can skip a finding by length after checking its rule tag. The full
decoder rejects unsupported versions, unknown tags or rules, disabled rules,
out-of-range or wrong-kind references, invalid text, inconsistent evidence,
short input, extra record bytes and trailing data. A schema change or a new
rule requires a version bump. The decoder bounds counts by the remaining
bytes divided by the minimum row width before allocation. Both directions
limit the total expanded text in the owned report to 64 MiB so repeated
references cannot cause unbounded text expansion. Structural validation
does not establish that evidence came from a particular source program.

Run `timeout 180 mbx test -p omega-source --features analysis --lib analysis::wire::tests < /dev/null`
to check round trips, malformed inputs and byte stability.
