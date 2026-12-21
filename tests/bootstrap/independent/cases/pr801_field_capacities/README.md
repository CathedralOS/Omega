# Record and payload field capacities (65,536 + 65,536)

The twins exercise array-typed record and case payload fields stored through
the compact `field_shape_count` allocator (`[0, 32768)`) in
`construction.arrays` while keeping `field_types`, `field_offsets`,
`field_extents`, and `field_upper_bounds` split across `0..65536` (record
fields) and `65536..131072` (case payload fields).

To cross the raised cliffs directly via `construct.encode`, prepend a `filler`
dependency package declaring 33,000 record fields (33 files x 10 records x 100
fields) and 17,000 case payload fields (17 files x 10 sums x 10 cases x 10
fields) before `main.omg` so `TailRec` lands at record field slot >= 33,000 and
`TailSum` lands at payload field slot >= 82,536.

Expected: `field_caps_ok` exits 42 on Alpha with empty stdout; `field_caps_bad`
refuses with compiler exit 2 at `bytes[bytes.length]`.
