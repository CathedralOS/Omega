# Whole-program table capacities

The twins exercise a shared record reference across the widened 1M/4M compound
type-ID bands and verify fail-closed refusal on `bytes[bytes.length]`.

To cross all raised whole-program cliffs simultaneously (4,100 data decls,
16,400 const decls, 16,400 machine decls, 32,800 state rows, and 65,600
root parameters) in ~90 seconds without checking in generated filler, pass a
built omega-constructor `subject.elf` via `construct.encode` with a `filler`
dependency package declaring `D0..D4099`, `C0..C16399`, and `m0..m16399` and
calling `|data_09|::D4099`, `|const_15|::C16399`, and `|mach_63|::m16399` from
`main.omg`.

Expected: `pr800_caps_ok` exits 42 on Alpha with empty stdout; `pr800_caps_bad`
refuses with compiler exit 2 at `machine read_ref`.
