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

Run the standalone pair from the repository root with a fresh output directory.

```sh
python3 tests/bootstrap/independent/cases/compiler_cases.py \
    tests/bootstrap/independent/cases/pr800_capacities "$constructor" "$output"
```

`pr800_caps_ok` exits 42 on Alpha with empty stdout. The compiler refuses
`pr800_caps_bad` with status 2 at `bytes[bytes.length]`. The length guard
allows a read at the last index, but the length itself is one past that index.
