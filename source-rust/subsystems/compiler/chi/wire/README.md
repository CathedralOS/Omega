# Chi Wire Codec (`CHI\0`, Version 1)

`chi-wire` implements the optional, deterministic, versioned binary codec for
exchanging public Chi modules between tools, standalone reproducers, and
cross-compiler parity suites.

- Exact byte layout: [encoding.md](encoding.md)
- Governing specification: [wiki/spec/chi/chi.md](../../../../../wiki/spec/chi/chi.md)

Decoding produces an untrusted `chi::ChiModule` with checked limits, bounds,
UTF-8, strict postorder acyclicity, and zero trailing bytes. Call
`decode_and_admit_chi` to decode and route directly through `chi-admission`
using the exact same external admission path as `ChiBuilder`.
