# Chi Admission

`chi-admission` validates untrusted external Chi modules (from `ChiBuilder` or
decoded `CHI\0` wire bytes) against a receiving compilation's
`ReceivingEnvironment` and mints sealed `chi::AdmittedChi` values only when
every structural, scope, identity, type, borrow, secrecy, SIMD, reach, crash,
and ranking rule holds.

- Governing specification: [wiki/spec/chi/chi.md](../../../../../wiki/spec/chi/chi.md)
- Implementation plan: [wiki/development/chi.md](../../../../../wiki/development/chi.md)

Every diagnostic preserves the offending `ChiOrigin` (including generator
`guest_pc` and `op_index`) and names the exact violated `ChiAdmissionRule`.
