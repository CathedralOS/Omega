# Chi

`chi` owns Omega's structured program input IR, flat data-oriented storage,
borrowed read-only views, pure in-memory builder, and sealed `AdmittedChi`
handoff representation.

- Governing specification: [wiki/spec/chi/chi.md](../../../../wiki/spec/chi/chi.md)
- Implementation plan: [wiki/development/chi.md](../../../../wiki/development/chi.md)
- External admission: [admission/](admission/) (`chi-admission`)
- Optional versioned wire codec: [wire/](wire/) (`chi-wire`, [encoding.md](wire/encoding.md))

## Boundaries

- `chi` has zero dependencies on `source-to-psi`, `psi-to-code`, or `psi`.
  Generators can construct programs in caller-owned, reusable `ChiModule`
  storage without linking the compiler or backend.
- `ChiBuilder` produces untrusted `ChiModule` data and cannot mint
  `AdmittedChi`. Only `chi-admission` (or the trusted `source-to-chi` compiler
  boundary) can seal `AdmittedChi`.
- `AdmittedChi` exposes only immutable `ChiModuleView<'_>` borrows and resolved
  host import bindings so callers cannot mutate admitted storage during use.
