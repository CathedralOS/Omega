# External Chi Admission

External Chi built in memory or decoded from `CHI\0` v1 wire bytes is untrusted
until admitted by [`admission.omg`](admission.omg) against a
[`ReceivingEnvironment`](environment.omg).

- Only `admission.omg` can construct `AdmissionSeal` and mint `AdmittedChi`.
- Every refusal preserves the offending declaration or operation's exact
  `ChiOrigin` (`SourceSpan` or `GeneratorLocation { guest_pc, op_index, tag }`).
- Admission resolves every imported nominal and requirement slot anew against
  the active environment, rejecting missing, stale, ambiguous, mismatched,
  unadmitted, or inaccessible references.
- Admission establishes structural, scope, typing, borrow/mutability, secrecy,
  overflow, SIMD, crash, reach, and cycle-ranking eligibility before lowering
  in `chi-to-psi`; it carries no safety verdict or execution authority.

[Chi](../README.md) · [Spec](../../../../../wiki/spec/chi/chi.md#admission-and-checking)
