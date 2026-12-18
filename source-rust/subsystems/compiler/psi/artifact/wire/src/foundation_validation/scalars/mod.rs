//! Scalar application, boundary-contract, field, observation, qualification, and value foundation checks.

// We partition scalar and value-production receiving checks across six submodules:
// - `scalar_applications` validates the scalar-application catalog, proof-scope callable and
//   operator associations, and pending target-evaluation conditions (layout calls, array
//   extents, and unsealed arithmetic ranges).
// - `scalar_boundary_contracts` checks scalar domain qualifications on boundary declarations,
//   boundary call arguments, and provider candidates.
// - `scalar_fields` validates stored scalar field domain memberships across declarations,
//   writes, primitive reference presentations, and storage reinterpretations.
// - `scalar_observations` validates structural reads, scalar field terms, and
//   `DeclarationIdentity` clauses in machine invariants, erased arguments, crash guards, and
//   boundary contracts.
// - `scalar_qualifications` adapts `terminal_semantics::scalar_qualifications::validate`
//   errors into `CodecError` at wire ingress.
// - `value_foundations` validates value-producing operations (packed SIMD ops, scalar and
//   structural constructors, locals, byte-sequence literals/concatenations, machine addresses,
//   and native code layouts).

pub(crate) mod scalar_applications;
pub(crate) mod scalar_boundary_contracts;
pub(crate) mod scalar_fields;
pub(crate) mod scalar_observations;
pub(crate) mod scalar_qualifications;
pub(crate) mod value_foundations;
