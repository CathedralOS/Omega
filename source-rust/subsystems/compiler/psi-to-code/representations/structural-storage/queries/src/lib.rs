//! Native stages resolve field projections, address joins and loans against retained structural declarations.

#![deny(clippy::wildcard_enum_match_arm)]
// We expose four read-only query families over `StructuralTypeCatalog` and
// `StructuralTypeDeclaration` slices that native lowering and semantic checks
// share:
// - `access_reference_validation`: checks retained `AccessReferenceBacking`
//   consistency and derives borrowed-view formations from lifecycle plans.
// - `address_joins`: classifies borrowed block-parameter joins (address vs.
//   `{base, extent}` descriptor) and enforces access ceilings across
//   `PathSegment::Referent` crossings.
// - `owner_loans`: classifies bounded byte-owner parameters and recursively
//   checks shared view-carrier record shapes without heap-allocating on shallow
//   nesting.
// - `storage_projection`: resolves a structural path to an endpoint type, a
//   fixed collection window, or an inline byte/scalar field.

// These queries only inspect retained declarations and plans; they never
// allocate storage, compute concrete machine addresses, or grant provider
// admission.
#![forbid(unsafe_code)]

pub mod access_reference_validation;
pub mod address_joins;
pub mod owner_loans;
pub mod storage_projection;
