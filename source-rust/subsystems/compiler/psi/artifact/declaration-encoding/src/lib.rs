//! Canonical encodings of Psi declarations used by the artifact format and native program identities.
#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

// Mechanism:
// This crate defines the canonical little-endian byte encodings shared between
// the Psi artifact wire format and native program identity hashing. Every
// encoder writes into `wire::Writer`, which tracks the fixed integer widths
// observed during serialization so closed publication can enforce integer-width
// closure while `Writer::checking_identity()` still permits symbolic width
// parameters for internal ordering keys. Recursive term families (`terms::*`)
// serialize as postorder tables (`terms::table`) so nesting depth never
// recurses on the host stack, and top-level decoders validate canonicality by
// rejecting trailing bytes and re-encoding to verify byte-for-byte equality.

// Scope boundary:
// We only own canonical serialization, deserialization, and local structural
// well-formedness (tag validity, non-zero IDs, strict ordering, and integer
// width closure). Full semantic proof checking and cross-module resolution live
// in the source-to-psi checker and the artifact validator.

// Provenance:
// Golden-byte regression tests for domain, quotient, and access-lifecycle
// identities live in `tests/identity.rs` alongside fixture binaries.

// Directory map (mirrors `source/subsystems/compiler/psi/artifact/declaration-encoding/`):
// - `wire.rs`, `error.rs`: shared canonical wire reader/writer and `CodecError`.
// - `access/`: access-view, input, mode, and lifecycle catalog encodings.
// - `declarations/`: declaration-level codecs (`crash_routes`, `dispatch`,
//   `domains`, `fields`, `invocations`, `places`, `results`, `structural_fields`).
// - `terms/`: term, proposition, content-projection, integer-type, and quotient codecs.

pub mod access;
pub mod declarations;
pub mod error;
pub mod id_widths;
pub mod terms;
pub mod wire;

pub use declarations::{
    crash_routes, dispatch, domains, fields, invocations, places, results, structural_fields,
};
use terms::integer_types;
pub use terms::{content_projections, quotients};

pub use access::lifecycles::encode_access_lifecycle_catalog;
pub use domains::encode_structural_domain_declaration;
pub use error::CodecError;
use error::malformed;
pub use integer_types::EncodedIntegerTypes;
pub use quotients::encode_quotient_catalog;

/// Release thread-local term decoding scratch retained on this thread.
pub fn purge_thread_local_scratch() {
    terms::purge_thread_local_scratch();
}
