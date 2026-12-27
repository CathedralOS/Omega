// Encodes and decodes the callable declaration records shared between native
// program identities and complete Psi artifacts. Each submodule owns one slice
// of a callable's wire representation — catalogs, contracts, evidence, machine
// declarations, proof declarations and postorder proof trees, closed service
// reach, stored results, and call signatures — built on the Reader/Writer,
// field codecs, and CodecError re-exported from psi_declaration_encoding.
//
// We keep this crate strictly at the callable-declaration boundary. Low-level
// wire framing, primitive field codecs, and non-callable declaration tables
// live in psi_declaration_encoding, while full-artifact assembly and module
// framing live in the higher-level codec crate.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

pub mod catalogs;
pub mod contracts;
pub mod evidence;
pub mod machine_declarations;
pub mod oracle_bitstream;
pub mod proof_declarations;
pub mod proof_evidence;
pub mod reach;
pub mod results;
pub mod signatures;

pub use catalogs::encode_callable_catalog;
pub use psi_declaration_encoding::{CodecError, fields, wire};
