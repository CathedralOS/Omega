// Inert package review records, bounded canonical encoding/recovery, and
// retained runtime permission comparisons.
//
// `record` defines the normalized policy and review data structures; `encoding`
// serializes and recovers those records under explicit byte, element, depth,
// and owned-storage budgets; and `permission_acceptance` compares a lock's
// retained runtime-consent rows against the permissions and component
// assumptions a checked program selects.

// Scope boundary: this crate holds inert evidence and comparisons only.
// Checking a project, proving its obligations, and admitting it at runtime
// require the compiler and Build issuers that own it.
#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

pub mod encoding;
pub mod permission_acceptance;
#[path = "record/record.rs"]
pub mod record;
