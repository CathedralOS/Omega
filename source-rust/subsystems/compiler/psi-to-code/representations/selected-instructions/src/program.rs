//! Copy-on-write selected program structure: functions, blocks, control flow, identities, and provenance.

pub(crate) mod blocks;
pub mod control_flow;
pub(crate) mod functions;
pub mod identity;
pub(crate) mod program_contracts;
pub mod provenance;
pub mod structural_case;
pub mod value_ranges;
