//! Target-neutral `chi-to-psi` driver: lowers admitted Chi into canonical
//! Terminal Psi, obtains the sole lowered-form checker verdict, and seals
//! checked programs into portable `PublishedPsi`.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

pub use checked_program as checked;
pub use checked_program_to_psi as publish;
pub use chi;
pub use chi_admission as admission;
pub use chi_internal as internal;
pub use chi_to_lowered_program as lower;
pub use chi_wire as wire;
pub use lowered_program_to_checked_program::{
    AutomaticDischargeMode, ProofSession, warm_integer_proof_prefix,
};
pub use lowered_source_publication;
pub use provider_choice_inputs;
pub use terminal_check_tables;
