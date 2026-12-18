// Proof-level semantic judgments over Terminal Psi: conservative type
// inhabitation (`inhabitation`), runtime domain membership dataflow
// (`membership_facts`), and logical theorem contracts and citations
// (`theorems`).

pub mod inhabitation;
pub(crate) mod membership_facts;
#[path = "theorems/theorems.rs"]
pub mod theorems;
