//! Contracts, clause terms, predicates, logical and mathematical terms, proof strata, rankings, and theorems.

pub(in crate::read) mod clause_terms;
pub(in crate::read) mod content_contracts;
#[path = "clauses/contracts/contracts.rs"]
pub(in crate::read) mod contracts;
pub(in crate::read) mod domain_predicate_forms;
pub(crate) mod logical;
pub(in crate::read) mod mathematics;
pub(in crate::read) mod numeric_contracts;
pub(in crate::read) mod predicates;
pub(in crate::read) mod proof_stratum;
pub(in crate::read) mod rankings;
pub(in crate::read) mod theorems;
