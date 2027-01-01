// Artifact-level verification modules for `terminal_codec`: closed type catalogs,
// `Id` formation catalogs, mathematical proof actuals, obligation evidence seals,
// and theorem citations.
//
// Each submodule enforces a distinct boundary between decode-time structural checks
// (which never invoke the proof kernel and therefore cannot be DoS'd by a fixed
// decode budget) and explicit receiving-host verification (which replays carried
// kernel proof evidence or matches seals against reconstructed module goals):
//   - `closed_types`: retains the closed integer widths and callable contracts
//     witnessed during one complete module encoding.
//   - `identity_formations`: checks `Id` catalog shape on decode and replays the
//     shared kernel signature on source-bound receipt.
//   - `mathematical_proof_actual`: binds mathematical proof arguments and indexed
//     theorem roots to expected slots and checks assumption closures against grants.
//   - `obligation_evidence`: encodes, decodes, projects, and validates companion
//     `PSIOEVD\0` obligation evidence seals and their SHA-256 fingerprints.
//   - `theorem_citations`: validates theorem parameter contracts, supply sites, and
//     carried derivations.
//
// Scope boundary: none of these modules grant execution or host trust authority on
// their own; receiving hosts separately authorize the artifact and attach checked
// facts to their exact execution sites.

pub(crate) mod closed_types;
pub(crate) mod identity_formations;
pub(crate) mod mathematical_exports;
#[path = "mathematical_proof_actual/mathematical_proof_actual.rs"]
pub(crate) mod mathematical_proof_actual;
pub(crate) mod obligation_evidence;
pub(crate) mod theorem_citations;
