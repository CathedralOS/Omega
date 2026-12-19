// Target-neutral graph algorithms over caller-supplied keys and values.
//
// Currently provides `reach::resolve`, which computes canonical sorted,
// deduplicated finite set unions over an indexed dependency DAG. It builds a
// flat CSR reverse-adjacency table (`parent_offsets`, `parent_edges`) and drains
// ready leaves via Kahn's topological order, canonicalizing each row once after
// all of its dependencies complete.

// Selection semantics, package authority, and item meaning remain with the
// caller. An unresolved (`None`) dependency or a cycle keeps a row's remaining
// count nonzero and surfaces as `ReachResolutionError::Unresolved` rather than
// substituting an empty set.

// Implementation and unit tests live in `src/reach.rs`.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]
pub mod reach;
