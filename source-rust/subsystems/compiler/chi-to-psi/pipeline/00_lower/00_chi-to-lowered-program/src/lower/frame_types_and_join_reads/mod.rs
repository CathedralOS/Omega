//! Content equations, erased fields, index slots, and join reads.

pub(in crate::lower) mod content_equations;
pub(in crate::lower) mod erased_fields;
pub(crate) use chi_internal::index_slots;
pub(in crate::lower) mod join_reads;
