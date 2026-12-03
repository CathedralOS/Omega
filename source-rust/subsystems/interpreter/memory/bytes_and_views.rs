/*
    Accounted byte-sequence storage, bounded byte-field bindings, and typed or
    representation element views in the Terminal Psi interpreter.

    We track immutable, owned, and representation-backed byte sequences and
    element views, reserving live byte capacity before allocation or copy-on-write
    detachment.
*/

pub(crate) mod byte_sequences;
#[path = "bytes_and_views/element_views/element_views.rs"]
pub(crate) mod element_views;
