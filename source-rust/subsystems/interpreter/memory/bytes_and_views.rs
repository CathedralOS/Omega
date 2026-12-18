// Accounted byte-sequence storage, bounded byte-field bindings, and typed or
// representation element views for the Terminal Psi interpreter.
//
// We split byte-oriented views (`byte_sequences`) from general element views
// (`element_views`). Both reserve live byte/cell capacity against the active
// `EvaluationInvocationAccount` before allocating or copy-on-write detaching
// shared buffers.

pub(crate) mod byte_sequences;
#[path = "bytes_and_views/element_views/element_views.rs"]
pub(crate) mod element_views;
