// We select byte-sequence and element-view operations for structural instruction
// selection. Operations split into two representations:
//   - Register-tracked active views (`subslice`, `byte_views`, `element_views`,
//     `element_view_write`): subslices record `(backing_pointer, byte_offset, length)`
//     in `Transport::{views, element_views}` so chained subslices and indexed reads/writes
//     add offsets in registers without spilling a 16-byte stack descriptor.
//   - Memory-backed sequences and descriptors (`literals`, `element_establishment`,
//     `byte_concatenation`, `byte_copy`, `byte_field_read`, `byte_field_store`,
//     `byte_view_field_store`): allocate or mutate `[len][bytes]` owned buffers,
//     `[ptr][len]` borrowed descriptors, or exact-extent vector/bulk byte copies.

// Scope boundary: this module owns byte-sequence and element-view operations.
// Generic aggregate records/arrays live in `structural::aggregates`, local frame
// slots in `structural::storage`, and reference projection in `structural::references`.

pub(crate) mod byte_concatenation;

pub(crate) mod byte_copy;

pub(crate) mod byte_field_read;

pub(crate) mod byte_field_store;

pub(crate) mod byte_view_field_store;

pub(crate) mod byte_views;

pub(crate) mod element_establishment;

pub(crate) mod element_view_write;

pub(crate) mod element_views;

pub(crate) mod literals;

pub(crate) mod subslice;
