/*
We select byte-sequence and element-view operations for structural instruction
selection, including byte concatenation, copying, field reads/stores, subslices,
element-view establishment, and element writes/observations.
*/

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
