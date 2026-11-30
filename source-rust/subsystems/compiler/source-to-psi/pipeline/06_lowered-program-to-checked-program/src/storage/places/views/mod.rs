//! Byte views, collection windows, view writes, and borrowed backing tracking.

pub(super) mod backing;
pub(super) mod byte_predicates;
pub(super) mod byte_views;
pub(super) mod view_cells;
pub(super) mod view_payloads;
pub(super) mod view_writes;

pub(super) use backing::Backing;
