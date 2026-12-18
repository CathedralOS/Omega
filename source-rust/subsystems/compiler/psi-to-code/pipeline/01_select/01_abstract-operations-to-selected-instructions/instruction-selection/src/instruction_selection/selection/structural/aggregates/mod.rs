// We select aggregate structural operations: records, sum cases and case
// membership checks, fixed and scalar arrays, zero-fill/zeroed initialization,
// leaf copies and field stores (`leaf_copy`), place-aliasing analysis, tag
// storage codecs, and indirect-result (sret/x8) ABI slots.
//
// Each submodule lowers one aggregate operation family onto `Builder` and
// `structural::Transport`, sharing `place_aliasing` to elide redundant stack
// slots and copies when a source place is immutable or stays unmutated within
// a single block.

// Borrowed byte/element views live in `structural::byte_views` and
// `structural::element_views`, and runtime resource access lifecycles live in
// `structural::access_lifecycles`.

pub(crate) mod case_membership;
pub(crate) mod indirect_results;
pub(crate) mod leaf_copy;
pub(crate) mod place_aliasing;
pub(crate) mod record;
pub(crate) mod scalar_array;
pub(crate) mod scalar_case;
pub(crate) mod structural_array;
pub(crate) mod tag_storage;
pub(crate) mod zero_fill;
pub(crate) mod zeroed;
