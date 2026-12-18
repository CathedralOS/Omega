// Byte-view, element-view, extent-copy, and field-byte helpers used during
// instruction selection to track view storage homes and lower memory transfers.
//
// `byte_view_homes` and `element_view_homes` record the virtual registers that
// hold a view's backing pointer, offset, and length, and resolve block-parameter
// views back to their underlying backing roots. `extent_copy` chooses chunk
// widths and vector feature gates for inline vs. bulk byte copies, and
// `field_bytes` resolves projected byte-sequence fields to their storage offset
// and pointer slots.

pub(crate) mod byte_view_homes;
pub(crate) mod element_view_homes;
pub(crate) mod extent_copy;
pub(crate) mod field_bytes;
