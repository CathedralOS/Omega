// Tracks the virtual-register homes and element stride of an established element view.

use selected_instructions::VirtualRegisterId;
use semantic_vocabulary::{PlaceId, ValueId};

#[derive(Clone, Copy)]
pub(crate) struct ElementViewHomes {
    pub place: PlaceId, // The element-view place represented by these registers.
    pub backing_pointer: VirtualRegisterId, // Base pointer to the backing element storage.
    pub byte_offset: VirtualRegisterId, // Byte offset from `backing_pointer` to element 0 of this view.
    pub element_length: VirtualRegisterId, // Number of elements (not bytes) in this view.
    pub root_length: ValueId,           // Semantic value holding the root backing extent.
    pub element_stride: u32,            // Byte stride between consecutive elements.
}
