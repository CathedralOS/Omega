use selected_instructions::VirtualRegisterId;
use semantic_vocabulary::{PlaceId, ValueId};

#[derive(Clone, Copy)]
pub(crate) struct ElementViewHomes {
    pub place: PlaceId,
    pub backing_pointer: VirtualRegisterId,
    pub byte_offset: VirtualRegisterId,
    pub element_length: VirtualRegisterId,
    pub root_length: ValueId,
    pub element_stride: u32,
}
