// Target-supplied byte sizes and alignments for pointer, descriptor, and
// case-tag carriers.

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct TargetCarrierLayout {
    pub pointer_byte_size: u64,
    pub pointer_byte_alignment: u64,
    pub descriptor_byte_size: u64,
    pub descriptor_byte_alignment: u64,
    pub case_tag_byte_size: u64,
    pub case_tag_byte_alignment: u64,
}
