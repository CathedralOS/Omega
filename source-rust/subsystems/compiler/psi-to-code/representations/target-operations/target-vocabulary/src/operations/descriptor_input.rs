// Guard metadata pairing a descriptor-reading import's count scalar, buffer argument, and maximum safe byte count.

use semantic_vocabulary::IntegerType;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DescriptorInputGuard {
    pub count_scalar_argument: usize, // Index into the call's scalar argument list.
    pub structural_argument: usize,   // Index into the call's structural argument list.
    pub max_bytes: u64,               // Upper bound on bytes the import may read from the buffer.
    pub count_type: IntegerType,
}
