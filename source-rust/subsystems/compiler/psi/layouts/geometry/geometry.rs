#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StorageGeometry {
    pub byte_size: u64,
    pub byte_alignment: u64,
}

/// How a conventional sum encodes its active case discriminant in storage.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SumDiscriminantEncoding {
    /// Separate integer tag field stored at `tag_byte_offset` with geometry `tag`.
    Tagged,
    /// Two-case compact encoding: payload-free case 0 is encoded as all-zero bytes
    /// of case 1's single nonzero integer payload stored at offset 0.
    ZeroSentinel,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConventionalSumGeometry {
    pub tag_byte_offset: u64,
    pub tag: StorageGeometry,
    pub storage: StorageGeometry,
    pub common_field_offsets: Vec<u64>,
    pub payload_byte_offset: u64,
    pub case_field_offsets: Vec<Vec<u64>>,
    pub discriminant: SumDiscriminantEncoding,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AggregateGeometryError {
    EmptyCaseSet,
    ZeroAlignment,
    SizeOverflow,
}
