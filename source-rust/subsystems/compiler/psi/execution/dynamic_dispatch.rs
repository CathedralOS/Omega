use semantic_vocabulary::StructuralTypeId;

use crate::{StructuralAccess, StructuralPathSegment};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct TerminalDynamicReferenceRegion {
    pub path: Vec<StructuralPathSegment>,
    pub origin: TerminalDynamicReferenceOrigin,
    pub source_path: Vec<StructuralPathSegment>,
    pub access: StructuralAccess,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TerminalDynamicReferenceOrigin {
    Parameter { argument_index: u32 },
    Invocation { carrier_type: StructuralTypeId },
}

pub type TerminalDynamicClaimPath =
    crate::types::descriptor_locations::DescriptorLocation<u32, StructuralPathSegment>;
