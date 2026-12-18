// Physical ABI value placement and carrier path occurrences for opaque types across boundary calls.

use crate::record::accessors::field_projection_accessors;
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageReviewBoundaryValueClass {
    BorrowedScalarReference,
    IntegerAggregate,
    Integer,
    Float,
    BorrowedReference,
    HomogeneousFloatAggregate {
        members: u8,
    },
    SystemVAggregate {
        first: PackageReviewSystemVEightbyteClass,
        second: PackageReviewSystemVEightbyteClass,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageReviewSystemVEightbyteClass {
    Integer,
    Sse,
}

pub type PackageReviewBoundaryCallingPolicy = calling_conventions::CallingPolicy;

pub type PackageReviewMachineRegister = calling_conventions::MachineRegister;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageReviewIndirectPointerLocation {
    Register(PackageReviewMachineRegister),
    Stack {
        stack_byte_offset: u32,
        alignment: u16,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageReviewBoundaryValueLocation {
    Register {
        register: PackageReviewMachineRegister,
        value_byte_offset: u32, // Byte offset of this slice within the logical value.
        byte_size: u32,
    },
    Stack {
        stack_byte_offset: u32, // Byte offset of the slot within the call frame.
        value_byte_offset: u32, // Byte offset of this slice within the logical value.
        byte_size: u32,
        alignment: u16,
    },
    Indirect {
        pointer: PackageReviewIndirectPointerLocation,
        copy_stack_byte_offset: Option<u32>, // Present when the ABI requires a caller-allocated copy slot.
        byte_size: u32,
        alignment: u16,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackageReviewBoundaryValueShape {
    pub class: PackageReviewBoundaryValueClass,
    pub byte_size: u32,
    pub alignment: u16,
}

impl PackageReviewBoundaryValueShape {
    field_projection_accessors!(valued class: PackageReviewBoundaryValueClass, byte_size: u32);
    field_projection_accessors!(valued alignment: u16);
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackageReviewBoundaryValuePlacement {
    pub shape: PackageReviewBoundaryValueShape,
    pub locations: Vec<PackageReviewBoundaryValueLocation>,
}

impl PackageReviewBoundaryValuePlacement {
    field_projection_accessors!(copied shape: PackageReviewBoundaryValueShape);
    field_projection_accessors!(sliced locations: &[PackageReviewBoundaryValueLocation]);
}

pub type PackageReviewOpaqueRepresentationMovementRole =
    calling_conventions::BoundaryOpaqueRepresentationMovementRole;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageReviewOpaqueRepresentationPathElement {
    FixedArrayElement,
    RecordField { ordinal: u16 },
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackageReviewOpaqueRepresentationOccurrence {
    pub carrier_shape_root: u16, // Index into the calling plan's `PackageReviewBoundaryShapeGraph::shapes`.
    pub role: PackageReviewOpaqueRepresentationMovementRole,
    pub path: Vec<PackageReviewOpaqueRepresentationPathElement>, // Path from the carrier root to the opaque occurrence.
    pub placement: PackageReviewBoundaryValuePlacement,
}

impl PackageReviewOpaqueRepresentationOccurrence {
    field_projection_accessors!(copied carrier_shape_root: u16);
    field_projection_accessors!(copied role: PackageReviewOpaqueRepresentationMovementRole);
    field_projection_accessors!(sliced path: &[PackageReviewOpaqueRepresentationPathElement]);
    field_projection_accessors!(borrowed placement: &PackageReviewBoundaryValuePlacement);
}
