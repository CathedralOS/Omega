// Stable representation trust evidence for opaque types, boundary shapes,
// physical ABI movement, and target geometry.
//
// We split representation evidence into three layers: `target` freezes the
// target profile and pointer geometry, `movement` records exact ABI value
// placements and carrier paths across boundary calls, and `policy` ties a
// package's opaque declarations, producer availability, selected carriers, and
// calling demands together. This anchor also defines the flat
// `PackageReviewBoundaryShapeGraph`, where fields, parameters, and results
// reference entries in `shapes` by dense `u16` ordinals.
//
// Scope boundary: this module retains compiler-projected ABI facts and validates
// their internal associations offline. It never re-runs target lowering or reads
// source files.

mod movement;
mod policy;
mod target;

use crate::record::accessors::field_projection_accessors;
pub(crate) use movement::{PackageReviewBoundaryCallingPolicy, PackageReviewMachineRegister};
pub use movement::{
    PackageReviewBoundaryValueClass, PackageReviewBoundaryValueLocation,
    PackageReviewBoundaryValuePlacement, PackageReviewBoundaryValueShape,
    PackageReviewIndirectPointerLocation, PackageReviewOpaqueRepresentationMovementRole,
    PackageReviewOpaqueRepresentationOccurrence, PackageReviewOpaqueRepresentationPathElement,
    PackageReviewSystemVEightbyteClass,
};
pub use policy::{
    PackagePolicyRepresentation, PackagePolicyRepresentationAvailability,
    PackagePolicyRepresentationDemand, PackagePolicyRepresentationSelection,
};
pub use target::{
    PackageReviewRepresentationArchitecture, PackageReviewRepresentationObjectFormat,
    PackageReviewRepresentationTarget, PackageReviewRepresentationTargetProfile,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageReviewOpaqueRepresentationApplicationOrigin {
    NamedConformance,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageReviewOpaqueRepresentationLifecycleDisposition {
    Inert,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageReviewOpaqueRepresentationCopyDisposition {
    CheckedSemanticCopy,
    PlacementOnly,
}

// Complete checked shape graph for one representation demand.

pub type PackageReviewBoundaryShapeClass = calling_conventions::BoundaryValueClass;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackageReviewBoundaryShape {
    pub class: PackageReviewBoundaryShapeClass,
    pub byte_size: u16, // Layout size in bytes on the recorded target.
    pub alignment: u16, // Required power-of-two alignment in bytes.
}

impl PackageReviewBoundaryShape {
    field_projection_accessors!(valued class: PackageReviewBoundaryShapeClass, byte_size: u16);
    field_projection_accessors!(valued alignment: u16);
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackageReviewBoundaryShapeField {
    pub shape: u16,       // Index into `PackageReviewBoundaryShapeGraph::shapes`.
    pub byte_offset: u16, // Field offset in bytes from the enclosing record start.
}

impl PackageReviewBoundaryShapeField {
    field_projection_accessors!(valued shape: u16, byte_offset: u16);
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackageReviewBoundaryShapeGraph {
    pub shapes: Vec<PackageReviewBoundaryShape>,
    pub fields: Vec<PackageReviewBoundaryShapeField>,
    pub parameters: Vec<u16>, // Indices into `shapes` for each boundary parameter.
    pub result: Option<u16>,  // Index into `shapes` for the return value, if any.
}

impl PackageReviewBoundaryShapeGraph {
    field_projection_accessors!(sliced shapes: &[PackageReviewBoundaryShape]);
    field_projection_accessors!(sliced fields: &[PackageReviewBoundaryShapeField]);
    field_projection_accessors!(sliced parameters: &[u16]);
    field_projection_accessors!(copied result: Option<u16>);
}
