// Target-lowered structural parameters and arguments, reference-custody roots and origins, byte/element view descriptors, and flat scalar/Boolean/integer expressions.

use crate::ScalarParameterLocation;
use calling_conventions::{ValuePlacement, ValueShape};
use operation_operands::integer_arithmetic::{
    IntegerArithmetic, IntegerShiftDirection, IntegerShiftPolicy,
};
use semantic_vocabulary::{
    BlockId, IntegerType, IntegerValue, ObligationId, OperationId, PlaceId, ScalarType,
    StructuralFieldId, StructuralTypeId, ValueId,
};
use std::sync::Arc;
use terminal_psi::StructuralPathSegment;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TargetStructuralParameter {
    pub place: PlaceId,
    pub structural_type: StructuralTypeId,
    pub multiplicity: terminal_psi::StructuralMultiplicity,
    pub access: terminal_psi::StructuralAccess,
    pub projected_qualifications: Arc<[terminal_psi::StructuralPathQualification]>,
    pub shape: ValueShape,
    pub placement: ValuePlacement,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PointerSlot {
    pub byte_offset: u32, // Offset of the pointer/descriptor within the current storage region.
    pub indices: std::ops::Range<usize>, // Slice of `elements` consumed to reach this pointer slot.
    pub scalar_descriptor: bool, // True when the slot stores a `ScalarReferenceLayout` descriptor rather than a plain 8-byte pointer.
}

/// How the call obtains the argument from its retained source. The source
/// separately identifies the arrival, join, or producer that owns the bytes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StructuralArgumentDerivation {
    Owned,
    WholeBorrow,
    PrimitiveLocal,
    InlineLoan,
    /// Load each pointer in order before applying the final source byte offset.
    /// Each slot consumes its own range of selectors. The rest index the leaf.
    IndirectLoan(Arc<[PointerSlot]>),
    FixedByteView,
    FixedElementView,
    ByteOwnerView,
}

impl StructuralArgumentDerivation {
    pub const fn whole(access: terminal_psi::StructuralAccess) -> Self {
        match access {
            terminal_psi::StructuralAccess::Owned => Self::Owned,
            terminal_psi::StructuralAccess::SharedBorrow
            | terminal_psi::StructuralAccess::MutableBorrow
            | terminal_psi::StructuralAccess::WriteOnlyBorrow => Self::WholeBorrow,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TargetStructuralArgument {
    pub derivation: StructuralArgumentDerivation,
    /// Opened callable parameter receiving the stored package witness at this invocation.
    pub opened_referent: Option<StructuralTypeId>,
    pub place: PlaceId,
    pub access: terminal_psi::StructuralAccess,
    pub path: Arc<[StructuralPathSegment]>,
    pub root_structural_type: StructuralTypeId,
    pub structural_type: StructuralTypeId,
    pub shape: ValueShape,
    pub source_byte_offset: u32,
    pub fixed_array_length: Option<u64>,
    pub element_stride: Option<u32>,
    pub indices: Arc<[crate::TargetStructuralRuntimeIndex]>,
    pub source: TargetStructuralArgumentSource,
    pub destination: ValuePlacement,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TargetReferenceResult {
    pub path: Arc<[StructuralPathSegment]>,
    pub origins: Arc<[TargetReferenceOrigin]>, // Nonempty, strictly ordered alternatives for one permission carrier.
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct TargetReferenceOrigin {
    pub base: TargetReferenceOriginBase,
    pub path: Arc<[terminal_psi::ReferenceOriginProjection]>,
    pub extent: semantic_vocabulary::ReferenceOriginExtent,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum TargetReferenceOriginBase {
    /// A native caller asserted this borrow. The origin can be compared for
    /// custody, but supplies no local storage coordinate or disjointness proof.
    NativeAddress {
        machine: semantic_vocabulary::MachineId,
        operation: semantic_vocabulary::OperationId,
    },
    Storage {
        root: PlaceId,
    },
    IncomingContents {
        root: PlaceId,
        slot: Arc<[StructuralPathSegment]>,
    },
    Invocation {
        root: PlaceId,
        carrier_type: StructuralTypeId,
    },
    Provider {
        boundary: semantic_vocabulary::BoundaryMachineId,
        output: u32,
        invocations: Arc<
            [(
                semantic_vocabulary::MachineId,
                terminal_psi::InvocationOwner,
            )],
        >,
        referent: StructuralTypeId,
        access: terminal_psi::StructuralAccess,
    },
}

impl TargetReferenceOriginBase {
    pub fn root_place(&self) -> Option<PlaceId> {
        match self {
            Self::Storage { root } | Self::IncomingContents { root, .. } => Some(*root),
            Self::NativeAddress { .. } | Self::Invocation { .. } | Self::Provider { .. } => None,
        }
    }
}

impl TargetReferenceOrigin {
    // Returns `(root, exact_prefix, exact, indirect)`: stops at the first `Element`
    // wildcard so `exact_prefix` is the deepest concrete path, marks `exact = false`
    // whenever truncated or `WithinRegion`, and marks `indirect = true` if the path
    // crosses a `Referent` dereference (or comes from `IncomingContents`).
    pub fn storage_envelope(&self) -> Option<(PlaceId, Vec<StructuralPathSegment>, bool, bool)> {
        let root = self.base.root_place()?;
        if let TargetReferenceOriginBase::IncomingContents { slot, .. } = &self.base {
            return Some((root, slot.to_vec(), false, true));
        }
        let path = self
            .path
            .iter()
            .map_while(|projection| match projection {
                terminal_psi::ReferenceOriginProjection::Exact(segment) => Some(segment.clone()),
                terminal_psi::ReferenceOriginProjection::Element => None,
            })
            .collect::<Vec<_>>();
        let exact = self.extent == semantic_vocabulary::ReferenceOriginExtent::Projected
            && path.len() == self.path.len();
        let indirect = self
            .path
            .contains(&terminal_psi::ReferenceOriginProjection::Exact(
                StructuralPathSegment::Referent,
            ));
        Some((root, path, exact, indirect))
    }

    pub fn exact_path(&self) -> Option<Vec<StructuralPathSegment>> {
        if !matches!(self.base, TargetReferenceOriginBase::Storage { .. })
            || self.extent != semantic_vocabulary::ReferenceOriginExtent::Projected
            || !self.path.iter().all(|projection| {
                matches!(
                    projection,
                    terminal_psi::ReferenceOriginProjection::Exact(_)
                )
            })
        {
            return None;
        }
        let mut exact = Vec::with_capacity(self.path.len());
        for projection in self.path.iter() {
            if let terminal_psi::ReferenceOriginProjection::Exact(segment) = projection {
                exact.push(segment.clone());
            }
        }
        Some(exact)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum ReferenceRoot {
    Place(PlaceId),
    Ingress(PlaceId, Arc<[StructuralPathSegment]>),
    Alternatives(Arc<[TargetReferenceOrigin]>),
}

impl ReferenceRoot {
    pub fn incoming_contents(root: PlaceId, slot: impl Into<Arc<[StructuralPathSegment]>>) -> Self {
        Self::Alternatives(Arc::from([TargetReferenceOrigin {
            base: TargetReferenceOriginBase::IncomingContents {
                root,
                slot: slot.into(),
            },
            path: Arc::from([]),
            extent: semantic_vocabulary::ReferenceOriginExtent::Projected,
        }]))
    }

    pub fn projected(&self, suffix: &[StructuralPathSegment]) -> Self {
        if suffix.is_empty() {
            return self.clone();
        }
        match self {
            Self::Place(root) => Self::Ingress(*root, Arc::from(suffix)),
            Self::Ingress(root, path) => {
                let mut next = Vec::with_capacity(path.len() + suffix.len());
                next.extend_from_slice(path);
                next.extend_from_slice(suffix);
                Self::Ingress(*root, Arc::from(next))
            }
            Self::Alternatives(_) => {
                let projections = suffix
                    .iter()
                    .cloned()
                    .map(terminal_psi::ReferenceOriginProjection::Exact)
                    .collect::<Vec<_>>();
                self.projected_family(
                    &projections,
                    semantic_vocabulary::ReferenceOriginExtent::Projected,
                )
            }
        }
    }

    pub fn projected_family(
        &self,
        suffix: &[terminal_psi::ReferenceOriginProjection],
        extent: semantic_vocabulary::ReferenceOriginExtent,
    ) -> Self {
        if suffix.is_empty() && extent == semantic_vocabulary::ReferenceOriginExtent::Projected {
            return self.clone();
        }
        let mut origins = self.origins();
        for origin in &mut origins {
            // Once an origin is already `WithinRegion`, further projections stay
            // inside that region rather than narrowing its path.
            if origin.extent == semantic_vocabulary::ReferenceOriginExtent::Projected {
                if !suffix.is_empty() {
                    let mut next_path = Vec::with_capacity(origin.path.len() + suffix.len());
                    next_path.extend_from_slice(&origin.path);
                    next_path.extend_from_slice(suffix);
                    origin.path = Arc::from(next_path);
                }
                origin.extent = extent;
            }
        }
        // Collapse a single exact storage origin back to `Ingress`; otherwise keep
        // `Alternatives` strictly sorted and deduplicated for canonical equality.
        if origins.len() == 1
            && let Some(path) = origins[0].exact_path()
            && let Some(root) = origins[0].base.root_place()
        {
            Self::Ingress(root, Arc::from(path))
        } else {
            if origins.len() > 1 && !origins.windows(2).all(|pair| pair[0] < pair[1]) {
                if !origins.is_sorted() {
                    origins.sort_unstable();
                }
                origins.dedup();
            }
            Self::Alternatives(Arc::from(origins))
        }
    }

    pub fn origins(&self) -> Vec<TargetReferenceOrigin> {
        match self {
            Self::Place(root) => vec![TargetReferenceOrigin {
                base: TargetReferenceOriginBase::Storage { root: *root },
                extent: semantic_vocabulary::ReferenceOriginExtent::Projected,
                path: Arc::from([]),
            }],
            Self::Ingress(root, path) => vec![TargetReferenceOrigin {
                base: TargetReferenceOriginBase::Storage { root: *root },
                extent: semantic_vocabulary::ReferenceOriginExtent::Projected,
                path: path
                    .iter()
                    .cloned()
                    .map(terminal_psi::ReferenceOriginProjection::Exact)
                    .collect(),
            }],
            Self::Alternatives(origins) => origins.to_vec(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TargetStructuralArgumentSource {
    StructuralHome {
        psi_operation: OperationId,
    },
    EstablishedPrimitiveLocal {
        psi_operation: semantic_vocabulary::OperationId,
    },
    Placement(ValuePlacement),
    BlockParameter {
        block: semantic_vocabulary::BlockId,
        place: PlaceId,
    },
    EstablishedByteView {
        psi_operation: OperationId,
    },
    EstablishedElementView {
        psi_operation: OperationId,
    },
}

impl From<ValuePlacement> for TargetStructuralArgumentSource {
    fn from(placement: ValuePlacement) -> Self {
        Self::Placement(placement)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TargetByteView {
    Result {
        psi_operation: OperationId,
        place: PlaceId,
        structural_type: StructuralTypeId,
    },
    Owned {
        psi_operation: OperationId,
        place: PlaceId,
        structural_type: StructuralTypeId,
    },
    Literal {
        psi_operation: OperationId,
        place: PlaceId,
        structural_type: StructuralTypeId,
    },
    BlockParameter {
        block: BlockId,
        place: PlaceId,
        structural_type: StructuralTypeId,
    },
    Parameter {
        place: PlaceId,
        placement: ValuePlacement,
    },
    Subslice {
        psi_operation: OperationId,
        place: PlaceId,
        source: terminal_psi::StructuralArgument,
        indices: Arc<[crate::TargetStructuralRuntimeIndex]>,
        start: TargetIntegerOperand,
        end: TargetIntegerOperand,
        length: ValueId,
        obligation: ObligationId,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TargetElementView {
    Result {
        psi_operation: OperationId,
        place: PlaceId,
        structural_type: StructuralTypeId,
    },
    BlockParameter {
        block: BlockId,
        place: PlaceId,
        structural_type: StructuralTypeId,
    },
    Parameter {
        place: PlaceId,
        placement: ValuePlacement,
    },
    Established {
        psi_operation: OperationId,
        place: PlaceId,
        structural_type: StructuralTypeId,
        element: StructuralTypeId,
        root_structural_type: StructuralTypeId,
        source_byte_offset: u32,
        indices: Arc<[crate::TargetStructuralRuntimeIndex]>,
        extent: TargetViewExtent,
        region: TargetElementViewRegion,
        element_stride: u32,
        source: TargetStructuralArgumentSource,
        /// Physical placement alone cannot recover the borrowed path or access.
        source_argument: terminal_psi::StructuralArgument,
    },
    Subslice {
        psi_operation: OperationId,
        place: PlaceId,
        source: terminal_psi::StructuralArgument,
        indices: Arc<[crate::TargetStructuralRuntimeIndex]>,
        start: TargetIntegerOperand,
        end: TargetIntegerOperand,
        length: ValueId,
        obligation: ObligationId,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TargetViewExtent {
    Fixed(u64),
    LiveLength,
    StoredLength,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TargetElementViewRegion {
    WholeCollection,
    WholeRepresentation {
        source_length: ValueId,
        obligation: ObligationId,
    },
    RepresentationBytes {
        start: TargetIntegerOperand,
        end: TargetIntegerOperand,
        obligation: ObligationId,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TargetScalarImmediate {
    Boolean(bool),
    Integer {
        scalar_type: IntegerType,
        value: IntegerValue,
    },
}

impl TargetScalarImmediate {
    pub const fn scalar_type(self) -> ScalarType {
        match self {
            Self::Boolean(_) => ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            Self::Integer { scalar_type, .. } => ScalarType::Integer(scalar_type),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TargetScalarExpression {
    Source(crate::TargetUnitScalarArgumentSource),
    IeeeFloatElementViewRead {
        format: semantic_vocabulary::IeeeFloatFormat,
        psi_operation: semantic_vocabulary::OperationId,
        source_value: semantic_vocabulary::ValueId,
        source: terminal_psi::StructuralArgument,
        indices: Arc<[crate::TargetStructuralRuntimeIndex]>,
        index: TargetIntegerOperand,
        length: semantic_vocabulary::ValueId,
        obligation: semantic_vocabulary::ObligationId,
        path: Arc<[terminal_psi::StructuralPathSegment]>,
        element_byte_offset: u32,
    },
    Boolean(TargetBooleanExpression),
    Integer {
        scalar_type: IntegerType,
        expression: TargetIntegerExpression,
    },
}

impl TargetScalarExpression {
    pub const fn scalar_type(&self) -> ScalarType {
        match self {
            Self::Source(source) => source.scalar_type(),
            Self::IeeeFloatElementViewRead { format, .. } => ScalarType::IeeeFloat(*format),
            Self::Boolean(TargetBooleanExpression::ElementViewRead { width, .. }) => {
                ScalarType::BooleanBits(*width)
            }
            Self::Boolean(_) => ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            Self::Integer { scalar_type, .. } => ScalarType::Integer(*scalar_type),
        }
    }
}

/// Materialized boolean operand referencing an already-defined SSA value, not a nested recipe.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TargetBooleanOperand {
    BlockParameter(TargetScalarBlockValue),
    ScalarHome(crate::TargetUnitScalarHomeRequirement),
    Immediate {
        source_value: ValueId,
        value: bool,
    },
    Parameter {
        source_value: ValueId,
        parameter_index: usize,
        location: ScalarParameterLocation,
    },
}

impl TargetBooleanOperand {
    pub const fn operand_value(self) -> ValueId {
        match self {
            Self::BlockParameter(parameter) => parameter.value,
            Self::ScalarHome(home) => home.source_value,
            Self::Immediate { source_value, .. } | Self::Parameter { source_value, .. } => {
                source_value
            }
        }
    }
}

impl From<TargetBooleanOperand> for TargetBooleanExpression {
    fn from(operand: TargetBooleanOperand) -> Self {
        match operand {
            TargetBooleanOperand::BlockParameter(parameter) => Self::BlockParameter(parameter),
            TargetBooleanOperand::ScalarHome(home) => Self::ScalarHome(home),
            TargetBooleanOperand::Immediate {
                source_value,
                value,
            } => Self::Immediate {
                source_value,
                value,
            },
            TargetBooleanOperand::Parameter {
                source_value,
                parameter_index,
                location,
            } => Self::Parameter {
                source_value,
                parameter_index,
                location,
            },
        }
    }
}

/// Materialized integer operand referencing an already-defined SSA value, not a nested recipe.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TargetIntegerOperand {
    BlockParameter(TargetScalarBlockValue),
    ScalarHome(crate::TargetUnitScalarHomeRequirement),
    Immediate {
        source_value: ValueId,
        value: IntegerValue,
    },
    Parameter {
        source_value: ValueId,
        parameter_index: usize,
        location: ScalarParameterLocation,
    },
}

impl TargetIntegerOperand {
    pub const fn operand_value(self) -> ValueId {
        match self {
            Self::BlockParameter(parameter) => parameter.value,
            Self::ScalarHome(home) => home.source_value,
            Self::Immediate { source_value, .. } | Self::Parameter { source_value, .. } => {
                source_value
            }
        }
    }
}

impl From<TargetIntegerOperand> for TargetIntegerExpression {
    fn from(operand: TargetIntegerOperand) -> Self {
        match operand {
            TargetIntegerOperand::BlockParameter(parameter) => Self::BlockParameter(parameter),
            TargetIntegerOperand::ScalarHome(home) => Self::ScalarHome(home),
            TargetIntegerOperand::Immediate {
                source_value,
                value,
            } => Self::Immediate {
                source_value,
                value,
            },
            TargetIntegerOperand::Parameter {
                source_value,
                parameter_index,
                location,
            } => Self::Parameter {
                source_value,
                parameter_index,
                location,
            },
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TargetBooleanExpression {
    BlockParameter(TargetScalarBlockValue),
    ScalarHome(crate::TargetUnitScalarHomeRequirement),
    Immediate {
        source_value: ValueId,
        value: bool,
    },
    Parameter {
        source_value: ValueId,
        parameter_index: usize,
        location: ScalarParameterLocation,
    },
    ElementViewRead {
        width: semantic_vocabulary::BooleanWidth,
        psi_operation: OperationId,
        source_value: ValueId,
        source: terminal_psi::StructuralArgument,
        indices: Arc<[crate::TargetStructuralRuntimeIndex]>,
        index: TargetIntegerOperand,
        length: ValueId,
        obligation: semantic_vocabulary::ObligationId,
        path: Arc<[terminal_psi::StructuralPathSegment]>,
        element_byte_offset: u32,
    },
    StructuralField {
        psi_operation: OperationId,
        source_value: ValueId,
        source: PlaceId,
        field: StructuralFieldId,
        source_placement: ValuePlacement,
        field_byte_offset: u32,
    },
    Not {
        psi_operation: OperationId,
        operand: TargetBooleanOperand,
    },
    Equal {
        psi_operation: OperationId,
        left_width: Option<semantic_vocabulary::BooleanWidth>,
        right_width: Option<semantic_vocabulary::BooleanWidth>,
        left: TargetBooleanOperand,
        right: TargetBooleanOperand,
    },
    IntegerEqual {
        psi_operation: OperationId,
        scalar_type: IntegerType,
        right_scalar_type: IntegerType,
        left: TargetIntegerOperand,
        right: TargetIntegerOperand,
    },
    IntegerLessThan {
        psi_operation: OperationId,
        scalar_type: IntegerType,
        right_scalar_type: IntegerType,
        left: TargetIntegerOperand,
        right: TargetIntegerOperand,
    },
    IntegerLessOrEqual {
        psi_operation: OperationId,
        scalar_type: IntegerType,
        right_scalar_type: IntegerType,
        left: TargetIntegerOperand,
        right: TargetIntegerOperand,
    },
    ByteSequencePredicate {
        psi_operation: OperationId,
        source_value: ValueId,
        operand: terminal_psi::control_flow::ByteSequenceOperand,
        predicate: terminal_psi::ByteSequencePredicate,
    },
    ByteSequenceEqual {
        psi_operation: OperationId,
        source_value: ValueId,
        left: terminal_psi::control_flow::ByteSequenceOperand,
        right: terminal_psi::control_flow::ByteSequenceOperand,
    },
}

impl TargetBooleanExpression {
    pub const fn as_operand(&self) -> Option<TargetBooleanOperand> {
        match *self {
            Self::BlockParameter(parameter) => {
                Some(TargetBooleanOperand::BlockParameter(parameter))
            }
            Self::ScalarHome(home) => Some(TargetBooleanOperand::ScalarHome(home)),
            Self::Immediate {
                source_value,
                value,
            } => Some(TargetBooleanOperand::Immediate {
                source_value,
                value,
            }),
            Self::Parameter {
                source_value,
                parameter_index,
                location,
            } => Some(TargetBooleanOperand::Parameter {
                source_value,
                parameter_index,
                location,
            }),
            Self::ElementViewRead { .. }
            | Self::StructuralField { .. }
            | Self::Not { .. }
            | Self::Equal { .. }
            | Self::IntegerEqual { .. }
            | Self::IntegerLessThan { .. }
            | Self::IntegerLessOrEqual { .. }
            | Self::ByteSequencePredicate { .. }
            | Self::ByteSequenceEqual { .. } => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TargetIntegerExpression {
    BlockParameter(TargetScalarBlockValue),
    ScalarHome(crate::TargetUnitScalarHomeRequirement),
    ByteSequenceRead {
        psi_operation: OperationId,
        source_value: ValueId,
        source: terminal_psi::StructuralArgument,
        indices: Arc<[crate::TargetStructuralRuntimeIndex]>,
        index: TargetIntegerOperand,
        length: ValueId,
        obligation: semantic_vocabulary::ObligationId,
    },
    ByteSequenceLength {
        psi_operation: OperationId,
        source_value: ValueId,
        source: terminal_psi::StructuralArgument,
        indices: Arc<[crate::TargetStructuralRuntimeIndex]>,
        length_byte_offset: u32,
    },
    ElementViewRead {
        psi_operation: OperationId,
        source_value: ValueId,
        source: terminal_psi::StructuralArgument,
        indices: Arc<[crate::TargetStructuralRuntimeIndex]>,
        index: TargetIntegerOperand,
        length: ValueId,
        obligation: semantic_vocabulary::ObligationId,
        path: Arc<[terminal_psi::StructuralPathSegment]>,
        element_byte_offset: u32,
    },
    ElementViewLength {
        psi_operation: OperationId,
        source_value: ValueId,
        source: terminal_psi::StructuralArgument,
        indices: Arc<[crate::TargetStructuralRuntimeIndex]>,
        length_byte_offset: u32,
    },
    Immediate {
        source_value: ValueId,
        value: IntegerValue,
    },
    Parameter {
        source_value: ValueId,
        parameter_index: usize,
        location: ScalarParameterLocation,
    },
    StructuralField {
        psi_operation: OperationId,
        source_value: ValueId,
        source: PlaceId,
        field: StructuralFieldId,
        source_placement: ValuePlacement,
        field_byte_offset: u32,
        integer_type: IntegerType,
    },
    BitwiseNot {
        psi_operation: OperationId,
        operand: TargetIntegerOperand,
    },
    BitOp {
        psi_operation: OperationId,
        operation: semantic_vocabulary::ScalarBitOperation,
        operand: TargetIntegerOperand,
    },
    IntegerWiden {
        psi_operation: OperationId,
        source_type: IntegerType,
        operand: TargetIntegerOperand,
    },
    IntegerExactCast {
        psi_operation: OperationId,
        obligation: semantic_vocabulary::ObligationId,
        source_type: IntegerType,
        operand: TargetIntegerOperand,
    },
    BitwiseAnd {
        psi_operation: OperationId,
        left: TargetIntegerOperand,
        right: TargetIntegerOperand,
    },
    BitwiseOr {
        psi_operation: OperationId,
        left: TargetIntegerOperand,
        right: TargetIntegerOperand,
    },
    BitwiseXor {
        psi_operation: OperationId,
        left: TargetIntegerOperand,
        right: TargetIntegerOperand,
    },
    Shift {
        psi_operation: OperationId,
        policy: IntegerShiftPolicy,
        direction: IntegerShiftDirection,
        count_type: IntegerType,
        value: TargetIntegerOperand,
        count: TargetIntegerOperand,
    },
    Arithmetic {
        psi_operation: OperationId,
        arithmetic: IntegerArithmetic,
        left: TargetIntegerOperand,
        right: TargetIntegerOperand,
    },
    Trapping {
        psi_operation: OperationId,
        primitive: terminal_psi::TrappingIntegerPrimitive,
        operand_type: IntegerType,
        left: TargetIntegerOperand,
        right: Option<TargetIntegerOperand>,
    },
}

impl TargetIntegerExpression {
    pub const fn as_operand(&self) -> Option<TargetIntegerOperand> {
        match *self {
            Self::BlockParameter(parameter) => {
                Some(TargetIntegerOperand::BlockParameter(parameter))
            }
            Self::ScalarHome(home) => Some(TargetIntegerOperand::ScalarHome(home)),
            Self::Immediate {
                source_value,
                value,
            } => Some(TargetIntegerOperand::Immediate {
                source_value,
                value,
            }),
            Self::Parameter {
                source_value,
                parameter_index,
                location,
            } => Some(TargetIntegerOperand::Parameter {
                source_value,
                parameter_index,
                location,
            }),
            Self::ByteSequenceRead { .. }
            | Self::ByteSequenceLength { .. }
            | Self::ElementViewRead { .. }
            | Self::ElementViewLength { .. }
            | Self::StructuralField { .. }
            | Self::BitwiseNot { .. }
            | Self::BitOp { .. }
            | Self::IntegerWiden { .. }
            | Self::IntegerExactCast { .. }
            | Self::BitwiseAnd { .. }
            | Self::BitwiseOr { .. }
            | Self::BitwiseXor { .. }
            | Self::Shift { .. }
            | Self::Arithmetic { .. }
            | Self::Trapping { .. } => None,
        }
    }

    /// An operand consumes an already-defined value, not a new arithmetic
    /// recipe. These carriers retain its identity without an old-body lookup.
    pub const fn operand_value(&self) -> Option<ValueId> {
        match self.as_operand() {
            Some(operand) => Some(operand.operand_value()),
            None => None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TargetScalarBlockValue {
    pub block: BlockId,
    pub value: ValueId,
    pub scalar_type: ScalarType,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CoreResidentValueSource {
    Scalar {
        value: semantic_vocabulary::ValueId,
        scalar_type: semantic_vocabulary::ScalarType,
        byte_size: u32,
    },
    Structural {
        source: terminal_psi::StructuralArgument,
        pointer_offsets: Arc<[u32]>,
        byte_offset: u32,
        byte_size: u32,
    },
    ZeroBytes {
        byte_length: semantic_vocabulary::ValueId,
    },
    CopyBytes {
        source_address: semantic_vocabulary::ValueId,
        byte_length: semantic_vocabulary::ValueId,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CoreResidentAddressSource {
    ScalarAddress(semantic_vocabulary::ValueId),
    Slice {
        base: semantic_vocabulary::ValueId,
        count: semantic_vocabulary::ValueId,
    },
    PinnedField {
        source: terminal_psi::StructuralArgument,
        pointer_offsets: Arc<[u32]>,
        addr_offset: u32,
        field_byte_offset: u32,
    },
    PlaceAddress {
        source: terminal_psi::StructuralArgument,
        pointer_offsets: Arc<[u32]>,
        byte_offset: u32,
    },
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn storage_envelope_marks_within_region_origin_non_exact() {
        let root = PlaceId::new(42).expect("nonzero place id");
        let path: Arc<[terminal_psi::ReferenceOriginProjection]> = Arc::from([
            terminal_psi::ReferenceOriginProjection::Exact(StructuralPathSegment::FixedIndex(1)),
            terminal_psi::ReferenceOriginProjection::Exact(StructuralPathSegment::Referent),
        ]);
        let projected = TargetReferenceOrigin {
            base: TargetReferenceOriginBase::Storage { root },
            path: Arc::clone(&path),
            extent: semantic_vocabulary::ReferenceOriginExtent::Projected,
        };
        let within_region = TargetReferenceOrigin {
            base: TargetReferenceOriginBase::Storage { root },
            path,
            extent: semantic_vocabulary::ReferenceOriginExtent::WithinRegion,
        };

        let expected_path = vec![
            StructuralPathSegment::FixedIndex(1),
            StructuralPathSegment::Referent,
        ];
        assert_eq!(
            projected.storage_envelope(),
            Some((root, expected_path.clone(), true, true))
        );
        assert_eq!(
            within_region.storage_envelope(),
            Some((root, expected_path, false, true))
        );
        assert!(projected.exact_path().is_some());
        assert!(within_region.exact_path().is_none());
    }
}
