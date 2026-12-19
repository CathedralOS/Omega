// We answer structural-place declaration, root-producer, path-descent, and
// CFG dominator queries over a `PsiOptimizationFunction` and its unit.

use abstract_operations::AbstractOperation as O;
use semantic_vocabulary::{
    BlockId, CanonicalStructuralPathSegment, OperationId, PlaceId, StructuralCaseId,
    StructuralFieldId, StructuralPlaceKind, StructuralTypeId,
};
use terminal_psi::{
    StructuralCaseDeclaration, StructuralFieldDeclaration, StructuralFieldType,
    StructuralPlaceDeclaration, StructuralTypeShape, record_or_mixed_shape_pattern,
};

use super::{PsiOptimizationFunction, PsiOptimizationUnit};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RootProducer {
    None,
    Record(OperationId),
    Variant(OperationId, StructuralCaseId),
    Zeroed(OperationId),
}

impl RootProducer {
    pub const fn operation(&self) -> Option<OperationId> {
        match self {
            Self::Record(operation) | Self::Variant(operation, _) | Self::Zeroed(operation) => {
                Some(*operation)
            }
            Self::None => None,
        }
    }
}

pub struct FieldEvidence<'a> {
    pub declaration: &'a StructuralPlaceDeclaration,
    pub root_type: Option<StructuralTypeId>, // `None` if the place kind references a parameter or result absent from the function.
    pub root_producer: RootProducer, // `RootProducer::None` for non-operation places or producers outside `EstablishRecord`/`Case`/`Zeroed`.
}

pub fn field_evidence<'a>(
    function: &'a PsiOptimizationFunction,
    place: PlaceId,
) -> Option<FieldEvidence<'a>> {
    let declaration = function.structural_place(place)?;
    Some(FieldEvidence {
        declaration,
        root_type: declared_structural_type(function, declaration),
        root_producer: root_producer(function, declaration),
    })
}

pub fn root_producer(
    function: &PsiOptimizationFunction,
    declaration: &StructuralPlaceDeclaration,
) -> RootProducer {
    let StructuralPlaceKind::OperationResult { producer, .. } = declaration.kind else {
        return RootProducer::None;
    };
    for node in function.block_nodes() {
        match &node.operation {
            O::EstablishRecord {
                psi_operation,
                result,
                ..
            } if *psi_operation == producer && result.place == declaration.id => {
                return RootProducer::Record(producer);
            }
            O::EstablishCase {
                psi_operation,
                result,
                result_case,
                ..
            } if *psi_operation == producer && result.place == declaration.id => {
                return RootProducer::Variant(producer, *result_case);
            }
            O::EstablishZeroedStructural {
                psi_operation,
                result,
            } if *psi_operation == producer && result.place == declaration.id => {
                return RootProducer::Zeroed(producer);
            }
            O::EstablishActivationClaim { .. }
            | O::ReleaseActivationClaim { .. }
            | O::SplitActivationClaim { .. }
            | O::MergeActivationClaim { .. }
            | O::EstablishNativeCodeLayout { .. }
            | O::MachineAddress { .. }
            | O::ActivateTaskRegister { .. }
            | O::ReloadSegmentDescriptors { .. }
            | O::ReadSegmentSelector { .. }
            | O::ReadTaskRegister { .. }
            | O::GlobalDescriptorTable { .. }
            | O::FxState { .. }
            | O::ObserveStorageLocation { .. }
            | O::EstablishScalarArray { .. }
            | O::EstablishStructuralArray { .. }
            | O::EstablishPrimitiveLocal { .. }
            | O::PrimitiveLocalStore { .. }
            | O::PrimitiveScalarRead { .. }
            | O::StructuralCaseMembership { .. }
            | O::ByteSequenceSubslice { .. }
            | O::ByteSequenceRead { .. }
            | O::ByteSequencePredicate { .. }
            | O::ByteSequenceEqual { .. }
            | O::ByteSequenceWrite { .. }
            | O::StructuralByteSequenceFieldByteStore { .. }
            | O::ByteSequenceStore { .. }
            | O::StructuralByteSequenceFieldStore { .. }
            | O::StructuralByteViewFieldStore { .. }
            | O::StructuralByteSequenceFieldRead { .. }
            | O::StructuralByteSequenceFieldLength { .. }
            | O::ByteSequenceLength { .. }
            | O::EstablishElementView { .. }
            | O::ElementViewLength { .. }
            | O::ElementViewRead { .. }
            | O::ElementViewWrite { .. }
            | O::ElementViewSubslice { .. }
            | O::ElementViewFixedArray { .. }
            | O::WriteOnlyPrimitiveStore { .. }
            | O::StructuralScalarFieldStore { .. }
            | O::MoveStructuralField { .. }
            | O::MoveStructuralValue { .. }
            | O::DecomposeStructuralValue { .. }
            | O::TransformContent { .. }
            | O::PackedIntegerUnary { .. }
            | O::PackedIntegerBinary { .. }
            | O::PackedFloatUnary { .. }
            | O::PackedFloatBinary { .. }
            | O::PackedIntegerTernary { .. }
            | O::PackedFloatTernary { .. }
            | O::StructuralLeafCopy { .. }
            | O::StoreStructuralField { .. }
            | O::AtomicEvent { .. }
            | O::EstablishCase { .. }
            | O::EstablishByteSequenceConcatenation { .. }
            | O::EstablishByteSequenceLiteral { .. }
            | O::EstablishTrivialAffineLocal { .. }
            | O::EstablishZeroedStructural { .. }
            | O::EstablishStructuralLocal { .. }
            | O::EstablishRecord { .. }
            | O::CallStructural { .. }
            | O::SelectMachine { .. }
            | O::BoundaryCall { .. }
            | O::PortWrite { .. }
            | O::RegisterAccess { .. }
            | O::Call { .. }
            | O::IntegerConstant { .. }
            | O::IeeeFloatConstant { .. }
            | O::FloatResultPolicy { .. }
            | O::NearestIeeeFloatFusedMultiplyAdd { .. }
            | O::IeeeFloatCompare { .. }
            | O::BooleanConstant { .. }
            | O::StructuralScalarFieldRead { .. }
            | O::BooleanNot { .. }
            | O::BooleanEqual { .. }
            | O::IntegerEqual { .. }
            | O::IntegerLessThan { .. }
            | O::IntegerLessOrEqual { .. }
            | O::IntegerBitwiseNot { .. }
            | O::IntegerBitOp { .. }
            | O::IntegerWiden { .. }
            | O::IntegerExactCast { .. }
            | O::ScalarRepresentationView { .. }
            | O::IntegerBitwiseAnd { .. }
            | O::IntegerBitwiseOr { .. }
            | O::IntegerBitwiseXor { .. }
            | O::IntegerShift { .. }
            | O::IntegerArithmetic { .. }
            | O::TrappingInteger { .. }
            | O::Jump { .. }
            | O::Conditional { .. }
            | O::StructuralCase { .. }
            | O::Return { .. }
            | O::ReturnUnit { .. }
            | O::ReturnStructural { .. }
            | O::EstablishAccessReference { .. }
            | O::BorrowAt { .. }
            | O::UpgradeMutability { .. }
            | O::EstablishReference { .. }
            | O::ReleaseReference { .. }
            | O::EliminateEmpty { .. }
            | O::InvokeNoNormal { .. }
            | O::ExternalCompletion { .. }
            | O::Crash { .. }
            | O::PrivilegeExit { .. } => {}
        }
    }
    RootProducer::None
}

pub fn declared_structural_type(
    function: &PsiOptimizationFunction,
    declaration: &StructuralPlaceDeclaration,
) -> Option<StructuralTypeId> {
    match declaration.kind {
        StructuralPlaceKind::OperationResult {
            structural_type, ..
        }
        | StructuralPlaceKind::ByteSequenceLiteral {
            structural_type, ..
        }
        | StructuralPlaceKind::TrivialAffineLocal {
            structural_type, ..
        } => Some(structural_type),
        StructuralPlaceKind::ProviderAttachment { attachment, .. } => Some(attachment),
        StructuralPlaceKind::Parameter { .. } => function
            .structural_parameter(declaration.id)
            .map(|parameter| parameter.structural_type),
        StructuralPlaceKind::BlockParameter { .. } => function
            .block_structural_parameters()
            .find(|parameter| parameter.place == declaration.id)
            .map(|parameter| parameter.structural_type),
        StructuralPlaceKind::Result => function
            .result
            .structural()
            .and_then(|result| (result.place == declaration.id).then_some(result.structural_type)),
    }
}

pub fn shape(
    unit: &PsiOptimizationUnit,
    type_id: StructuralTypeId,
) -> Option<&StructuralTypeShape> {
    let slice = unit.structural_types.as_slice();
    if let Some(index) = (type_id.get() as usize).checked_sub(1)
        && let Some(entry) = slice.get(index)
        && entry.id == type_id
    {
        return Some(&entry.shape);
    }
    slice
        .iter()
        .find(|entry| entry.id == type_id)
        .map(|entry| &entry.shape)
}

fn record_fields(
    unit: &PsiOptimizationUnit,
    current: StructuralTypeId,
) -> Option<&[StructuralFieldDeclaration]> {
    match shape(unit, current)? {
        record_or_mixed_shape_pattern!(fields) => Some(fields),
        StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::PrimitiveScalar(_)
        | StructuralTypeShape::ByteSequence(_)
        | StructuralTypeShape::ElementView { .. }
        | StructuralTypeShape::FixedArray { .. }
        | StructuralTypeShape::Sum { .. }
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::TypeParameter => None,
    }
}

pub(crate) fn descended_field_id(
    unit: &PsiOptimizationUnit,
    current: StructuralTypeId,
    identity: StructuralFieldId,
) -> Option<(StructuralFieldId, StructuralTypeId)> {
    descended_field_matching(unit, current, |field| field.id == identity)
}

pub(crate) fn descended_field_matching(
    unit: &PsiOptimizationUnit,
    current: StructuralTypeId,
    matching: impl Fn(&StructuralFieldDeclaration) -> bool,
) -> Option<(StructuralFieldId, StructuralTypeId)> {
    let fields = record_fields(unit, current)?;
    let field = fields.iter().find(|field| matching(field))?;
    match field.field_type {
        StructuralFieldType::Structural(next) => Some((field.id, next)),
        StructuralFieldType::Scalar(_)
        | StructuralFieldType::Atomic(_)
        | StructuralFieldType::AtomicBoundedInteger(_)
        | StructuralFieldType::BoundedInteger(_)
        | StructuralFieldType::RefinedScalar(_)
        | StructuralFieldType::IeeeFloat(_)
        | StructuralFieldType::ByteSequence(_)
        | StructuralFieldType::PredicateByteSequence { .. }
        | StructuralFieldType::Erased { .. } => None,
    }
}

#[derive(Debug, Clone, Copy)]
pub enum Position<'a> {
    Type(StructuralTypeId),
    CasePayload(&'a StructuralCaseDeclaration),
}

impl<'a> Position<'a> {
    pub fn descend(
        self,
        unit: &'a PsiOptimizationUnit,
        segment: &CanonicalStructuralPathSegment,
    ) -> Option<Position<'a>> {
        match (self, segment) {
            (Self::Type(current), CanonicalStructuralPathSegment::Referent) => {
                match shape(unit, current)? {
                    StructuralTypeShape::Reference { referent, access }
                        if *access != terminal_psi::StructuralAccess::WriteOnlyBorrow =>
                    {
                        Some(Self::Type(*referent))
                    }
                    StructuralTypeShape::Opaque
                    | StructuralTypeShape::BorrowingOpaque { .. }
                    | StructuralTypeShape::Reference { .. }
                    | StructuralTypeShape::PrimitiveScalar(_)
                    | StructuralTypeShape::ByteSequence(_)
                    | StructuralTypeShape::ElementView { .. }
                    | StructuralTypeShape::Record { .. }
                    | StructuralTypeShape::FixedArray { .. }
                    | StructuralTypeShape::Sum { .. }
                    | StructuralTypeShape::Mixed { .. }
                    | StructuralTypeShape::TargetSum { .. }
                    | StructuralTypeShape::AtomicCell(_)
                    | StructuralTypeShape::TypeParameter => None,
                }
            }
            (Self::Type(current), CanonicalStructuralPathSegment::Field(identity)) => {
                descended_field_id(unit, current, *identity).map(|(_, next)| Self::Type(next))
            }
            (Self::Type(current), CanonicalStructuralPathSegment::FixedIndex(_)) => {
                match shape(unit, current)? {
                    StructuralTypeShape::FixedArray { element, .. } => Some(Self::Type(*element)),
                    StructuralTypeShape::Opaque
                    | StructuralTypeShape::BorrowingOpaque { .. }
                    | StructuralTypeShape::Reference { .. }
                    | StructuralTypeShape::PrimitiveScalar(_)
                    | StructuralTypeShape::ByteSequence(_)
                    | StructuralTypeShape::ElementView { .. }
                    | StructuralTypeShape::Record { .. }
                    | StructuralTypeShape::Sum { .. }
                    | StructuralTypeShape::Mixed { .. }
                    | StructuralTypeShape::TargetSum { .. }
                    | StructuralTypeShape::AtomicCell(_)
                    | StructuralTypeShape::TypeParameter => None,
                }
            }
            (Self::Type(current), CanonicalStructuralPathSegment::Case(identity)) => {
                roster_cases(unit, current)?
                    .iter()
                    .find(|case| case.id == *identity)
                    .map(Self::CasePayload)
            }
            (Self::CasePayload(case), CanonicalStructuralPathSegment::Field(identity)) => {
                match case
                    .fields
                    .iter()
                    .find(|field| field.id == *identity)?
                    .field_type
                {
                    StructuralFieldType::Structural(next) => Some(Self::Type(next)),
                    StructuralFieldType::Scalar(_)
                    | StructuralFieldType::Atomic(_)
                    | StructuralFieldType::AtomicBoundedInteger(_)
                    | StructuralFieldType::BoundedInteger(_)
                    | StructuralFieldType::RefinedScalar(_)
                    | StructuralFieldType::IeeeFloat(_)
                    | StructuralFieldType::ByteSequence(_)
                    | StructuralFieldType::PredicateByteSequence { .. }
                    | StructuralFieldType::Erased { .. } => None,
                }
            }
            (Self::CasePayload(_), _) => None,
        }
    }

    pub fn field_declaration(
        self,
        unit: &'a PsiOptimizationUnit,
        field: StructuralFieldId,
    ) -> Option<&'a StructuralFieldDeclaration> {
        let fields = match self {
            Self::Type(current) => record_fields(unit, current)?,
            Self::CasePayload(case) => case.fields.as_slice(),
        };
        fields.iter().find(|declaration| declaration.id == field)
    }
}

pub fn observed_field_declaration<'a>(
    unit: &'a PsiOptimizationUnit,
    evidence: &FieldEvidence<'_>,
    path: &[CanonicalStructuralPathSegment],
    field: StructuralFieldId,
) -> Option<&'a StructuralFieldDeclaration> {
    let mut position = Position::Type(evidence.root_type?);
    for segment in path {
        position = position.descend(unit, segment)?;
    }
    position.field_declaration(unit, field)
}

pub type Establishment = RootProducer;

pub(crate) fn sort_and_dedup_strict<T: Ord>(values: &mut Vec<T>) {
    if values.len() <= 1 {
        return;
    }
    let mut has_duplicate = false;
    let mut unsorted = false;
    for pair in values.windows(2) {
        match pair[0].cmp(&pair[1]) {
            std::cmp::Ordering::Less => {}
            std::cmp::Ordering::Equal => has_duplicate = true,
            std::cmp::Ordering::Greater => {
                unsorted = true;
                break;
            }
        }
    }
    if unsorted {
        values.sort_unstable();
        values.dedup();
    } else if has_duplicate {
        values.dedup();
    }
}

pub fn dominators(
    entry: BlockId,
    block_ids: impl Iterator<Item = BlockId>,
    predecessors: impl Fn(BlockId) -> Option<Vec<BlockId>>,
) -> super::DominatorSets {
    let mut blocks: Vec<_> = block_ids.collect();
    sort_and_dedup_strict(&mut blocks);
    let find_block_position = |block: BlockId| -> Option<usize> {
        if let Some(position) = (block.get() as usize).checked_sub(1)
            && blocks.get(position).copied() == Some(block)
        {
            return Some(position);
        }
        blocks.binary_search(&block).ok()
    };
    let entry_position = find_block_position(entry);
    // The entry's incoming row and extra map rows were never consulted. Missing
    // nonentry rows or foreign predecessors retain the original invariant errors.
    let mut inc_offsets: Vec<u32> = Vec::with_capacity(blocks.len() + 1);
    let mut inc_sources: Vec<u32> = Vec::with_capacity(blocks.len());
    inc_offsets.push(0);
    for &block in &blocks {
        if block != entry {
            for predecessor in predecessors(block).expect("all blocks indexed") {
                let pred_pos =
                    find_block_position(predecessor).expect("predecessor block is declared");
                inc_sources.push(u32::try_from(pred_pos).expect("block count fits u32"));
            }
        }
        inc_offsets.push(u32::try_from(inc_sources.len()).expect("edge count fits u32"));
    }
    super::dominance::solve(blocks, entry_position, &inc_offsets, &inc_sources)
}

pub(crate) fn roster_cases(
    unit: &PsiOptimizationUnit,
    type_id: StructuralTypeId,
) -> Option<&[StructuralCaseDeclaration]> {
    shape(unit, type_id)?.sum_cases()
}
