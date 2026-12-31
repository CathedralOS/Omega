// Validates storage-view and byte-window reference formations across all
// retained target realizations, including total bit-pattern validity and
// reborrow backing chains.

use crate::descriptor_results::{FlatIdMap, FlatIdSet};
use crate::descriptors::descriptor_lifetimes::StructuralTypeIndex;
use crate::references::layout_properties::StructuralLayoutProperties;
use crate::slot_worklist::SlotWorklist;
use crate::{RecordStorageResolver, ReferenceStorageGeometry, StorageGeometryError};
use semantic_vocabulary::{PlaceId, ScalarType, StructuralTypeId, ValueId};
use terminal_psi::{
    LayoutApplicationId, ReferenceStorageView, StructuralArgument, StructuralPathSegment,
    StructuralRecordStorage, StructuralTypeShape, TargetLayoutApplication, TargetLayoutInput,
    TargetLayoutRealization, TerminalModule,
};

/// A borrowed scalar can carry a narrower codec than its displayed type.
/// Require its declared ingress to promise a fixed footprint before exporting
/// that storage as a whole byte region. Owned homes retain their own geometry.
pub fn validate_reference_view_source(
    module: &TerminalModule,
    machine: &terminal_psi::TerminalMachine,
    source: semantic_vocabulary::PlaceId,
) -> Result<(), &'static str> {
    if let Some(parameter) = crate::arrival_parameter(machine, source) {
        let declared = module
            .structural_type(parameter.structural_type)
            .ok_or("reference view source lost its declared ingress type")?;
        if parameter.access != terminal_psi::StructuralAccess::Owned
            && let StructuralTypeShape::PrimitiveScalar(logical) = &declared.shape
        {
            let width = crate::reference_storage_export_byte_width(*logical, parameter.access)
                .ok_or("reference view source has no fixed incoming storage width")?;
            if Some(width) != crate::reference_storage_byte_width(*logical) {
                return Err("reference view source changes its incoming storage width");
            }
        }
        return Ok(());
    }
    let declaration = machine
        .structural_place(source)
        .ok_or("reference view source has no declared storage root")?;
    match declaration.kind {
        semantic_vocabulary::StructuralPlaceKind::OperationResult { .. }
        | semantic_vocabulary::StructuralPlaceKind::ByteSequenceLiteral { .. }
        | semantic_vocabulary::StructuralPlaceKind::TrivialAffineLocal { .. } => Ok(()),
        _ => Err("reference view source has no established owned or incoming storage"),
    }
}

/// Whole-region views retain the captured region's first byte. Another
/// offset needs its own bounds/alignment evidence, which this operation lacks.
pub fn reference_view_offset_is_zero(
    operation: &terminal_psi::Operation,
    value: semantic_vocabulary::ValueId,
) -> bool {
    let Some(result) = operation.result.as_scalar() else {
        return false;
    };
    result.id == value
        && matches!(result.scalar_type, ScalarType::Integer(integer)
            if !integer.is_address() && integer.bits() == Some(64)
                && integer.sign() == semantic_vocabulary::IntegerSign::Unsigned)
        && matches!(
            operation.kind,
            terminal_psi::OperationKind::IntegerConstant {
                value: semantic_vocabulary::IntegerValue::Unsigned(0)
            }
        )
}

/// A shared or mutable scalar view of an 8-bit integer as `bool` is
/// representation-compatible when the checker proves the stored byte holds `0`
/// or `1` at the view's formation (`wiki/spec/layouts/recasts.md#shared-and-mutable-views`).
pub fn is_proof_gated_boolean_view(
    module: &TerminalModule,
    reference: StructuralTypeId,
    stored: Option<ScalarType>,
) -> Option<ScalarType> {
    let types = StructuralTypeIndex::new(&module.types.structural_types);
    is_proof_gated_boolean_view_indexed(
        &types,
        &module.types.scalar_qualifications,
        reference,
        stored,
    )
}

fn is_proof_gated_boolean_view_indexed(
    types: &StructuralTypeIndex<'_>,
    qualifications: &terminal_psi::ScalarQualificationCatalog,
    reference: StructuralTypeId,
    stored: Option<ScalarType>,
) -> Option<ScalarType> {
    let Some(StructuralTypeShape::Reference {
        referent,
        access:
            terminal_psi::StructuralAccess::SharedBorrow | terminal_psi::StructuralAccess::MutableBorrow,
    }) = types.find(reference).map(|row| &row.shape)
    else {
        return None;
    };
    let stored = stored?;
    let referent = types.find(*referent)?;
    if referent.owns_linear_claim
        || referent.scalar_restriction.is_some()
        || !referent.requires.is_empty()
        || primitive_has_scalar_qualification(qualifications, referent.id)
    {
        return None;
    }
    let StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
        semantic_vocabulary::BooleanWidth::BYTE,
    )) = referent.shape
    else {
        return None;
    };
    matches!(
        crate::ScalarRepresentationViewPair::classify(
            stored,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE)
        ),
        Some(crate::ScalarRepresentationViewPair::ByteBoolean { .. })
    )
    .then_some(stored)
}

pub fn reference_view_compatible(
    module: &TerminalModule,
    source: StructuralTypeId,
    path: &[StructuralPathSegment],
    reference: StructuralTypeId,
    stored: Option<ScalarType>,
) -> Result<bool, &'static str> {
    let types = StructuralTypeIndex::new(&module.types.structural_types);
    check_view_layouts(module, &types, None, source, path, reference, stored, None)
}

const UNKNOWN_BACKING: &str =
    "reference view crossing requires its captured physical storage correspondence";

/// A reborrow keeps the descriptor as its immediate lender. Only the layout
/// check follows the parent to the storage it captured. Neither a parameter
/// nor an earlier view's presentation proves the physical scalar footprint.
pub fn reference_formation_view_compatible(
    module: &TerminalModule,
    machine: &terminal_psi::TerminalMachine,
    operation: &terminal_psi::Operation,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Result<bool, &'static str> {
    let types = StructuralTypeIndex::new(&module.types.structural_types);
    reference_formation_view_compatible_indexed(
        module, &types, None, machine, operation, root, path,
    )
}

/// Same as [`reference_formation_view_compatible`], reusing the module's
/// prepared [`StructuralTypeIndex`] and Pass-1 [`StructuralLayoutProperties`]
/// so `all_bits_valid` checks execute in O(1) without re-walking type graphs.
pub fn reference_formation_view_compatible_with_properties(
    module: &TerminalModule,
    types: &StructuralTypeIndex<'_>,
    properties: &StructuralLayoutProperties,
    machine: &terminal_psi::TerminalMachine,
    operation: &terminal_psi::Operation,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Result<bool, &'static str> {
    reference_formation_view_compatible_indexed(
        module,
        types,
        Some(properties),
        machine,
        operation,
        root,
        path,
    )
}

fn reference_formation_view_compatible_indexed(
    module: &TerminalModule,
    types: &StructuralTypeIndex<'_>,
    properties: Option<&StructuralLayoutProperties>,
    machine: &terminal_psi::TerminalMachine,
    operation: &terminal_psi::Operation,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Result<bool, &'static str> {
    use terminal_psi::OperationKind::EstablishReference;

    let EstablishReference {
        source,
        storage: Some(storage),
    } = &operation.kind
    else {
        return Err("missing reference view formation");
    };
    let reference = operation
        .result
        .structural()
        .ok_or("missing reference result")?
        .structural_type;
    let stored = storage.stored_scalar;
    if path != [StructuralPathSegment::Referent] {
        return check_view_layouts(
            module, types, properties, root, path, reference, stored, None,
        );
    }
    let mut captures = reference_captures(machine, types);
    let mut lender = root;
    let mut child = reference;
    let mut codec = stored;
    let mut operand = source;
    loop {
        let StructuralTypeShape::Reference { referent, access } =
            types.find(lender).ok_or(UNKNOWN_BACKING)?.shape
        else {
            return Err(UNKNOWN_BACKING);
        };
        let StructuralTypeShape::PrimitiveScalar(logical) =
            types.find(referent).ok_or(UNKNOWN_BACKING)?.shape
        else {
            return Err(UNKNOWN_BACKING);
        };
        let (backing, prior) = captures
            .source(machine, operand.place, lender)
            .ok_or(UNKNOWN_BACKING)?;
        if backing.access != access || !operand.access.admits_referent(access) {
            return Err(UNKNOWN_BACKING);
        }
        // Each hop must fit its immediate lender. A signed view, for
        // example, has a different source codec from the unsigned original.
        if !check_view_layouts(module, types, properties, referent, &[], child, codec, None)? {
            return Ok(false);
        }
        let original = machine
            .structural_place_type(backing.place)
            .ok_or(UNKNOWN_BACKING)?;
        if let Some(view) = prior {
            // Only whole, equal-width scalar views preserve the exact extent.
            // A narrow field presented as a wider integer cannot lend those
            // extra bytes, even if the next cast fits the displayed integer.
            let Some(width) = view
                .stored_scalar
                .and_then(crate::reference_storage_byte_width)
            else {
                return Err(UNKNOWN_BACKING);
            };
            if view.window_end.is_some()
                || !captures.zero_offsets.contains(&view.byte_offset)
                || crate::reference_storage_byte_width(logical) != Some(width)
            {
                return Ok(false);
            }
            child = lender;
            codec = view.stored_scalar;
        }
        if backing.path != [StructuralPathSegment::Referent] {
            validate_reference_view_source(module, machine, backing.place)?;
            return check_view_layouts(
                module,
                types,
                properties,
                original,
                &backing.path,
                child,
                codec,
                None,
            );
        }
        if prior.is_none()
            && !matches!(types.find(original).map(|ty| &ty.shape),
            Some(StructuralTypeShape::Reference { referent: parent, .. }) if *parent == referent)
        {
            return Err(UNKNOWN_BACKING);
        }
        operand = backing;
        lender = original;
    }
}

enum Definition {
    Fresh,
    Moved(PlaceId),
    Unknown,
}

struct ReferenceCaptures {
    homes: FlatIdMap<PlaceId, Definition>, // Tracks single-assignment move chains for reference-typed places in one machine.
    zero_offsets: FlatIdSet<ValueId>, // Scalar `u64` zero constants verified by `reference_view_offset_is_zero`.
}

fn whole_move(source: &StructuralArgument) -> bool {
    source.path.is_empty() && source.access == terminal_psi::StructuralAccess::Owned
}

/// Index all reference types once. A cast can change the type at every
/// step, while whole moves must keep the descriptor's precise type.
fn reference_captures(
    machine: &terminal_psi::TerminalMachine,
    types: &StructuralTypeIndex<'_>,
) -> ReferenceCaptures {
    use terminal_psi::{OperationKind as Op, StructuralStorageUse};

    let mut zero_offsets = FlatIdSet::new();
    let mut homes: FlatIdMap<_, _> = machine
        .structural_places
        .iter()
        .filter(|row| {
            matches!(
                row.kind
                    .produced_structural_type()
                    .and_then(|ty| types.find(ty))
                    .map(|ty| &ty.shape),
                Some(StructuralTypeShape::Reference { .. })
            )
        })
        .map(|row| (row.id, Definition::Fresh))
        .collect();
    for block in &machine.blocks {
        for operation in &block.operations {
            if let Some(result) = operation.result.as_scalar()
                && reference_view_offset_is_zero(operation, result.id)
            {
                zero_offsets.insert(result.id);
            }
            match &operation.kind {
                Op::ReleaseReference { .. } => continue,
                // An explicit move can introduce a temporary before the
                // vacant store. It transfers the descriptor unchanged.
                Op::MoveStructuralValue { source }
                    if whole_move(source)
                        && operation.result.structural().is_some_and(|result| {
                            machine.structural_place_type(source.place)
                                == Some(result.structural_type)
                        }) =>
                {
                    continue;
                }
                Op::StoreStructuralField {
                    destination,
                    path,
                    field: None,
                    value,
                    disposition: terminal_psi::StructuralStoreDisposition::Vacant,
                    ..
                } if path.is_empty() && whole_move(value) => {
                    if let Some(home) = homes.get_mut(destination) {
                        *home = match home {
                            Definition::Fresh => Definition::Moved(value.place),
                            _ => Definition::Unknown,
                        };
                    }
                    continue;
                }
                Op::CpuSupports { .. }
                | Op::ActivateTaskRegister { .. }
                | Op::PackedIntegerUnary { .. }
                | Op::PackedIntegerBinary { .. }
                | Op::PackedIntegerTernary { .. }
                | Op::PackedFloatUnary { .. }
                | Op::PackedFloatBinary { .. }
                | Op::PackedFloatTernary { .. }
                | Op::ReadTaskRegister { .. }
                | Op::ReloadSegmentDescriptors { .. }
                | Op::ReadSegmentSelector { .. }
                | Op::ReadScalarApplication { .. }
                | Op::EstablishNativeCodeLayout { .. }
                | Op::MachineAddress { .. }
                | Op::BorrowAt { .. }
                | Op::UpgradeMutability { .. }
                | Op::StorageAddress { .. }
                | Op::StorageAlignment { .. }
                | Op::FixedArrayLength { .. }
                | Op::GlobalDescriptorTable { .. }
                | Op::FxState { .. }
                | Op::EstablishAccessReference { .. }
                | Op::EstablishReference { .. }
                | Op::EstablishScalarArray { .. }
                | Op::EstablishActivationClaim { .. }
                | Op::ReleaseActivationClaim { .. }
                | Op::SplitActivationClaim { .. }
                | Op::MergeActivationClaim { .. }
                | Op::EstablishStructuralArray { .. }
                | Op::EstablishZeroedStructural { .. }
                | Op::EstablishStructuralLocal { .. }
                | Op::EstablishPrimitiveLocal { .. }
                | Op::PrimitiveScalarRead { .. }
                | Op::StructuralByteSequenceFieldLength { .. }
                | Op::StructuralByteSequenceFieldByteStore { .. }
                | Op::WriteOnlyPrimitiveStore { .. }
                | Op::ByteSequenceStore { .. }
                | Op::StructuralByteSequenceFieldStore { .. }
                | Op::StructuralByteViewFieldStore { .. }
                | Op::StructuralByteSequenceFieldRead { .. }
                | Op::StructuralScalarFieldStore { .. }
                | Op::MoveStructuralField { .. }
                | Op::StoreStructuralField { .. }
                | Op::EstablishScalarCase { .. }
                | Op::EstablishStructuralCase { .. }
                | Op::StructuralCaseMembership { .. }
                | Op::MoveStructuralValue { .. }
                | Op::DecomposeStructuralValue { .. }
                | Op::TransformContent { .. }
                | Op::StructuralLeafCopy { .. }
                | Op::StructuralCaseLeafCopy { .. }
                | Op::EstablishByteSequenceConcatenation { .. }
                | Op::EstablishByteSequenceLiteral { .. }
                | Op::ByteSequenceLength { .. }
                | Op::ByteSequenceRead { .. }
                | Op::ByteSequenceWrite { .. }
                | Op::ByteSequenceSubslice { .. }
                | Op::ByteSequencePredicate { .. }
                | Op::ByteSequenceEqual { .. }
                | Op::EstablishElementView { .. }
                | Op::EstablishMutableElementView { .. }
                | Op::ElementViewLength { .. }
                | Op::ElementViewRead { .. }
                | Op::ElementViewSubslice { .. }
                | Op::ElementViewFixedArray { .. }
                | Op::ElementViewWrite { .. }
                | Op::EstablishTrivialAffineLocal { .. }
                | Op::EstablishRecord { .. }
                | Op::SelectMachine { .. }
                | Op::CallMachine { .. }
                | Op::Call { .. }
                | Op::CallUnit { .. }
                | Op::CallStructuralScalar { .. }
                | Op::CallStructural { .. }
                | Op::CallStructuralWithScalarArguments { .. }
                | Op::BoundaryCall { .. }
                | Op::PortWrite { .. }
                | Op::RegisterAccess { .. }
                | Op::IntegerConstant { .. }
                | Op::BooleanConstant { .. }
                | Op::IeeeFloatConstant { .. }
                | Op::FloatResultPolicy { .. }
                | Op::IeeeFloatCompare { .. }
                | Op::ScalarRepresentationView { .. }
                | Op::NearestIeeeFloatFusedMultiplyAdd { .. }
                | Op::ScalarStructuralField { .. }
                | Op::BooleanNot { .. }
                | Op::BooleanEqual { .. }
                | Op::IntegerEqual { .. }
                | Op::IntegerLessThan { .. }
                | Op::IntegerLessOrEqual { .. }
                | Op::IntegerBitwiseNot { .. }
                | Op::IntegerBitOp { .. }
                | Op::IntegerWiden { .. }
                | Op::IntegerExactCast { .. }
                | Op::IntegerBitwiseAnd { .. }
                | Op::IntegerBitwiseOr { .. }
                | Op::IntegerBitwiseXor { .. }
                | Op::WrappingIntegerShiftLeft { .. }
                | Op::WrappingIntegerShiftRight { .. }
                | Op::ExactIntegerShiftLeft { .. }
                | Op::ExactIntegerShiftRight { .. }
                | Op::ExactIntegerAdd { .. }
                | Op::ExactIntegerSubtract { .. }
                | Op::ExactIntegerMultiply { .. }
                | Op::ExactIntegerDivide { .. }
                | Op::ExactIntegerRemainder { .. }
                | Op::WrappingIntegerDivide { .. }
                | Op::WrappingIntegerRemainder { .. }
                | Op::SaturatingIntegerDivide { .. }
                | Op::SaturatingIntegerRemainder { .. }
                | Op::WrappingIntegerAdd { .. }
                | Op::SaturatingIntegerAdd { .. }
                | Op::WrappingIntegerSubtract { .. }
                | Op::SaturatingIntegerSubtract { .. }
                | Op::WrappingIntegerMultiply { .. }
                | Op::SaturatingIntegerMultiply { .. }
                | Op::TrappingInteger { .. }
                | Op::AtomicAccess { .. }
                | Op::AtomicFence { .. }
                | Op::ScalarSelect { .. }
                | Op::ScalarClassify { .. }
                | Op::ScalarDeclassify { .. }
                | Op::ReclassifyStorage { .. } => {}
            }
            operation.kind.visit_storage_uses_with_arguments(
                |_| true,
                |storage, _| {
                    if !matches!(storage, StructuralStorageUse::Projection(projection)
                        if projection.path.first() == Some(&StructuralPathSegment::Referent))
                        && let Some(root) = crate::storage::storage_use_root(storage)
                        && let Some(home) = homes.get_mut(&root)
                    {
                        *home = Definition::Unknown;
                    }
                },
            );
        }
        block
            .terminator
            .visit_execution_storage_uses_with_arguments(
                |_| true,
                |projection| {
                    if projection.path.first() != Some(&StructuralPathSegment::Referent)
                        && let Some(home) = homes.get_mut(&projection.root)
                    {
                        *home = Definition::Unknown;
                    }
                },
            );
    }
    ReferenceCaptures {
        homes,
        zero_offsets,
    }
}

impl ReferenceCaptures {
    fn source<'a>(
        &mut self,
        machine: &'a terminal_psi::TerminalMachine,
        mut place: PlaceId,
        reference: StructuralTypeId,
    ) -> Option<(&'a StructuralArgument, Option<ReferenceStorageView>)> {
        use terminal_psi::OperationKind as Op;
        loop {
            let (producer, declared) = machine.producing_operation(place)?;
            let result = producer.result.structural()?;
            if result.place != place || declared != reference || result.structural_type != reference
            {
                return None;
            }
            // Consume each definition once, including across casts, to reject cycles.
            let definition = std::mem::replace(self.homes.get_mut(&place)?, Definition::Unknown);
            match (&producer.kind, definition) {
                (Op::EstablishReference { source, storage }, Definition::Fresh) => {
                    return Some((source, *storage));
                }
                (Op::MoveStructuralValue { source }, Definition::Fresh) if whole_move(source) => {
                    place = source.place;
                }
                (Op::EstablishStructuralLocal {}, Definition::Moved(original)) => place = original,
                _ => return None,
            }
        }
    }
}

/// Return each distinct layout condition the same pair of byte endpoints must
/// meet. The caller must prove them all at reference formation.
pub fn reference_byte_window_layouts(
    module: &TerminalModule,
    source: StructuralTypeId,
    path: &[StructuralPathSegment],
    reference: StructuralTypeId,
) -> Result<Vec<crate::ReferenceByteWindow>, &'static str> {
    let mut layouts = Vec::new();
    let types = StructuralTypeIndex::new(&module.types.structural_types);
    if !check_view_layouts(
        module,
        &types,
        None,
        source,
        path,
        reference,
        None,
        Some(&mut layouts),
    )? || layouts.is_empty()
    {
        return Err("byte window cannot establish the requested size and alignment");
    }
    Ok(layouts)
}

/// Reconstruct the exact proof attached to a runtime byte-range borrow.
pub fn reference_byte_window_goal(
    module: &TerminalModule,
    root: StructuralTypeId,
    operation: &terminal_psi::Operation,
    value_type: impl Fn(semantic_vocabulary::ValueId) -> Option<ScalarType>,
) -> Result<
    (
        semantic_vocabulary::ObligationId,
        semantic_vocabulary::Proposition,
    ),
    &'static str,
> {
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, Proposition, ScalarTerm};
    let terminal_psi::OperationKind::EstablishReference {
        source,
        storage:
            Some(terminal_psi::ReferenceStorageView {
                byte_offset: start,
                window_end: Some((end, obligation)),
                stored_scalar: None,
            }),
    } = &operation.kind
    else {
        return Err("reference formation has no byte window");
    };
    let count = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64");
    if [*start, *end]
        .into_iter()
        .any(|id| value_type(id) != Some(ScalarType::Integer(count)))
    {
        return Err("reference byte window endpoints must both be u64");
    }
    let reference = operation
        .result
        .as_structural()
        .ok_or("byte window must produce a reference")?
        .structural_type;
    let layouts = reference_byte_window_layouts(module, root, &source.path, reference)?;
    let start = ScalarTerm::value(*start, ScalarType::Integer(count));
    let end = ScalarTerm::value(*end, ScalarType::Integer(count));
    let literal = |value: u64| {
        ScalarTerm::integer(count, IntegerValue::Unsigned(u128::from(value))).expect("u64")
    };
    let size = ScalarTerm::exact_integer_subtract(count, end.clone(), start.clone())
        .map_err(|_| "invalid byte window extent")?;
    let mut clauses = vec![Proposition::LessOrEqual(start.clone(), end.clone())];
    for layout in layouts {
        let bounds = Proposition::LessOrEqual(end.clone(), literal(layout.extent));
        let extent = Proposition::Equal(size.clone(), literal(layout.target_size));
        for condition in [bounds, extent] {
            if !clauses.contains(&condition) {
                clauses.push(condition);
            }
        }
        if layout.target_alignment > 1 {
            let remainder = ScalarTerm::exact_integer_remainder(
                count,
                start.clone(),
                literal(layout.target_alignment),
            )
            .map_err(|_| "invalid byte window alignment")?;
            let alignment = Proposition::Equal(remainder, literal(layout.start_residue));
            if !clauses.contains(&alignment) {
                clauses.push(alignment);
            }
        }
    }
    Ok((*obligation, Proposition::Conjunction(clauses)))
}

fn check_view_layouts(
    module: &TerminalModule,
    types: &StructuralTypeIndex<'_>,
    properties: Option<&StructuralLayoutProperties>,
    source: StructuralTypeId,
    path: &[StructuralPathSegment],
    reference: StructuralTypeId,
    stored: Option<ScalarType>,
    mut windows: Option<&mut Vec<crate::ReferenceByteWindow>>,
) -> Result<bool, &'static str> {
    // A descriptor may present a wider scalar than its physical codec. Its
    // nominal referent cannot supply the backing extent for another view.
    if path.contains(&StructuralPathSegment::Referent) {
        return Err(UNKNOWN_BACKING);
    }
    let Some(StructuralTypeShape::Reference { referent, access }) =
        types.find(reference).map(|row| &row.shape)
    else {
        return Ok(false);
    };
    if *access == terminal_psi::StructuralAccess::Owned {
        return Err("a reference view cannot own its backing");
    }
    validate_reference_view_target_indexed(module, types, properties, reference, stored)
        .map_err(ReferenceViewTargetError::detail)?;
    if *access != terminal_psi::StructuralAccess::SharedBorrow
        && !viewed_source_is_total(module, types, properties, source, path)?
    {
        return Err("writable reference view cannot preserve the source's validity");
    }
    let ViewLayouts {
        inputs,
        applications,
    } = view_layouts(module, types, source, *referent)?;
    let Some(inputs) = inputs else {
        let mut geometry = ReferenceStorageGeometry::new(types, |application| {
            Err(StorageGeometryError::UnresolvedExtent(application))
        });
        if let Some(windows) = windows {
            let Some(window) = geometry.byte_window_recast(source, path, reference) else {
                return Ok(false);
            };
            windows.push(window);
            return Ok(true);
        }
        return Ok(geometry.view_source_compatible(source, path, reference, stored));
    };
    for input in inputs {
        let records = RetainedLayout { module, input };
        for application in &applications {
            if !application.target_inputs.contains(input)
                || records
                    .realization(application.record, application.id)
                    .is_err()
            {
                return Err(
                    "reference view lacks a matching target realization for a required record layout",
                );
            }
        }
        // The source's enclosing record can contain sums or descriptors beside
        // the projected field. Their geometry belongs to this same retained
        // target, even when only the viewed record has a selected layout.
        let carriers =
            target_carriers(input).ok_or("reference geometry descriptor footprint overflows")?;
        let mut geometry = ReferenceStorageGeometry::new(types, |application| {
            Err(StorageGeometryError::UnresolvedExtent(application))
        })
        .with_target_carriers(Some(carriers))
        .with_record_storage(records);
        if let Some(windows) = &mut windows {
            let Some(window) = geometry.byte_window_recast(source, path, reference) else {
                return Ok(false);
            };
            if !windows.contains(&window) {
                windows.push(window);
            }
            continue;
        }
        if !geometry.view_source_compatible(source, path, reference, stored) {
            if let Some(tip) = crate::runtime_structural_path_tip(types, source, path) {
                if *access == terminal_psi::StructuralAccess::SharedBorrow
                    && geometry.sum_bytes_are_initialized(tip.id) == Some(false)
                {
                    return Err("shared storage view contains bytes not initialized in every case");
                }
                if matches!(access, terminal_psi::reading_borrow_pair_pattern!())
                    && geometry.fragmented_record_bytes_are_initialized(tip.id) == Some(false)
                {
                    return Err(
                        if *access == terminal_psi::StructuralAccess::MutableBorrow {
                            "exclusive storage view without establishment and handback evidence"
                        } else {
                            "byte view lacks complete readable bit coverage in the fragmented record"
                        },
                    );
                }
            }
            return Ok(false);
        }
    }
    Ok(true)
}

/// Checks whether a storage recast can establish its destination's validity.
pub fn validate_reference_view_target(
    module: &TerminalModule,
    reference: StructuralTypeId,
    stored: Option<ScalarType>,
) -> Result<(), &'static str> {
    let types = StructuralTypeIndex::new(&module.types.structural_types);
    validate_reference_view_target_indexed(module, &types, None, reference, stored)
        .map_err(ReferenceViewTargetError::detail)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ReferenceViewTargetError {
    MissingDeclaration,
    UnestablishedValidity,
}

impl ReferenceViewTargetError {
    pub const fn detail(self) -> &'static str {
        match self {
            Self::MissingDeclaration => "representation validity lost its declaration",
            Self::UnestablishedValidity => {
                "reference view requires target validity not established by its source bits"
            }
        }
    }
}

/// Same as [`validate_reference_view_target`], reusing the module's prepared
/// [`StructuralTypeIndex`] and Pass-1 [`StructuralLayoutProperties`] for O(1)
/// bit-validity admission checks.
pub fn validate_reference_view_target_with_properties(
    module: &TerminalModule,
    types: &StructuralTypeIndex<'_>,
    properties: &StructuralLayoutProperties,
    reference: StructuralTypeId,
    stored: Option<ScalarType>,
) -> Result<(), ReferenceViewTargetError> {
    validate_reference_view_target_indexed(module, types, Some(properties), reference, stored)
}

fn validate_reference_view_target_indexed(
    module: &TerminalModule,
    types: &StructuralTypeIndex<'_>,
    properties: Option<&StructuralLayoutProperties>,
    reference: StructuralTypeId,
    stored: Option<ScalarType>,
) -> Result<(), ReferenceViewTargetError> {
    let Some(StructuralTypeShape::Reference { referent, access }) =
        types.find(reference).map(|row| &row.shape)
    else {
        return Ok(());
    };
    let proof_gated_boolean = is_proof_gated_boolean_view_indexed(
        types,
        &module.types.scalar_qualifications,
        reference,
        stored,
    )
    .is_some();
    let deferred_target = *access != terminal_psi::StructuralAccess::SharedBorrow
        && all_field_bit_patterns_are_valid_indexed(
            types,
            &module.types.scalar_qualifications,
            *referent,
        )
        .map_err(|_| ReferenceViewTargetError::MissingDeclaration)?;
    let target_all_bits_valid = if let Some(properties) = properties {
        properties.all_bits_valid(types, *referent)
    } else {
        all_bit_patterns_are_valid_indexed(types, &module.types.scalar_qualifications, *referent)
    }
    .map_err(|_| ReferenceViewTargetError::MissingDeclaration)?;
    if !proof_gated_boolean && !deferred_target && !target_all_bits_valid {
        return Err(ReferenceViewTargetError::UnestablishedValidity);
    }
    Ok(())
}

/// Minimum guaranteed alignment of `(source, path)` implied by its enclosing
/// storage layout across every admitted target realization in `module`, without
/// clamping to a smaller leaf type alignment (such as `[u8; 512]` inside a
/// 16-byte-aligned `LayoutStorage`).
pub fn guaranteed_module_storage_alignment(
    module: &TerminalModule,
    source: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Option<u64> {
    let types = StructuralTypeIndex::new(&module.types.structural_types);
    let ViewLayouts {
        inputs,
        applications,
    } = view_layouts(module, &types, source, source).ok()?;
    let Some(inputs) = inputs else {
        let mut geometry = ReferenceStorageGeometry::new(&types, |application| {
            Err(StorageGeometryError::UnresolvedExtent(application))
        });
        return geometry.guaranteed_storage_alignment(source, path);
    };
    if inputs.is_empty() {
        return None;
    }
    let mut minimum: Option<u64> = None;
    for input in inputs {
        let records = RetainedLayout { module, input };
        for application in &applications {
            if !application.target_inputs.contains(input)
                || records
                    .realization(application.record, application.id)
                    .is_err()
            {
                return None;
            }
        }
        let carriers = target_carriers(input)?;
        let mut geometry = ReferenceStorageGeometry::new(&types, |application| {
            Err(StorageGeometryError::UnresolvedExtent(application))
        })
        .with_target_carriers(Some(carriers))
        .with_record_storage(records);
        let aligned = geometry.guaranteed_storage_alignment(source, path)?;
        minimum = Some(minimum.map_or(aligned, |prev| prev.min(aligned)));
    }
    minimum
}

struct ViewLayouts<'a> {
    inputs: Option<&'a [TargetLayoutInput]>, // Shared target-input roster established by the outermost target-layout policies, or `None` when layout is target-independent.
    applications: Vec<&'a TargetLayoutApplication>, // All target-layout applications reachable from `source` and `referent`.
}

/// The outermost policies on either side establish the targets for this view.
/// A nested record can also appear independently on another target; every
/// nested policy must cover the outer targets in full.
fn view_layouts<'module>(
    module: &'module TerminalModule,
    types: &StructuralTypeIndex<'module>,
    source: StructuralTypeId,
    referent: StructuralTypeId,
) -> Result<ViewLayouts<'module>, &'static str> {
    // A type reached under a target policy can still establish targets on
    // another path. Schedule each catalog slot once in each role.
    let mut outer = SlotWorklist::default();
    let mut nested = SlotWorklist::default();
    let enqueue = |work: &mut SlotWorklist, identity| -> Result<(), &'static str> {
        let slot = types
            .position(identity)
            .ok_or("reference geometry lost its declaration")?;
        work.enqueue_slot(slot);
        Ok(())
    };
    enqueue(&mut outer, source)?;
    enqueue(&mut outer, referent)?;
    let mut inputs: Option<&[TargetLayoutInput]> = None;
    let mut applications = Vec::new();
    while let Some((slot, is_outer)) = outer
        .pop()
        .map(|slot| (slot, true))
        .or_else(|| nested.pop().map(|slot| (slot, false)))
    {
        let declaration = types.get(slot);
        let application_id = match &declaration.shape {
            StructuralTypeShape::Record {
                storage: StructuralRecordStorage::TargetLayout(id),
                ..
            }
            | StructuralTypeShape::TargetSum {
                storage: terminal_psi::StructuralSumStorage::Target(id),
                ..
            } => Some(*id),
            _ => None,
        };
        if let Some(id) = application_id {
            let application = module
                .layouts
                .target_layout_applications
                .iter()
                .find(|row| row.id == id && row.record == declaration.id)
                .ok_or("reference geometry lost its exact layout application")?;
            if application.target_inputs.is_empty() {
                return Err("reference view requires target facts for a deferred record layout");
            }
            if is_outer {
                let targets = application.target_inputs.as_slice();
                if inputs.is_some_and(|expected| expected != targets) {
                    return Err("reference view layouts were prepared for different target inputs");
                }
                inputs = Some(targets);
            }
            applications.push(application);
        }
        let children = if is_outer && application_id.is_none() {
            &mut outer
        } else {
            &mut nested
        };
        match &declaration.shape {
            StructuralTypeShape::FixedArray { element, .. } => enqueue(children, *element)?,
            StructuralTypeShape::Reference { referent, .. } => enqueue(children, *referent)?,
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::ElementView { .. }
            | StructuralTypeShape::Record { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. }
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => {}
        }
        for child in declaration
            .shape
            .fields()
            .filter(|field| !field.relevance.is_erased())
            .filter_map(|field| field.field_type.as_structural())
        {
            enqueue(children, child)?;
        }
    }
    Ok(ViewLayouts {
        inputs,
        applications,
    })
}

struct RetainedLayout<'module> {
    module: &'module TerminalModule,
    input: &'module TargetLayoutInput,
}

impl RecordStorageResolver for RetainedLayout<'_> {
    fn realization(
        &self,
        record: StructuralTypeId,
        application: LayoutApplicationId,
    ) -> Result<&TargetLayoutRealization, StorageGeometryError> {
        self.module
            .layouts
            .target_layout_applications
            .iter()
            .find(|row| row.id == application && row.record == record)
            .and_then(|application| {
                application.realizations.iter().find(|row| {
                    row.target == self.input.target
                        && row.pointer_size == self.input.pointer_size
                        && row.pointer_alignment == self.input.pointer_alignment
                        && row.case_tag_size == self.input.case_tag_size
                        && row.case_tag_alignment == self.input.case_tag_alignment
                        && row.little_endian == self.input.little_endian
                })
            })
            .ok_or(StorageGeometryError::UnresolvedLayout(record))
    }
}
/// Whether arbitrary storage bits establish the exact sub-place viewed by
/// `(source, path)`. Enclosing parents' `requires` clauses are checked
/// separately as parent restoration obligations on writes through the view.
fn viewed_source_is_total(
    module: &TerminalModule,
    types: &StructuralTypeIndex<'_>,
    properties: Option<&StructuralLayoutProperties>,
    source: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Result<bool, &'static str> {
    // A fixed range borrows elements of its backing array. Its bounds and
    // byte extent are checked by region_source_compatible; arbitrary writes
    // must still be valid for the original array's element type.
    let path = match path.split_last() {
        Some((StructuralPathSegment::FixedRange { .. }, backing)) => backing,
        _ => path,
    };
    if path.is_empty() {
        return if let Some(properties) = properties {
            properties.all_bits_valid(types, source)
        } else {
            all_bit_patterns_are_valid_indexed(types, &module.types.scalar_qualifications, source)
        };
    }
    let Some(tip) = crate::runtime_read_projection_tip(types, source, path) else {
        return Ok(false);
    };
    match tip {
        crate::Position::Declared(ty) => {
            if let Some(properties) = properties {
                properties.all_bits_valid(types, ty)
            } else {
                all_bit_patterns_are_valid_indexed(types, &module.types.scalar_qualifications, ty)
            }
        }
        crate::Position::ScalarField(scalar) => {
            if !total_scalar(scalar) {
                return Ok(false);
            }
            let Some((_, parent)) = path.split_last() else {
                return Ok(false);
            };
            if let Some(owner) = crate::runtime_structural_path_tip(types, source, parent)
                && matches!(
                    owner.shape,
                    StructuralTypeShape::Record {
                        storage: StructuralRecordStorage::AccessView(_)
                            | StructuralRecordStorage::Accessor(_),
                        ..
                    }
                )
            {
                return Ok(false);
            }
            let Some(field) = crate::runtime_structural_field(types, source, path) else {
                return Ok(false);
            };
            let field_is_total = matches!(
                field.field_type,
                terminal_psi::StructuralFieldType::Scalar(field_scalar) if total_scalar(field_scalar)
            ) || matches!(
                field.field_type,
                terminal_psi::StructuralFieldType::IeeeFloat(_)
            );
            if !field_is_total {
                return Ok(false);
            }
            Ok(!field_has_scalar_qualification(
                &module.types.scalar_qualifications,
                field.id,
            ))
        }
        crate::Position::ByteElement => Ok(true),
    }
}

/// Whether arbitrary storage bits establish every field of this declaration,
/// leaving only `requires` clauses on `root` itself to be proved through a
/// deferred establishment window (`wiki/spec/layouts/recasts.md#deferred-establishment-on-exclusive-storage-casts`).
fn all_field_bit_patterns_are_valid_indexed(
    types: &StructuralTypeIndex<'_>,
    qualifications: &terminal_psi::ScalarQualificationCatalog,
    root: StructuralTypeId,
) -> Result<bool, &'static str> {
    let declaration = types
        .find(root)
        .ok_or("representation validity lost its declaration")?;
    if declaration.owns_linear_claim
        || declaration.scalar_restriction.is_some()
        || declaration.requires.is_empty()
    {
        return Ok(false);
    }
    let StructuralTypeShape::Record {
        fields: stored,
        storage,
    } = &declaration.shape
    else {
        return Ok(false);
    };
    if matches!(
        storage,
        StructuralRecordStorage::AccessView(_) | StructuralRecordStorage::Accessor(_)
    ) {
        return Ok(false);
    }
    check_bit_patterns(
        types.types(),
        |identity| types.position(identity),
        qualifications,
        ValidityRoot::DeferredFields(stored),
    )
}

/// Whether arbitrary storage bits establish this declaration and its fields.
pub fn all_bit_patterns_are_valid(
    declarations: &[terminal_psi::StructuralTypeDeclaration],
    qualifications: &terminal_psi::ScalarQualificationCatalog,
    root: StructuralTypeId,
) -> Result<bool, &'static str> {
    // Published declarations are ordered. A one-off query needs no descriptor
    // inventories. Retain first-match lookup for unordered, unfinished catalogs.
    if !declarations.is_sorted_by_key(|declaration| declaration.id) {
        let types = StructuralTypeIndex::new(declarations);
        return all_bit_patterns_are_valid_indexed(&types, qualifications, root);
    }
    check_bit_patterns(
        declarations,
        |identity| terminal_psi::types::structural_type_position(declarations, identity),
        qualifications,
        ValidityRoot::Declaration(root),
    )
}

fn all_bit_patterns_are_valid_indexed(
    types: &StructuralTypeIndex<'_>,
    qualifications: &terminal_psi::ScalarQualificationCatalog,
    root: StructuralTypeId,
) -> Result<bool, &'static str> {
    check_bit_patterns(
        types.types(),
        |identity| types.position(identity),
        qualifications,
        ValidityRoot::Declaration(root),
    )
}

enum ValidityRoot<'a> {
    Declaration(StructuralTypeId),
    DeferredFields(&'a [terminal_psi::StructuralFieldDeclaration]),
}

fn total_scalar(scalar: ScalarType) -> bool {
    matches!(scalar, ScalarType::Integer(integer) if !integer.is_address())
        || matches!(scalar, ScalarType::IeeeFloat(_))
}

fn field_has_scalar_qualification(
    qualifications: &terminal_psi::ScalarQualificationCatalog,
    field_id: semantic_vocabulary::StructuralFieldId,
) -> bool {
    qualifications.fields.iter().any(|row| {
        row.field == field_id
            && row.value_type.qualifications != semantic_vocabulary::ScalarQualificationSetId::ZERO
    })
}

fn primitive_has_scalar_qualification(
    qualifications: &terminal_psi::ScalarQualificationCatalog,
    structural_type: StructuralTypeId,
) -> bool {
    qualifications.primitives.iter().any(|row| {
        row.structural_type == structural_type
            && row.value_type.qualifications != semantic_vocabulary::ScalarQualificationSetId::ZERO
    })
}

/// Whether the payload chain of a zero-sentinel `Sum` carries a scalar domain
/// qualification on its payload field or any single-live-field wrapper record.
pub(super) fn zero_sentinel_sum_has_scalar_qualification<'a>(
    find: impl Fn(StructuralTypeId) -> Option<&'a terminal_psi::StructuralTypeDeclaration>,
    is_field_qualified: impl Fn(semantic_vocabulary::StructuralFieldId) -> bool,
    declaration: &'a terminal_psi::StructuralTypeDeclaration,
) -> bool {
    let StructuralTypeShape::Sum { cases } = &declaration.shape else {
        return false;
    };
    let [_, payload_case] = cases.as_slice() else {
        return false;
    };
    let mut live_fields = payload_case
        .fields
        .iter()
        .filter(|field| !field.relevance.is_erased());
    let Some(mut field) = live_fields.next() else {
        return false;
    };
    if live_fields.next().is_some() {
        return false;
    }
    let mut visited = vec![declaration.id];
    loop {
        if is_field_qualified(field.id) {
            return true;
        }
        let terminal_psi::StructuralFieldType::Structural(child_id) = field.field_type else {
            return false;
        };
        if visited.contains(&child_id) {
            return false;
        }
        visited.push(child_id);
        let Some(child) = find(child_id) else {
            return false;
        };
        let StructuralTypeShape::Record { fields, .. } = &child.shape else {
            return false;
        };
        let mut child_live = fields
            .iter()
            .filter(|candidate| !candidate.relevance.is_erased());
        let Some(inner) = child_live.next() else {
            return false;
        };
        if child_live.next().is_some() {
            return false;
        }
        field = inner;
    }
}

fn check_bit_patterns(
    declarations: &[terminal_psi::StructuralTypeDeclaration],
    position: impl Fn(StructuralTypeId) -> Option<usize>,
    qualifications: &terminal_psi::ScalarQualificationCatalog,
    root: ValidityRoot<'_>,
) -> Result<bool, &'static str> {
    use terminal_psi::StructuralFieldType;

    let mut pending = SlotWorklist::default();
    let enqueue = |pending: &mut SlotWorklist, identity| -> Result<(), &'static str> {
        let slot = position(identity).ok_or("representation validity lost its declaration")?;
        pending.enqueue_slot(slot);
        Ok(())
    };
    let mut fields = Vec::new();
    let mut check_fields = |pending: &mut SlotWorklist,
                            stored: &[terminal_psi::StructuralFieldDeclaration]|
     -> Result<bool, &'static str> {
        for field in stored.iter().filter(|field| !field.relevance.is_erased()) {
            // Qualifications belong to each field, even for a repeated child.
            if !qualifications.fields.is_empty() {
                fields.push(field.id);
            }
            let field_valid = match field.field_type {
                StructuralFieldType::Structural(child) => {
                    enqueue(pending, child)?;
                    true
                }
                StructuralFieldType::Scalar(scalar) if total_scalar(scalar) => true,
                _ => false,
            };
            if !field_valid {
                return Ok(false);
            }
        }
        Ok(true)
    };

    match root {
        ValidityRoot::Declaration(identity) => enqueue(&mut pending, identity)?,
        // Only the outer record may defer its requirements. A backedge to
        // that record must still visit it as an ordinary nested declaration.
        ValidityRoot::DeferredFields(stored) => {
            if !check_fields(&mut pending, stored)? {
                return Ok(false);
            }
        }
    }
    while let Some(slot) = pending.pop() {
        let declaration = &declarations[slot];
        if matches!(declaration.shape, StructuralTypeShape::Sum { .. })
            && terminal_psi::sum_zero_sentinel_total_integer_by(
                |identity| position(identity).map(|slot| &declarations[slot]),
                declaration,
            )
            .is_some()
            && !zero_sentinel_sum_has_scalar_qualification(
                |identity| position(identity).map(|slot| &declarations[slot]),
                |field_id| field_has_scalar_qualification(qualifications, field_id),
                declaration,
            )
        {
            continue;
        }
        if declaration.owns_linear_claim
            || declaration.scalar_restriction.is_some()
            || !declaration.requires.is_empty()
        {
            return Ok(false);
        }
        let shape_valid = match &declaration.shape {
            StructuralTypeShape::PrimitiveScalar(scalar)
                if total_scalar(*scalar)
                    && !primitive_has_scalar_qualification(qualifications, declaration.id) =>
            {
                true
            }
            StructuralTypeShape::FixedArray { element, .. } => {
                enqueue(&mut pending, *element)?;
                true
            }
            StructuralTypeShape::Record {
                fields: stored,
                storage,
            } if !matches!(
                storage,
                StructuralRecordStorage::AccessView(_) | StructuralRecordStorage::Accessor(_)
            ) =>
            {
                check_fields(&mut pending, stored)?
            }
            _ => false,
        };
        if !shape_valid {
            return Ok(false);
        }
    }
    if fields.is_empty() {
        return Ok(true);
    }
    if fields.len() > 1 && !fields.windows(2).all(|pair| pair[0] <= pair[1]) {
        fields.sort_unstable();
    }
    Ok(!qualifications.fields.iter().any(|row| {
        fields.binary_search(&row.field).is_ok()
            && row.value_type.qualifications != semantic_vocabulary::ScalarQualificationSetId::ZERO
    }))
}

pub(crate) fn target_carriers(
    input: &TargetLayoutInput,
) -> Option<semantic_vocabulary::TargetCarrierLayout> {
    Some(semantic_vocabulary::TargetCarrierLayout {
        pointer_byte_size: input.pointer_size,
        pointer_byte_alignment: input.pointer_alignment,
        descriptor_byte_size: input.pointer_size.checked_mul(2)?,
        descriptor_byte_alignment: input.pointer_alignment,
        case_tag_byte_size: input.case_tag_size,
        case_tag_byte_alignment: input.case_tag_alignment,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{
        AuthoredFieldStorage, AuthoredRecordStorage, IntegerSign, IntegerType, StructuralFieldId,
    };
    use terminal_psi::{
        ArrayExtent, BindingRelevance, StructuralAccess, StructuralFieldDeclaration,
        StructuralFieldType, StructuralTypeDeclaration, TargetLayoutFieldStorage,
        TargetLayoutSchemaArgument, TerminalIdentityIndex,
    };

    fn ty(raw: u64) -> StructuralTypeId {
        StructuralTypeId::new(raw).unwrap()
    }
    fn declaration(raw: u64, shape: StructuralTypeShape) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            id: ty(raw),
            identity: TerminalIdentityIndex(raw as u32),
            shape,
            quotient_carrier: None,
            owns_linear_claim: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
            requires: Vec::new(),
        }
    }

    #[test]
    fn borrowed_scalar_views_use_the_declared_storage_width() {
        use semantic_vocabulary::{BlockId, ContractId, MachineId, PlaceId};
        let place = PlaceId::new(1).unwrap();
        let mut module = TerminalModule::declarations();
        module.types.structural_types.push(declaration(
            1,
            StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(
                IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
            )),
        ));
        let mut machine = terminal_psi::TerminalMachine {
            id: MachineId::new(1).unwrap(),
            entry: BlockId::new(1).unwrap(),
            assembly_target_requirement: terminal_psi::RegisterTargetApplicability::Any,
            assembly_verbatim: false,
            attachment: None,
            ranked_scc: None,
            structural_places: vec![terminal_psi::StructuralPlaceDeclaration {
                id: place,
                kind: semantic_vocabulary::StructuralPlaceKind::Parameter { position: 0 },
            }]
            .into(),
            call_formations: Default::default(),
            block_entry_claims: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            blocks: Default::default(),
            contract: terminal_psi::MachineContract::empty(ContractId::new(1).unwrap()),
        };
        machine
            .structural_parameters
            .push(terminal_psi::StructuralParameterDeclaration {
                place,
                position: 0,
                structural_type: ty(1),
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                access: StructuralAccess::SharedBorrow,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
            });
        // A logical u64 can arrive through a u32 codec. Looking at its
        // displayed type alone cannot establish an eight-byte byte view.
        assert_eq!(
            validate_reference_view_source(&module, &machine, place),
            Err("reference view source has no fixed incoming storage width")
        );
        machine.structural_parameters[0].access = StructuralAccess::MutableBorrow;
        machine.structural_parameters[0].multiplicity =
            terminal_psi::StructuralMultiplicity::Affine;
        assert_eq!(
            validate_reference_view_source(&module, &machine, place),
            Ok(())
        );
        machine.structural_parameters[0].access = StructuralAccess::Owned;
        machine.structural_parameters[0].multiplicity =
            terminal_psi::StructuralMultiplicity::Unrestricted;
        assert_eq!(
            validate_reference_view_source(&module, &machine, place),
            Ok(())
        );
        machine.structural_parameters[0].access = StructuralAccess::SharedBorrow;
        module.types.structural_types[0].shape = StructuralTypeShape::PrimitiveScalar(
            ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap()),
        );
        assert_eq!(
            validate_reference_view_source(&module, &machine, place),
            Ok(())
        );
        machine.structural_parameters.clear();
        assert_eq!(
            validate_reference_view_source(&module, &machine, place),
            Err("reference view source has no established owned or incoming storage")
        );
    }

    #[test]
    fn a_writable_window_requires_total_backing_elements() {
        let mut module = TerminalModule::declarations();
        let unsigned = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap());
        module.types.structural_types = vec![
            declaration(1, StructuralTypeShape::PrimitiveScalar(unsigned)),
            declaration(
                2,
                StructuralTypeShape::FixedArray {
                    element: ty(1),
                    length: ArrayExtent::Literal(3),
                },
            ),
        ];
        let path = [StructuralPathSegment::FixedRange { start: 1, end: 2 }];
        let types = crate::descriptors::descriptor_lifetimes::StructuralTypeIndex::new(
            &module.types.structural_types,
        );
        assert_eq!(
            viewed_source_is_total(&module, &types, None, ty(2), &path),
            Ok(true)
        );
        module.types.structural_types[0].shape = StructuralTypeShape::PrimitiveScalar(
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        );
        let types = crate::descriptors::descriptor_lifetimes::StructuralTypeIndex::new(
            &module.types.structural_types,
        );
        assert_eq!(
            viewed_source_is_total(&module, &types, None, ty(2), &path),
            Ok(false)
        );
    }

    #[test]
    fn projected_alignment_does_not_turn_repeated_storage_gaps_into_bytes() {
        let unsigned =
            |bits| ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, bits).unwrap());
        let array = |element, length| StructuralTypeShape::FixedArray {
            element: ty(element),
            length: ArrayExtent::Literal(length),
        };
        let field = TerminalIdentityIndex(7);
        for (element_stride, expected) in [(1, true), (2, false)] {
            let mut module = TerminalModule::declarations();
            module.types.structural_types = vec![
                declaration(1, StructuralTypeShape::PrimitiveScalar(unsigned(8))),
                declaration(2, array(1, 8)),
                declaration(
                    3,
                    StructuralTypeShape::Record {
                        fields: vec![StructuralFieldDeclaration {
                            declaration_identity: Default::default(),
                            id: StructuralFieldId::new(1).unwrap(),
                            identity: field,
                            field_type: StructuralFieldType::Structural(ty(2)),
                            storage: Some(AuthoredFieldStorage::Repeated {
                                byte_offset: 0,
                                element_stride,
                            }),
                            inline_carrier: None,
                            relevance: BindingRelevance::Relevant,
                        }],
                        storage: StructuralRecordStorage::Authored(AuthoredRecordStorage {
                            byte_size: 16,
                            byte_alignment: 8,
                        }),
                    },
                ),
                declaration(4, StructuralTypeShape::PrimitiveScalar(unsigned(64))),
                declaration(5, array(4, 1)),
                declaration(
                    6,
                    StructuralTypeShape::Reference {
                        referent: ty(5),
                        access: StructuralAccess::SharedBorrow,
                    },
                ),
            ];
            assert_eq!(
                reference_view_compatible(
                    &module,
                    ty(3),
                    &[StructuralPathSegment::Field(field)],
                    ty(6),
                    None,
                ),
                Ok(expected)
            );
        }
    }

    #[test]
    fn repeated_fields_share_a_sparse_child_but_keep_their_qualifications() {
        let child = 1_000_003;
        let scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
        let mut declarations = [
            declaration(
                1,
                StructuralTypeShape::Record {
                    fields: (1..=130)
                        .map(|identity| StructuralFieldDeclaration {
                            declaration_identity: Default::default(),
                            id: StructuralFieldId::new(identity).unwrap(),
                            identity: TerminalIdentityIndex(identity as u32),
                            field_type: StructuralFieldType::Structural(ty(child)),
                            storage: None,
                            inline_carrier: None,
                            relevance: BindingRelevance::Relevant,
                        })
                        .collect(),
                    storage: StructuralRecordStorage::Packed,
                },
            ),
            declaration(child, StructuralTypeShape::PrimitiveScalar(scalar)),
        ];
        let mut qualifications = terminal_psi::ScalarQualificationCatalog::default();
        assert_eq!(
            all_bit_patterns_are_valid(&declarations, &qualifications, ty(1)),
            Ok(true)
        );
        qualifications
            .fields
            .push(terminal_psi::ScalarFieldQualification {
                field: StructuralFieldId::new(130).unwrap(),
                value_type: semantic_vocabulary::QualifiedScalarType {
                    scalar_type: scalar,
                    qualifications: semantic_vocabulary::ScalarQualificationSetId::new(1),
                    secrecy: Default::default(),
                },
            });
        assert_eq!(
            all_bit_patterns_are_valid(&declarations, &qualifications, ty(1)),
            Ok(false)
        );
        qualifications.fields.clear();
        declarations[0]
            .requires
            .push(semantic_vocabulary::Proposition::Truth);
        let deferred = |declarations: &[StructuralTypeDeclaration]| {
            all_field_bit_patterns_are_valid_indexed(
                &StructuralTypeIndex::new(declarations),
                &qualifications,
                ty(1),
            )
        };
        assert_eq!(deferred(&declarations), Ok(true));
        declarations[1].shape = StructuralTypeShape::FixedArray {
            element: ty(1),
            length: ArrayExtent::Literal(1),
        };
        assert_eq!(deferred(&declarations), Ok(false));
        assert_eq!(
            deferred(&declarations[..1]),
            Err("representation validity lost its declaration")
        );
    }

    fn two_target_record_module() -> TerminalModule {
        let scalar =
            |bits| ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, bits).unwrap());
        let field = |raw| StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            id: StructuralFieldId::new(raw).unwrap(),
            identity: TerminalIdentityIndex(raw as u32),
            field_type: StructuralFieldType::Scalar(scalar(64)),
            storage: None,
            inline_carrier: None,
            relevance: BindingRelevance::Relevant,
        };
        let mut module = TerminalModule::declarations();
        module.types.structural_types = vec![
            declaration(1, StructuralTypeShape::PrimitiveScalar(scalar(8))),
            declaration(
                2,
                StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                )),
            ),
            declaration(
                3,
                StructuralTypeShape::Record {
                    fields: vec![field(1), field(2)],
                    storage: StructuralRecordStorage::TargetLayout(LayoutApplicationId(1)),
                },
            ),
            declaration(
                4,
                StructuralTypeShape::FixedArray {
                    element: ty(1),
                    length: ArrayExtent::Literal(16),
                },
            ),
            declaration(
                5,
                StructuralTypeShape::Reference {
                    referent: ty(4),
                    access: StructuralAccess::SharedBorrow,
                },
            ),
        ];
        let inputs: Vec<_> = ["linux_x86_64", "macos_arm64"]
            .into_iter()
            .map(|target| TargetLayoutInput {
                target: target.into(),
                pointer_size: 8,
                pointer_alignment: 8,
                case_tag_size: 8,
                case_tag_alignment: 8,
                little_endian: true,
            })
            .collect();
        let realizations = inputs
            .iter()
            .map(|input| TargetLayoutRealization {
                overlay_members: Vec::new(),
                tagged: None,
                target: input.target.clone(),
                pointer_size: input.pointer_size,
                pointer_alignment: input.pointer_alignment,
                case_tag_size: input.case_tag_size,
                case_tag_alignment: input.case_tag_alignment,
                little_endian: input.little_endian,
                schema_argument: TargetLayoutSchemaArgument {
                    abi_version: 1,
                    fields: Vec::new(),
                    retired_field_identities: Vec::new(),
                },
                storage: AuthoredRecordStorage {
                    byte_size: 16,
                    byte_alignment: 8,
                },
                fields: [8, 0]
                    .into_iter()
                    .enumerate()
                    .map(|(ordinal, byte_offset)| TargetLayoutFieldStorage {
                        field: StructuralFieldId::new(ordinal as u64 + 1).unwrap(),
                        storage: AuthoredFieldStorage::Direct { byte_offset },
                    })
                    .collect(),
            })
            .collect();
        module
            .layouts
            .target_layout_applications
            .push(TargetLayoutApplication {
                id: LayoutApplicationId(1),
                record: ty(3),
                schema: ty(3),
                policy_identity: TerminalIdentityIndex(6),
                plan_identity: TerminalIdentityIndex(7),
                target_inputs: inputs,
                realizations,
            });
        module
    }

    #[test]
    fn prepared_view_distinguishes_missing_declarations_from_invalid_bits() {
        let mut module = two_target_record_module();
        for (element, expected) in [
            (ty(2), ReferenceViewTargetError::UnestablishedValidity),
            (ty(99), ReferenceViewTargetError::MissingDeclaration),
        ] {
            module.types.structural_types[3].shape = StructuralTypeShape::FixedArray {
                element,
                length: ArrayExtent::Literal(16),
            };
            let types = StructuralTypeIndex::new(&module.types.structural_types);
            let properties = StructuralLayoutProperties::precompute(&module, &types);
            assert_eq!(
                validate_reference_view_target_with_properties(
                    &module,
                    &types,
                    &properties,
                    ty(5),
                    None
                ),
                Err(expected)
            );
        }
    }

    #[test]
    fn a_shared_view_checks_all_targets_and_does_not_create_boolean_validity() {
        // The bytes must fit every retained target, and equal byte counts
        // cannot turn arbitrary stored bytes into valid Boolean values.
        let mut module = two_target_record_module();
        assert_eq!(
            reference_view_compatible(&module, ty(3), &[], ty(5), None),
            Ok(true)
        );
        assert_eq!(
            reference_view_compatible(
                &module,
                ty(5),
                &[StructuralPathSegment::Referent],
                ty(5),
                None
            ),
            Err("reference view crossing requires its captured physical storage correspondence"),
        );
        module.layouts.target_layout_applications[0].realizations[1]
            .storage
            .byte_size = 32;
        assert_eq!(
            reference_view_compatible(&module, ty(3), &[], ty(5), None),
            Ok(false)
        );
        module.layouts.target_layout_applications[0].realizations[1]
            .storage
            .byte_size = 16;
        module.types.structural_types[3].shape = StructuralTypeShape::FixedArray {
            element: ty(1),
            length: ArrayExtent::Literal(15),
        };
        assert_eq!(
            reference_view_compatible(&module, ty(3), &[], ty(5), None),
            Ok(false)
        );
        module.types.structural_types[3].shape = StructuralTypeShape::FixedArray {
            element: ty(2),
            length: ArrayExtent::Literal(16),
        };
        assert_eq!(
            reference_view_compatible(&module, ty(3), &[], ty(5), None),
            Err("reference view requires target validity not established by its source bits")
        );
    }

    fn nested_target_module() -> TerminalModule {
        let mut module = two_target_record_module();
        let StructuralTypeShape::Record { fields, .. } =
            &mut module.types.structural_types[2].shape
        else {
            unreachable!()
        };
        let mut nested_field = fields[0].clone();
        nested_field.id = StructuralFieldId::new(3).unwrap();
        nested_field.identity = TerminalIdentityIndex(3);
        let nested_field_id = nested_field.id;
        fields[0].field_type = StructuralFieldType::Structural(ty(6));
        let nested_id = LayoutApplicationId(2);
        module.types.structural_types.push(declaration(
            6,
            StructuralTypeShape::Record {
                fields: vec![nested_field],
                storage: StructuralRecordStorage::TargetLayout(nested_id),
            },
        ));
        let outer = &mut module.layouts.target_layout_applications[0];
        let mut nested = outer.clone();
        nested.record = ty(6);
        nested.schema = ty(6);
        nested.id = nested_id;
        for realization in &mut nested.realizations {
            realization.storage.byte_size = 8;
            realization.fields.truncate(1);
            realization.fields[0].field = nested_field_id;
            realization.fields[0].storage = AuthoredFieldStorage::Direct { byte_offset: 0 };
        }
        outer.target_inputs.truncate(1);
        outer.realizations.truncate(1);
        module.layouts.target_layout_applications.push(nested);
        module
    }

    #[test]
    fn repeated_fields_cannot_hide_a_later_outer_layout() {
        let mut module = nested_target_module();
        let wrapper = 1_000_003;
        let fields = [3, 3, 3, 6]
            .into_iter()
            .enumerate()
            .map(|(index, child)| StructuralFieldDeclaration {
                declaration_identity: Default::default(),
                id: StructuralFieldId::new(index as u64 + 4).unwrap(),
                identity: TerminalIdentityIndex(index as u32 + 4),
                field_type: StructuralFieldType::Structural(ty(child)),
                storage: None,
                inline_carrier: None,
                relevance: BindingRelevance::Relevant,
            })
            .collect();
        module.types.structural_types.push(declaration(
            wrapper,
            StructuralTypeShape::Record {
                fields,
                storage: StructuralRecordStorage::Packed,
            },
        ));
        let types = StructuralTypeIndex::new(&module.types.structural_types);
        assert!(matches!(
            view_layouts(&module, &types, ty(wrapper), ty(3)),
            Err("reference view layouts were prepared for different target inputs")
        ));
        module.layouts.target_layout_applications[1]
            .target_inputs
            .truncate(1);
        let layouts = view_layouts(&module, &types, ty(wrapper), ty(wrapper)).unwrap();
        // Record 6 is both a direct field and nested inside record 3.
        assert_eq!(layouts.applications.len(), 3);
    }

    #[test]
    fn nested_layouts_must_cover_each_outer_target_with_its_exact_geometry() {
        let mut module = nested_target_module();
        // The second deployment selects the nested record independently.
        assert_eq!(
            reference_view_compatible(&module, ty(3), &[], ty(5), None),
            Ok(true)
        );
        // The same nested record as a separate outer operand owes its own
        // target set. The intersection of the two sets cannot establish it.
        let types = StructuralTypeIndex::new(&module.types.structural_types);
        assert!(matches!(
            view_layouts(&module, &types, ty(3), ty(6)),
            Err("reference view layouts were prepared for different target inputs")
        ));

        let nested = &mut module.layouts.target_layout_applications[1];
        nested.realizations[0].pointer_alignment = 4;
        assert_eq!(
            reference_view_compatible(&module, ty(3), &[], ty(5), None),
            Err("reference view lacks a matching target realization for a required record layout")
        );
        let nested = &mut module.layouts.target_layout_applications[1];
        nested.target_inputs.remove(0);
        assert_eq!(
            reference_view_compatible(&module, ty(3), &[], ty(5), None),
            Err("reference view lacks a matching target realization for a required record layout")
        );
    }

    #[test]
    fn a_deferred_record_layout_cannot_establish_a_byte_view() {
        let mut module = two_target_record_module();
        let layout = &mut module.layouts.target_layout_applications[0];
        layout.target_inputs.clear();
        layout.realizations.clear();
        assert_eq!(
            reference_view_compatible(&module, ty(3), &[], ty(5), None),
            Err("reference view requires target facts for a deferred record layout"),
        );
    }

    #[test]
    fn a_projected_view_supplies_target_carriers_to_sibling_sums() {
        // The selected record contributes the target's carrier roster. Its
        // source field is aligned and large enough, but a sibling sum also
        // needs that roster to calculate the enclosing record's geometry.
        let scalar =
            |bits| ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, bits).unwrap());
        let field = |raw, field_type| StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            id: StructuralFieldId::new(raw).unwrap(),
            identity: TerminalIdentityIndex(raw as u32),
            field_type,
            storage: None,
            inline_carrier: None,
            relevance: BindingRelevance::Relevant,
        };
        let mut module = two_target_record_module();
        let selected = module.types.structural_types[2].shape.clone();
        module.types.structural_types[2].shape = StructuralTypeShape::Record {
            fields: vec![
                field(3, StructuralFieldType::Structural(ty(6))),
                field(5, StructuralFieldType::Structural(ty(4))),
                field(4, StructuralFieldType::Scalar(scalar(64))),
            ],
            storage: StructuralRecordStorage::Packed,
        };
        module.types.structural_types[4].shape = StructuralTypeShape::Reference {
            referent: ty(7),
            access: StructuralAccess::SharedBorrow,
        };
        module.types.structural_types.extend([
            declaration(
                6,
                StructuralTypeShape::Sum {
                    cases: vec![terminal_psi::StructuralCaseDeclaration {
                        declaration_identity: Default::default(),
                        id: semantic_vocabulary::StructuralCaseId::new(1).unwrap(),
                        identity: TerminalIdentityIndex(9),
                        fields: Vec::new(),
                    }],
                },
            ),
            declaration(7, selected),
        ]);
        let application = &mut module.layouts.target_layout_applications[0];
        application.record = ty(7);
        application.schema = ty(7);
        let compatible = |module: &TerminalModule| {
            reference_view_compatible(
                module,
                ty(3),
                &[StructuralPathSegment::Field(TerminalIdentityIndex(5))],
                ty(5),
                None,
            )
        };
        assert_eq!(compatible(&module), Ok(true));

        // A four-byte tag moves the same window to an unaligned offset on
        // one retained target. The other target's eight-byte tag cannot
        // stand in for it.
        let application = &mut module.layouts.target_layout_applications[0];
        application.target_inputs[0].case_tag_size = 4;
        application.target_inputs[0].case_tag_alignment = 4;
        application.realizations[0].case_tag_size = 4;
        application.realizations[0].case_tag_alignment = 4;
        assert_eq!(compatible(&module), Ok(false));
        let application = &mut module.layouts.target_layout_applications[0];
        application.target_inputs[0].case_tag_size = 8;
        application.target_inputs[0].case_tag_alignment = 8;
        application.realizations[0].case_tag_size = 8;
        application.realizations[0].case_tag_alignment = 8;

        // Target carriers cannot enlarge a short field or supply alignment
        // that its actual position lacks.
        module.types.structural_types[3].shape = StructuralTypeShape::FixedArray {
            element: ty(1),
            length: ArrayExtent::Literal(15),
        };
        assert_eq!(compatible(&module), Ok(false));
        module.types.structural_types[3].shape = StructuralTypeShape::FixedArray {
            element: ty(1),
            length: ArrayExtent::Literal(16),
        };
        let StructuralTypeShape::Record { fields, .. } =
            &mut module.types.structural_types[2].shape
        else {
            unreachable!();
        };
        fields.insert(1, field(8, StructuralFieldType::Scalar(scalar(8))));
        assert_eq!(compatible(&module), Ok(false));
    }

    #[test]
    fn viewed_source_is_total_checks_field_type_case_selection_and_access_storage() {
        use semantic_vocabulary::{
            BoundedIntegerType, IeeeFloatFormat, IntegerValue, Proposition,
            ScalarQualificationSetId, ScalarRefinement, ScalarTerm, StructuralCaseId,
        };
        use terminal_psi::{ScalarFieldQualification, StructuralCaseDeclaration};

        let u32_type = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
        let u32_scalar = ScalarType::Integer(u32_type);
        let bounded = BoundedIntegerType::new(
            u32_type,
            IntegerValue::Unsigned(1),
            IntegerValue::Unsigned(10),
        )
        .unwrap();
        let refined = ScalarRefinement::new(
            u32_scalar,
            Proposition::LessOrEqual(
                ScalarTerm::integer(u32_type, IntegerValue::Unsigned(1)).unwrap(),
                ScalarTerm::value(ScalarRefinement::SUBJECT, u32_scalar),
            ),
        )
        .unwrap();
        let make_field = |raw: u64, identity: u32, field_type| StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            id: StructuralFieldId::new(raw).unwrap(),
            identity: TerminalIdentityIndex(identity),
            field_type,
            storage: None,
            inline_carrier: None,
            relevance: BindingRelevance::Relevant,
        };

        let mut module = TerminalModule::declarations();
        module.types.structural_types = vec![
            declaration(
                1,
                StructuralTypeShape::Record {
                    fields: vec![
                        make_field(1, 10, StructuralFieldType::Scalar(u32_scalar)),
                        make_field(
                            2,
                            11,
                            StructuralFieldType::IeeeFloat(IeeeFloatFormat::Binary32),
                        ),
                        make_field(
                            3,
                            12,
                            StructuralFieldType::BoundedInteger(std::sync::Arc::new(bounded)),
                        ),
                        make_field(
                            4,
                            13,
                            StructuralFieldType::RefinedScalar(std::sync::Arc::new(refined)),
                        ),
                        make_field(5, 14, StructuralFieldType::Atomic(u32_scalar)),
                        make_field(
                            6,
                            15,
                            StructuralFieldType::AtomicBoundedInteger(std::sync::Arc::new(bounded)),
                        ),
                    ],
                    storage: StructuralRecordStorage::Packed,
                },
            ),
            declaration(
                2,
                StructuralTypeShape::Sum {
                    cases: vec![
                        StructuralCaseDeclaration {
                            declaration_identity: Default::default(),
                            id: StructuralCaseId::new(1).unwrap(),
                            identity: TerminalIdentityIndex(20),
                            fields: vec![make_field(
                                7,
                                30,
                                StructuralFieldType::Scalar(u32_scalar),
                            )],
                        },
                        StructuralCaseDeclaration {
                            declaration_identity: Default::default(),
                            id: StructuralCaseId::new(2).unwrap(),
                            identity: TerminalIdentityIndex(21),
                            fields: vec![make_field(
                                8,
                                30,
                                StructuralFieldType::Scalar(u32_scalar),
                            )],
                        },
                    ],
                },
            ),
            declaration(
                3,
                StructuralTypeShape::Record {
                    fields: vec![make_field(9, 40, StructuralFieldType::Scalar(u32_scalar))],
                    storage: StructuralRecordStorage::AccessView(AuthoredRecordStorage {
                        byte_size: 4,
                        byte_alignment: 4,
                    }),
                },
            ),
            declaration(
                4,
                StructuralTypeShape::Record {
                    fields: vec![make_field(10, 41, StructuralFieldType::Scalar(u32_scalar))],
                    storage: StructuralRecordStorage::Accessor(AuthoredRecordStorage {
                        byte_size: 4,
                        byte_alignment: 4,
                    }),
                },
            ),
        ];
        module
            .types
            .scalar_qualifications
            .fields
            .push(ScalarFieldQualification {
                field: StructuralFieldId::new(8).unwrap(),
                value_type: semantic_vocabulary::QualifiedScalarType {
                    scalar_type: u32_scalar,
                    qualifications: ScalarQualificationSetId::new(1),
                    secrecy: Default::default(),
                },
            });

        let types = StructuralTypeIndex::new(&module.types.structural_types);
        assert_eq!(
            viewed_source_is_total(
                &module,
                &types,
                None,
                ty(1),
                &[StructuralPathSegment::Field(TerminalIdentityIndex(10))],
            ),
            Ok(true)
        );
        assert_eq!(
            viewed_source_is_total(
                &module,
                &types,
                None,
                ty(1),
                &[StructuralPathSegment::Field(TerminalIdentityIndex(11))],
            ),
            Ok(true)
        );
        for restricted_identity in [12, 13, 14, 15] {
            assert_eq!(
                viewed_source_is_total(
                    &module,
                    &types,
                    None,
                    ty(1),
                    &[StructuralPathSegment::Field(TerminalIdentityIndex(
                        restricted_identity
                    ))],
                ),
                Ok(false),
                "restricted field identity {restricted_identity} must not be total"
            );
        }
        assert_eq!(
            viewed_source_is_total(
                &module,
                &types,
                None,
                ty(2),
                &[
                    StructuralPathSegment::Case(StructuralCaseId::new(1).unwrap()),
                    StructuralPathSegment::Field(TerminalIdentityIndex(30)),
                ],
            ),
            Ok(true)
        );
        assert_eq!(
            viewed_source_is_total(
                &module,
                &types,
                None,
                ty(2),
                &[
                    StructuralPathSegment::Case(StructuralCaseId::new(2).unwrap()),
                    StructuralPathSegment::Field(TerminalIdentityIndex(30)),
                ],
            ),
            Ok(false)
        );
        assert_eq!(
            viewed_source_is_total(
                &module,
                &types,
                None,
                ty(3),
                &[StructuralPathSegment::Field(TerminalIdentityIndex(40))],
            ),
            Ok(false)
        );
        assert_eq!(
            viewed_source_is_total(
                &module,
                &types,
                None,
                ty(4),
                &[StructuralPathSegment::Field(TerminalIdentityIndex(41))],
            ),
            Ok(false)
        );
    }

    #[test]
    fn bit_pattern_validity_rejects_qualified_primitives_zero_sentinels_and_access_records() {
        use semantic_vocabulary::{
            BoundedIntegerType, IntegerValue, Proposition, ScalarQualificationSetId,
            StructuralCaseId,
        };
        use terminal_psi::{
            ScalarFieldQualification, ScalarPrimitiveQualification, StructuralCaseDeclaration,
        };

        let u8_type = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let u8_scalar = ScalarType::Integer(u8_type);
        let u32_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
        let nonzero_u8 = BoundedIntegerType::new(
            u8_type,
            IntegerValue::Unsigned(1),
            IntegerValue::Unsigned(255),
        )
        .unwrap();
        let make_field = |raw: u64, field_type| StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            id: StructuralFieldId::new(raw).unwrap(),
            identity: TerminalIdentityIndex(raw as u32),
            field_type,
            storage: None,
            inline_carrier: None,
            relevance: BindingRelevance::Relevant,
        };

        let mut module = TerminalModule::declarations();
        let mut access_view_requires = declaration(
            11,
            StructuralTypeShape::Record {
                fields: vec![make_field(11, StructuralFieldType::Scalar(u32_scalar))],
                storage: StructuralRecordStorage::AccessView(AuthoredRecordStorage {
                    byte_size: 4,
                    byte_alignment: 4,
                }),
            },
        );
        access_view_requires.requires.push(Proposition::Truth);
        let mut accessor_requires = declaration(
            12,
            StructuralTypeShape::Record {
                fields: vec![make_field(12, StructuralFieldType::Scalar(u32_scalar))],
                storage: StructuralRecordStorage::Accessor(AuthoredRecordStorage {
                    byte_size: 4,
                    byte_alignment: 4,
                }),
            },
        );
        accessor_requires.requires.push(Proposition::Truth);

        module.types.structural_types = vec![
            declaration(1, StructuralTypeShape::PrimitiveScalar(u32_scalar)),
            declaration(2, StructuralTypeShape::PrimitiveScalar(u32_scalar)),
            declaration(
                3,
                StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                )),
            ),
            declaration(
                4,
                StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                )),
            ),
            declaration(
                5,
                StructuralTypeShape::Reference {
                    referent: ty(3),
                    access: StructuralAccess::SharedBorrow,
                },
            ),
            declaration(
                6,
                StructuralTypeShape::Reference {
                    referent: ty(4),
                    access: StructuralAccess::SharedBorrow,
                },
            ),
            declaration(
                7,
                StructuralTypeShape::Sum {
                    cases: vec![
                        StructuralCaseDeclaration {
                            declaration_identity: Default::default(),
                            id: StructuralCaseId::new(1).unwrap(),
                            identity: TerminalIdentityIndex(1),
                            fields: Vec::new(),
                        },
                        StructuralCaseDeclaration {
                            declaration_identity: Default::default(),
                            id: StructuralCaseId::new(2).unwrap(),
                            identity: TerminalIdentityIndex(2),
                            fields: vec![make_field(
                                1,
                                StructuralFieldType::BoundedInteger(std::sync::Arc::new(
                                    nonzero_u8,
                                )),
                            )],
                        },
                    ],
                },
            ),
            declaration(
                8,
                StructuralTypeShape::Record {
                    fields: vec![make_field(
                        2,
                        StructuralFieldType::BoundedInteger(std::sync::Arc::new(nonzero_u8)),
                    )],
                    storage: StructuralRecordStorage::Packed,
                },
            ),
            declaration(
                9,
                StructuralTypeShape::Sum {
                    cases: vec![
                        StructuralCaseDeclaration {
                            declaration_identity: Default::default(),
                            id: StructuralCaseId::new(3).unwrap(),
                            identity: TerminalIdentityIndex(3),
                            fields: Vec::new(),
                        },
                        StructuralCaseDeclaration {
                            declaration_identity: Default::default(),
                            id: StructuralCaseId::new(4).unwrap(),
                            identity: TerminalIdentityIndex(4),
                            fields: vec![make_field(3, StructuralFieldType::Structural(ty(8)))],
                        },
                    ],
                },
            ),
            declaration(
                10,
                StructuralTypeShape::Record {
                    fields: vec![make_field(10, StructuralFieldType::Scalar(u32_scalar))],
                    storage: StructuralRecordStorage::AccessView(AuthoredRecordStorage {
                        byte_size: 4,
                        byte_alignment: 4,
                    }),
                },
            ),
            access_view_requires,
            accessor_requires,
        ];
        module
            .types
            .scalar_qualifications
            .primitives
            .push(ScalarPrimitiveQualification {
                structural_type: ty(2),
                value_type: semantic_vocabulary::QualifiedScalarType {
                    scalar_type: u32_scalar,
                    qualifications: ScalarQualificationSetId::new(1),
                    secrecy: Default::default(),
                },
            });
        module
            .types
            .scalar_qualifications
            .primitives
            .push(ScalarPrimitiveQualification {
                structural_type: ty(4),
                value_type: semantic_vocabulary::QualifiedScalarType {
                    scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                    qualifications: ScalarQualificationSetId::new(1),
                    secrecy: Default::default(),
                },
            });

        assert_eq!(
            all_bit_patterns_are_valid(
                &module.types.structural_types,
                &module.types.scalar_qualifications,
                ty(1),
            ),
            Ok(true)
        );
        assert_eq!(
            all_bit_patterns_are_valid(
                &module.types.structural_types,
                &module.types.scalar_qualifications,
                ty(2),
            ),
            Ok(false)
        );
        assert_eq!(
            is_proof_gated_boolean_view(&module, ty(5), Some(u8_scalar)),
            Some(u8_scalar)
        );
        assert_eq!(
            is_proof_gated_boolean_view(&module, ty(6), Some(u8_scalar)),
            None
        );
        assert_eq!(
            all_bit_patterns_are_valid(
                &module.types.structural_types,
                &module.types.scalar_qualifications,
                ty(7),
            ),
            Ok(true)
        );
        assert_eq!(
            all_bit_patterns_are_valid(
                &module.types.structural_types,
                &module.types.scalar_qualifications,
                ty(9),
            ),
            Ok(true)
        );

        module
            .types
            .scalar_qualifications
            .fields
            .push(ScalarFieldQualification {
                field: StructuralFieldId::new(1).unwrap(),
                value_type: semantic_vocabulary::QualifiedScalarType {
                    scalar_type: u8_scalar,
                    qualifications: ScalarQualificationSetId::new(1),
                    secrecy: Default::default(),
                },
            });
        module
            .types
            .scalar_qualifications
            .fields
            .push(ScalarFieldQualification {
                field: StructuralFieldId::new(2).unwrap(),
                value_type: semantic_vocabulary::QualifiedScalarType {
                    scalar_type: u8_scalar,
                    qualifications: ScalarQualificationSetId::new(1),
                    secrecy: Default::default(),
                },
            });
        assert_eq!(
            all_bit_patterns_are_valid(
                &module.types.structural_types,
                &module.types.scalar_qualifications,
                ty(7),
            ),
            Ok(false)
        );
        assert_eq!(
            all_bit_patterns_are_valid(
                &module.types.structural_types,
                &module.types.scalar_qualifications,
                ty(9),
            ),
            Ok(false)
        );

        let types = StructuralTypeIndex::new(&module.types.structural_types);
        assert_eq!(
            all_bit_patterns_are_valid(
                &module.types.structural_types,
                &module.types.scalar_qualifications,
                ty(10),
            ),
            Ok(false)
        );
        assert_eq!(
            all_field_bit_patterns_are_valid_indexed(
                &types,
                &module.types.scalar_qualifications,
                ty(11),
            ),
            Ok(false)
        );
        assert_eq!(
            all_field_bit_patterns_are_valid_indexed(
                &types,
                &module.types.scalar_qualifications,
                ty(12),
            ),
            Ok(false)
        );
    }
}
