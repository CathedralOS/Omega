use semantic_vocabulary::{ObligationId, PlaceId, Proposition, StructuralTypeId};
use terminal_psi::ExecutionSite;

use super::type_lookup::{
    DenseCarrierSlot, DenseTypeSlot, IndexedStructuralTypes, MachineCarrierLookup,
    MachineValueTypes, populate_machine_places, populate_machine_value_types,
    structural_types_by_id, unique_by_id,
};
use super::{ExecutionEvidenceGoal, MachineEvidenceGoals};

/// The receiving-range goal of a restricted primitive store: the destination
/// parameter's, or else the initialized local's, declared qualifications
/// select the restriction that the stored value must meet.
fn primitive_store_range_goal(
    machine: &terminal_psi::TerminalMachine,
    structural_types: &[terminal_psi::StructuralTypeDeclaration],
    structural_domains: &[terminal_psi::StructuralDomainDeclaration],
    destination: PlaceId,
    path: &[terminal_psi::StructuralPathSegment],
    value: semantic_vocabulary::ValueId,
) -> Option<Proposition> {
    let (root, whole, projected, additional) =
        if let Some(parameter) = machine.structural_parameter(destination) {
            (
                parameter.structural_type,
                parameter.qualifications.as_slice(),
                parameter.projected_qualifications.as_slice(),
                parameter.additional_input_qualifications.as_slice(),
            )
        } else {
            let result = machine
                .operations()
                .filter_map(|producer| producer.result.structural())
                .find(|result| result.place == destination)?;
            (
                result.structural_type,
                result.qualifications.as_slice(),
                result.projected_qualifications.as_slice(),
                result.additional_input_qualifications.as_slice(),
            )
        };
    let restriction = terminal_semantics::primitive_store_restriction(
        structural_types.iter(),
        structural_domains.iter(),
        root,
        whole,
        projected,
        additional,
        path,
    )??;
    terminal_semantics::scalar_field_requirement(&restriction, value)
}

pub(super) fn operation_safety_obligation(
    kind: &terminal_psi::OperationKind,
) -> Option<ObligationId> {
    use terminal_psi::OperationKind;
    match kind {
        OperationKind::IntegerExactCast { obligation, .. }
        | OperationKind::ExactIntegerShiftLeft { obligation, .. }
        | OperationKind::ExactIntegerShiftRight { obligation, .. }
        | OperationKind::ExactIntegerAdd { obligation, .. }
        | OperationKind::ExactIntegerSubtract { obligation, .. }
        | OperationKind::ExactIntegerMultiply { obligation, .. }
        | OperationKind::ExactIntegerDivide { obligation, .. }
        | OperationKind::ExactIntegerRemainder { obligation, .. }
        | OperationKind::WrappingIntegerDivide { obligation, .. }
        | OperationKind::WrappingIntegerRemainder { obligation, .. }
        | OperationKind::SaturatingIntegerDivide { obligation, .. }
        | OperationKind::SaturatingIntegerRemainder { obligation, .. }
        | OperationKind::ByteSequenceRead { obligation, .. }
        | OperationKind::ByteSequenceWrite { obligation, .. }
        | OperationKind::StructuralByteSequenceFieldRead { obligation, .. }
        | OperationKind::ElementViewRead { obligation, .. }
        | OperationKind::ElementViewWrite { obligation, .. }
        | OperationKind::ByteSequenceSubslice { obligation, .. }
        | OperationKind::ElementViewSubslice { obligation, .. }
        | OperationKind::ElementViewFixedArray { obligation, .. } => Some(*obligation),
        OperationKind::CpuSupports { .. }
        | OperationKind::ActivateTaskRegister { .. }
        | OperationKind::PackedIntegerUnary { .. }
        | OperationKind::PackedIntegerBinary { .. }
        | OperationKind::PackedIntegerTernary { .. }
        | OperationKind::PackedFloatUnary { .. }
        | OperationKind::PackedFloatBinary { .. }
        | OperationKind::PackedFloatTernary { .. }
        | OperationKind::ReadTaskRegister { .. }
        | OperationKind::ReloadSegmentDescriptors { .. }
        | OperationKind::ReadSegmentSelector { .. }
        | OperationKind::ReadScalarApplication { .. }
        | OperationKind::EstablishNativeCodeLayout { .. }
        | OperationKind::MachineAddress { .. }
        | OperationKind::BorrowAt { .. }
        | OperationKind::UpgradeMutability { .. }
        | OperationKind::StorageAddress { .. }
        | OperationKind::StorageAlignment { .. }
        | OperationKind::FixedArrayLength { .. }
        | OperationKind::GlobalDescriptorTable { .. }
        | OperationKind::FxState { .. }
        | OperationKind::EstablishAccessReference { .. }
        | OperationKind::EstablishReference { .. }
        | OperationKind::ReleaseReference { .. }
        | OperationKind::EstablishScalarArray { .. }
        | OperationKind::EstablishActivationClaim { .. }
        | OperationKind::ReleaseActivationClaim { .. }
        | OperationKind::SplitActivationClaim { .. }
        | OperationKind::MergeActivationClaim { .. }
        | OperationKind::EstablishStructuralArray { .. }
        | OperationKind::EstablishZeroedStructural { .. }
        | OperationKind::EstablishStructuralLocal { .. }
        | OperationKind::EstablishPrimitiveLocal { .. }
        | OperationKind::PrimitiveScalarRead { .. }
        | OperationKind::StructuralByteSequenceFieldLength { .. }
        | OperationKind::StructuralByteSequenceFieldByteStore { .. }
        | OperationKind::WriteOnlyPrimitiveStore { .. }
        | OperationKind::ByteSequenceStore { .. }
        | OperationKind::StructuralByteSequenceFieldStore { .. }
        | OperationKind::StructuralByteViewFieldStore { .. }
        | OperationKind::StructuralScalarFieldStore { .. }
        | OperationKind::MoveStructuralField { .. }
        | OperationKind::StoreStructuralField { .. }
        | OperationKind::EstablishScalarCase { .. }
        | OperationKind::EstablishStructuralCase { .. }
        | OperationKind::StructuralCaseMembership { .. }
        | OperationKind::MoveStructuralValue { .. }
        | OperationKind::DecomposeStructuralValue { .. }
        | OperationKind::TransformContent { .. }
        | OperationKind::StructuralLeafCopy { .. }
        | OperationKind::StructuralCaseLeafCopy { .. }
        | OperationKind::EstablishByteSequenceConcatenation { .. }
        | OperationKind::EstablishByteSequenceLiteral { .. }
        | OperationKind::ByteSequenceLength { .. }
        | OperationKind::ByteSequencePredicate { .. }
        | OperationKind::ByteSequenceEqual { .. }
        | OperationKind::EstablishElementView { .. }
        | OperationKind::EstablishMutableElementView { .. }
        | OperationKind::ElementViewLength { .. }
        | OperationKind::EstablishTrivialAffineLocal { .. }
        | OperationKind::EstablishRecord { .. }
        | OperationKind::SelectMachine { .. }
        | OperationKind::CallMachine { .. }
        | OperationKind::Call { .. }
        | OperationKind::CallUnit { .. }
        | OperationKind::CallStructuralScalar { .. }
        | OperationKind::CallStructural { .. }
        | OperationKind::CallStructuralWithScalarArguments { .. }
        | OperationKind::BoundaryCall { .. }
        | OperationKind::PortWrite { .. }
        | OperationKind::RegisterAccess { .. }
        | OperationKind::IntegerConstant { .. }
        | OperationKind::BooleanConstant { .. }
        | OperationKind::IeeeFloatConstant { .. }
        | OperationKind::FloatResultPolicy { .. }
        | OperationKind::IeeeFloatCompare { .. }
        | OperationKind::ScalarRepresentationView { .. }
        | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
        | OperationKind::BooleanStructuralField { .. }
        | OperationKind::ScalarStructuralField { .. }
        | OperationKind::BooleanNot { .. }
        | OperationKind::BooleanEqual { .. }
        | OperationKind::IntegerEqual { .. }
        | OperationKind::IntegerLessThan { .. }
        | OperationKind::IntegerLessOrEqual { .. }
        | OperationKind::IntegerBitwiseNot { .. }
        | OperationKind::IntegerBitOp { .. }
        | OperationKind::IntegerWiden { .. }
        | OperationKind::IntegerBitwiseAnd { .. }
        | OperationKind::IntegerBitwiseOr { .. }
        | OperationKind::IntegerBitwiseXor { .. }
        | OperationKind::WrappingIntegerShiftLeft { .. }
        | OperationKind::WrappingIntegerShiftRight { .. }
        | OperationKind::WrappingIntegerAdd { .. }
        | OperationKind::SaturatingIntegerAdd { .. }
        | OperationKind::WrappingIntegerSubtract { .. }
        | OperationKind::SaturatingIntegerSubtract { .. }
        | OperationKind::WrappingIntegerMultiply { .. }
        | OperationKind::SaturatingIntegerMultiply { .. }
        | OperationKind::TrappingInteger { .. }
        | OperationKind::AtomicAccess { .. }
        | OperationKind::AtomicFence { .. } => None,
    }
}

#[inline]
fn path_has_wanted_runtime_index(
    path: &[terminal_psi::StructuralPathSegment],
    wanted: WantedObligations<'_>,
) -> bool {
    if path.is_empty() {
        return false;
    }
    path.iter().any(|segment| {
        segment
            .runtime_index()
            .is_some_and(|(_, obligation)| wanted.contains(obligation))
    })
}

/// Fast pre-filter before calling `visit_storage_uses_with_arguments`: checks
/// directly whether `kind` has ANY non-empty projection path containing a
/// `RuntimeIndex` obligation in `wanted`. Avoids closure dispatch on the ~99.5%
/// of operations whose paths are empty or contain no runtime indices.
#[inline]
fn operation_has_wanted_runtime_index(
    kind: &terminal_psi::OperationKind,
    wanted: WantedObligations<'_>,
) -> bool {
    use terminal_psi::OperationKind;
    let arg_has =
        |arg: &terminal_psi::StructuralArgument| path_has_wanted_runtime_index(&arg.path, wanted);
    let args_have = |args: &[terminal_psi::StructuralArgument]| args.iter().any(arg_has);
    let fields_have = |fields: &[terminal_psi::RecordFieldInitializer]| {
        fields.iter().any(|init| match &init.value {
            terminal_psi::RecordFieldValue::Structural(arg) => arg_has(arg),
            terminal_psi::RecordFieldValue::Scalar { .. }
            | terminal_psi::RecordFieldValue::PendingScalar { .. }
            | terminal_psi::RecordFieldValue::Uninitialized => false,
        })
    };
    let byte_op_has = |operand: &terminal_psi::machines::ByteSequenceOperand| {
        path_has_wanted_runtime_index(operand.storage_projection().path, wanted)
    };
    match kind {
        OperationKind::CpuSupports { .. }
        | OperationKind::ReadTaskRegister { .. }
        | OperationKind::ReadSegmentSelector { .. }
        | OperationKind::ReadScalarApplication { .. }
        | OperationKind::EstablishNativeCodeLayout { .. }
        | OperationKind::MachineAddress { .. }
        | OperationKind::EstablishActivationClaim { .. }
        | OperationKind::EstablishZeroedStructural { .. }
        | OperationKind::EstablishStructuralLocal { .. }
        | OperationKind::EstablishPrimitiveLocal { .. }
        | OperationKind::EstablishByteSequenceLiteral { .. }
        | OperationKind::EstablishTrivialAffineLocal { .. }
        | OperationKind::EstablishScalarCase { .. }
        | OperationKind::EstablishScalarArray { .. }
        | OperationKind::Call { .. }
        | OperationKind::PortWrite { .. }
        | OperationKind::RegisterAccess { .. }
        | OperationKind::IntegerConstant { .. }
        | OperationKind::BooleanConstant { .. }
        | OperationKind::IeeeFloatConstant { .. }
        | OperationKind::FloatResultPolicy { .. }
        | OperationKind::IeeeFloatCompare { .. }
        | OperationKind::ScalarRepresentationView { .. }
        | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
        | OperationKind::BooleanNot { .. }
        | OperationKind::BooleanEqual { .. }
        | OperationKind::IntegerEqual { .. }
        | OperationKind::IntegerLessThan { .. }
        | OperationKind::IntegerLessOrEqual { .. }
        | OperationKind::IntegerBitwiseNot { .. }
        | OperationKind::IntegerBitOp { .. }
        | OperationKind::IntegerWiden { .. }
        | OperationKind::IntegerExactCast { .. }
        | OperationKind::IntegerBitwiseAnd { .. }
        | OperationKind::IntegerBitwiseOr { .. }
        | OperationKind::IntegerBitwiseXor { .. }
        | OperationKind::ExactIntegerShiftLeft { .. }
        | OperationKind::ExactIntegerShiftRight { .. }
        | OperationKind::WrappingIntegerShiftLeft { .. }
        | OperationKind::WrappingIntegerShiftRight { .. }
        | OperationKind::ExactIntegerAdd { .. }
        | OperationKind::WrappingIntegerAdd { .. }
        | OperationKind::SaturatingIntegerAdd { .. }
        | OperationKind::ExactIntegerSubtract { .. }
        | OperationKind::WrappingIntegerSubtract { .. }
        | OperationKind::SaturatingIntegerSubtract { .. }
        | OperationKind::ExactIntegerMultiply { .. }
        | OperationKind::WrappingIntegerMultiply { .. }
        | OperationKind::SaturatingIntegerMultiply { .. }
        | OperationKind::ExactIntegerDivide { .. }
        | OperationKind::ExactIntegerRemainder { .. }
        | OperationKind::WrappingIntegerDivide { .. }
        | OperationKind::WrappingIntegerRemainder { .. }
        | OperationKind::SaturatingIntegerDivide { .. }
        | OperationKind::SaturatingIntegerRemainder { .. }
        | OperationKind::TrappingInteger { .. }
        | OperationKind::AtomicFence { .. }
        | OperationKind::BooleanStructuralField { .. }
        | OperationKind::ScalarStructuralField { .. }
        | OperationKind::StructuralCaseLeafCopy { .. }
        | OperationKind::SelectMachine { .. } => false,
        OperationKind::PrimitiveScalarRead { path, .. }
        | OperationKind::StructuralCaseMembership { path, .. }
        | OperationKind::StructuralLeafCopy { path, .. }
        | OperationKind::WriteOnlyPrimitiveStore { path, .. }
        | OperationKind::StructuralScalarFieldStore { path, .. }
        | OperationKind::MoveStructuralField { path, .. }
        | OperationKind::ReleaseReference { path, .. }
        | OperationKind::StructuralByteSequenceFieldLength { path, .. }
        | OperationKind::StructuralByteSequenceFieldByteStore { path, .. }
        | OperationKind::StructuralByteSequenceFieldRead { path, .. }
        | OperationKind::StructuralByteSequenceFieldStore { path, .. }
        | OperationKind::StructuralByteViewFieldStore { path, .. }
        | OperationKind::AtomicAccess { path, .. } => path_has_wanted_runtime_index(path, wanted),
        OperationKind::StoreStructuralField { path, value, .. } => {
            path_has_wanted_runtime_index(path, wanted) || arg_has(value)
        }
        OperationKind::ByteSequenceStore { .. } => true,
        OperationKind::ByteSequenceWrite { destination, .. } => arg_has(destination),
        OperationKind::EstablishByteSequenceConcatenation { left, right, .. }
        | OperationKind::ByteSequenceEqual { left, right } => {
            byte_op_has(left) || byte_op_has(right)
        }
        OperationKind::ByteSequencePredicate { operand, .. } => byte_op_has(operand),
        OperationKind::MoveStructuralValue { source }
        | OperationKind::DecomposeStructuralValue { subject: source }
        | OperationKind::StorageAddress { source }
        | OperationKind::StorageAlignment { source }
        | OperationKind::UpgradeMutability { source }
        | OperationKind::EstablishAccessReference { source, .. }
        | OperationKind::EstablishReference { source, .. }
        | OperationKind::ReleaseActivationClaim { source, .. }
        | OperationKind::SplitActivationClaim { source, .. }
        | OperationKind::GlobalDescriptorTable { source, .. }
        | OperationKind::FxState { source, .. }
        | OperationKind::FixedArrayLength { source }
        | OperationKind::ElementViewLength { source }
        | OperationKind::ByteSequenceLength { source }
        | OperationKind::ByteSequenceRead { source, .. }
        | OperationKind::ByteSequenceSubslice { source, .. }
        | OperationKind::ElementViewSubslice { source, .. }
        | OperationKind::ElementViewFixedArray { source, .. }
        | OperationKind::EstablishElementView { source, .. }
        | OperationKind::EstablishMutableElementView { source, .. }
        | OperationKind::PackedIntegerUnary { source, .. }
        | OperationKind::PackedFloatUnary { source, .. } => arg_has(source),
        OperationKind::ElementViewWrite {
            destination: descriptor,
            ..
        }
        | OperationKind::ElementViewRead {
            source: descriptor, ..
        } => arg_has(descriptor),
        OperationKind::PackedIntegerBinary { left, right, .. }
        | OperationKind::PackedFloatBinary { left, right, .. }
        | OperationKind::MergeActivationClaim {
            lower: left,
            upper: right,
            ..
        } => arg_has(left) || arg_has(right),
        OperationKind::PackedIntegerTernary { a, b, c, .. }
        | OperationKind::PackedFloatTernary { a, b, c, .. } => {
            arg_has(a) || arg_has(b) || arg_has(c)
        }
        OperationKind::ActivateTaskRegister {
            gdt,
            task_state,
            scratch,
            ..
        } => arg_has(gdt) || arg_has(task_state) || arg_has(scratch),
        OperationKind::ReloadSegmentDescriptors { gdt, scratch, .. } => {
            arg_has(gdt) || arg_has(scratch)
        }
        OperationKind::TransformContent {
            source, parents, ..
        } => arg_has(source) || args_have(parents),
        OperationKind::EstablishStructuralArray { elements, .. } => args_have(elements),
        OperationKind::EstablishRecord { fields }
        | OperationKind::EstablishStructuralCase { fields, .. } => fields_have(fields),
        OperationKind::CallMachine {
            structural_arguments,
            ..
        }
        | OperationKind::CallUnit {
            structural_arguments,
            ..
        }
        | OperationKind::CallStructuralScalar {
            structural_arguments,
            ..
        }
        | OperationKind::CallStructural {
            structural_arguments,
            ..
        }
        | OperationKind::CallStructuralWithScalarArguments {
            structural_arguments,
            ..
        }
        | OperationKind::BoundaryCall {
            structural_arguments,
            ..
        } => args_have(structural_arguments),
        OperationKind::BorrowAt { .. } => true,
    }
}

#[derive(Clone, Copy)]
pub(super) enum WantedObligations<'a> {
    All,
    Only(&'a [ObligationId]),
}

impl WantedObligations<'_> {
    #[inline]
    pub(super) fn contains(self, obligation: ObligationId) -> bool {
        match self {
            WantedObligations::All => true,
            WantedObligations::Only(ids) => match ids.len() {
                0 => false,
                1 => obligation == ids[0],
                2..=8 => {
                    let first = ids[0];
                    let last = ids[ids.len() - 1];
                    obligation >= first && obligation <= last && ids.contains(&obligation)
                }
                _ => {
                    let first = ids[0];
                    let last = ids[ids.len() - 1];
                    obligation >= first
                        && obligation <= last
                        && ids.binary_search(&obligation).is_ok()
                }
            },
        }
    }
}

impl<'module> MachineEvidenceGoals<'module> {
    pub(super) fn new(
        machine: &'module terminal_psi::TerminalMachine,
        module: &'module terminal_psi::TerminalModule,
        indexed_types: &std::sync::OnceLock<Vec<&'module terminal_psi::StructuralTypeDeclaration>>,
        wanted: WantedObligations<'_>,
    ) -> Self {
        let mut dense_value_buf = Vec::new();
        let mut dense_value_dirty = Vec::new();
        let mut dense_place_buf = Vec::new();
        let mut dense_place_dirty = Vec::new();
        let mut sorted_place_buf = Vec::new();
        let mut sites = Vec::new();
        let mut goals = Vec::new();
        let sites_strictly_unique = Self::populate_into(
            machine,
            module,
            indexed_types,
            &[],
            wanted,
            &mut dense_value_buf,
            &mut dense_value_dirty,
            &mut dense_place_buf,
            &mut dense_place_dirty,
            &mut sorted_place_buf,
            &mut sites,
            &mut goals,
        );
        Self {
            machine,
            sites_strictly_unique,
            sites,
            goals,
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn populate_into(
        machine: &'module terminal_psi::TerminalMachine,
        module: &'module terminal_psi::TerminalModule,
        indexed_types: &std::sync::OnceLock<Vec<&'module terminal_psi::StructuralTypeDeclaration>>,
        dense_types: &[DenseTypeSlot<'module>],
        wanted: WantedObligations<'_>,
        dense_value_buf: &mut Vec<Option<semantic_vocabulary::ScalarType>>,
        dense_value_dirty: &mut Vec<usize>,
        dense_place_buf: &mut Vec<DenseCarrierSlot>,
        dense_place_dirty: &mut Vec<usize>,
        sorted_place_buf: &mut Vec<(PlaceId, Option<StructuralTypeId>)>,
        sites: &mut Vec<ExecutionSite>,
        goals: &mut Vec<ExecutionEvidenceGoal>,
    ) -> bool {
        sites.clear();
        goals.clear();
        let structural_types = &module.types.structural_types;
        let structural_domains = &module.types.structural_domains;
        let mut value_types_built = false;
        let mut value_types_valid = false;
        let mut value_types_overflow: Option<terminal_semantics::SortedValueTypes> = None;
        let mut places_built = false;
        let mut places_use_dense = false;
        let mut prev_block_id: Option<semantic_vocabulary::BlockId> = None;
        let mut prev_op_id: Option<semantic_vocabulary::OperationId> = None;
        let mut sites_strictly_unique = true;
        for block in &machine.blocks {
            if let Some(prev) = prev_block_id
                && block.id <= prev
            {
                sites_strictly_unique = false;
            }
            prev_block_id = Some(block.id);
            for (position, operation) in block.operations.iter().enumerate() {
                if let Some(prev) = prev_op_id
                    && operation.id <= prev
                {
                    sites_strictly_unique = false;
                }
                prev_op_id = Some(operation.id);
                let site = ExecutionSite::Operation(operation.id);
                if let Some(safety_obligation) = operation_safety_obligation(&operation.kind)
                    && wanted.contains(safety_obligation)
                {
                    if !value_types_built {
                        value_types_built = true;
                        match populate_machine_value_types(
                            machine,
                            dense_value_buf,
                            dense_value_dirty,
                        ) {
                            Some(MachineValueTypes::Dense(_)) => {
                                value_types_valid = true;
                            }
                            Some(MachineValueTypes::Sorted(sorted)) => {
                                value_types_valid = true;
                                value_types_overflow = Some(sorted);
                            }
                            None => {}
                        }
                    }
                    if value_types_valid {
                        let goal_result = if let Some(sorted) = value_types_overflow.as_ref() {
                            terminal_semantics::operation_safety_goal(operation, sorted)
                        } else {
                            let dense_lookup = MachineValueTypes::Dense(dense_value_buf.as_slice());
                            terminal_semantics::operation_safety_goal(operation, &dense_lookup)
                        };
                        if let Ok(Some((obligation, proposition))) = goal_result {
                            goals.push(ExecutionEvidenceGoal {
                                site,
                                obligation,
                                proposition: Some(proposition),
                            });
                        }
                    }
                } else if let terminal_psi::OperationKind::EstablishReference {
                    source,
                    storage:
                        Some(terminal_psi::ReferenceStorageView {
                            window_end: Some((_, obligation)),
                            ..
                        }),
                } = &operation.kind
                {
                    if wanted.contains(*obligation) {
                        use terminal_semantics::ValueTypes;
                        if !value_types_built {
                            value_types_built = true;
                            match populate_machine_value_types(
                                machine,
                                dense_value_buf,
                                dense_value_dirty,
                            ) {
                                Some(MachineValueTypes::Dense(_)) => value_types_valid = true,
                                Some(MachineValueTypes::Sorted(sorted)) => {
                                    value_types_valid = true;
                                    value_types_overflow = Some(sorted);
                                }
                                None => {}
                            }
                        }
                        if !places_built {
                            places_built = true;
                            places_use_dense = matches!(
                                populate_machine_places(
                                    machine,
                                    dense_place_buf,
                                    dense_place_dirty,
                                    sorted_place_buf,
                                ),
                                MachineCarrierLookup::Dense(_)
                            );
                        }
                        let proposition = (|| {
                            let place_lookup = if places_use_dense {
                                MachineCarrierLookup::Dense(dense_place_buf.as_slice())
                            } else {
                                MachineCarrierLookup::Sorted(sorted_place_buf.as_slice())
                            };
                            let root = place_lookup.lookup(source.place)?;
                            if !value_types_valid {
                                return None;
                            }
                            let result = if let Some(sorted) = value_types_overflow.as_ref() {
                                terminal_semantics::reference_byte_window_goal(
                                    module,
                                    root,
                                    operation,
                                    |id| sorted.value_type(id),
                                )
                            } else {
                                let dense_lookup =
                                    MachineValueTypes::Dense(dense_value_buf.as_slice());
                                terminal_semantics::reference_byte_window_goal(
                                    module,
                                    root,
                                    operation,
                                    |id| dense_lookup.value_type(id),
                                )
                            };
                            result.ok().map(|(_, goal)| goal)
                        })();
                        goals.push(ExecutionEvidenceGoal {
                            site,
                            obligation: *obligation,
                            proposition,
                        });
                    }
                } else if let terminal_psi::OperationKind::EstablishElementView {
                    source,
                    element,
                    region:
                        region @ terminal_psi::ElementViewRegion::WholeRepresentation {
                            source_length,
                            obligation,
                        },
                    ..
                } = &operation.kind
                {
                    // A shared whole-representation view owns its converted-count
                    // goal, which needs the source collection's element layout and an
                    // authenticated u64 count measurement.
                    if wanted.contains(*obligation) {
                        if !value_types_built {
                            value_types_built = true;
                            match populate_machine_value_types(
                                machine,
                                dense_value_buf,
                                dense_value_dirty,
                            ) {
                                Some(MachineValueTypes::Dense(_)) => value_types_valid = true,
                                Some(MachineValueTypes::Sorted(sorted)) => {
                                    value_types_valid = true;
                                    value_types_overflow = Some(sorted);
                                }
                                None => {}
                            }
                        }
                        if !places_built {
                            places_built = true;
                            places_use_dense = matches!(
                                populate_machine_places(
                                    machine,
                                    dense_place_buf,
                                    dense_place_dirty,
                                    sorted_place_buf,
                                ),
                                MachineCarrierLookup::Dense(_)
                            );
                        }
                        let proposition = (|| {
                            use terminal_semantics::ValueTypes;
                            let count = semantic_vocabulary::ScalarType::Integer(
                                semantic_vocabulary::IntegerType::new(
                                    semantic_vocabulary::IntegerSign::Unsigned,
                                    64,
                                )
                                .ok()?,
                            );
                            if !value_types_valid {
                                return None;
                            }
                            let actual_len_type =
                                if let Some(sorted) = value_types_overflow.as_ref() {
                                    sorted.value_type(*source_length)
                                } else {
                                    MachineValueTypes::Dense(dense_value_buf.as_slice())
                                        .value_type(*source_length)
                                };
                            if actual_len_type != Some(count) {
                                return None;
                            }
                            let declarations = IndexedStructuralTypes {
                                rows: structural_types_by_id(structural_types, indexed_types),
                                dense: dense_types,
                            };
                            let result = operation.result.as_structural()?;
                            let result_type = declarations.unique_row(result.structural_type)?;
                            let element_type = declarations.unique_row(*element)?;
                            terminal_semantics::collection_backing(
                                [result_type, element_type].into_iter(),
                                result_type.id,
                                element_type.id,
                            )?;
                            let place_lookup = if places_use_dense {
                                MachineCarrierLookup::Dense(dense_place_buf.as_slice())
                            } else {
                                MachineCarrierLookup::Sorted(sorted_place_buf.as_slice())
                            };
                            let root = place_lookup.lookup(source.place)?;
                            let collection = terminal_semantics::runtime_structural_path_tip(
                                declarations,
                                root,
                                &source.path,
                            )?;
                            terminal_semantics::whole_representation_region_goal(
                                structural_types.iter(),
                                &collection.shape,
                                *element,
                                *region,
                                source.access,
                            )
                        })();
                        goals.push(ExecutionEvidenceGoal {
                            site,
                            obligation: *obligation,
                            proposition,
                        });
                    }
                } else if let terminal_psi::OperationKind::WriteOnlyPrimitiveStore {
                    destination,
                    path,
                    value,
                    range_obligation: Some(obligation),
                } = &operation.kind
                    && wanted.contains(*obligation)
                {
                    // A primitive store into a restricted scalar owes the receiving
                    // range, stated over the stored value exactly as the checker
                    // formed it from the destination's declared qualifications.
                    goals.push(ExecutionEvidenceGoal {
                        site,
                        obligation: *obligation,
                        proposition: primitive_store_range_goal(
                            machine,
                            structural_types,
                            structural_domains,
                            *destination,
                            path,
                            *value,
                        ),
                    });
                }
                if operation_has_wanted_runtime_index(&operation.kind, wanted) {
                    let preceding = &block.operations[..position];
                    operation.kind.visit_storage_uses_with_arguments(
                        |_| true,
                        |storage, _| match storage {
                            terminal_psi::StructuralStorageUse::Projection(projection) => {
                                if projection.path.iter().any(|segment| {
                                    segment
                                        .runtime_index()
                                        .is_some_and(|(_, obligation)| wanted.contains(obligation))
                                }) {
                                    Self::collect_projection_goals(
                                        machine,
                                        module,
                                        indexed_types,
                                        dense_types,
                                        &mut value_types_built,
                                        &mut value_types_valid,
                                        &mut value_types_overflow,
                                        dense_value_buf,
                                        dense_value_dirty,
                                        &mut places_built,
                                        &mut places_use_dense,
                                        dense_place_buf,
                                        dense_place_dirty,
                                        sorted_place_buf,
                                        goals,
                                        site,
                                        preceding,
                                        projection,
                                    );
                                }
                            }
                            terminal_psi::StructuralStorageUse::Element { descriptor, .. } => {
                                if descriptor.path.iter().any(|segment| {
                                    segment
                                        .runtime_index()
                                        .is_some_and(|(_, obligation)| wanted.contains(obligation))
                                }) {
                                    Self::collect_projection_goals(
                                        machine,
                                        module,
                                        indexed_types,
                                        dense_types,
                                        &mut value_types_built,
                                        &mut value_types_valid,
                                        &mut value_types_overflow,
                                        dense_value_buf,
                                        dense_value_dirty,
                                        &mut places_built,
                                        &mut places_use_dense,
                                        dense_place_buf,
                                        dense_place_dirty,
                                        sorted_place_buf,
                                        goals,
                                        site,
                                        preceding,
                                        descriptor,
                                    );
                                }
                            }
                            terminal_psi::StructuralStorageUse::Place(_)
                            | terminal_psi::StructuralStorageUse::Canonical { .. }
                            | terminal_psi::StructuralStorageUse::ObservedField { .. }
                            | terminal_psi::StructuralStorageUse::Type(_) => {}
                        },
                    );
                }
            }
            let site = ExecutionSite::Block(block.id);
            let preceding = block.operations.as_slice();
            for projection in block.terminator.storage_uses() {
                if projection.path.iter().any(|segment| {
                    segment
                        .runtime_index()
                        .is_some_and(|(_, obligation)| wanted.contains(obligation))
                }) {
                    Self::collect_projection_goals(
                        machine,
                        module,
                        indexed_types,
                        dense_types,
                        &mut value_types_built,
                        &mut value_types_valid,
                        &mut value_types_overflow,
                        dense_value_buf,
                        dense_value_dirty,
                        &mut places_built,
                        &mut places_use_dense,
                        dense_place_buf,
                        dense_place_dirty,
                        sorted_place_buf,
                        goals,
                        site,
                        preceding,
                        projection,
                    );
                }
            }
        }
        if !sites_strictly_unique {
            let site_count = machine.blocks.len()
                + machine
                    .blocks
                    .iter()
                    .map(|block| block.operations.len())
                    .sum::<usize>();
            sites.reserve(site_count);
            for block in &machine.blocks {
                sites.push(ExecutionSite::Block(block.id));
                sites.extend(
                    block
                        .operations
                        .iter()
                        .map(|operation| ExecutionSite::Operation(operation.id)),
                );
            }
            if sites.len() > 1 && !sites.is_sorted() {
                sites.sort_unstable();
            }
        }
        if goals.len() > 1 && !goals.is_sorted_by_key(|row| row.obligation) {
            goals.sort_unstable_by_key(|row| row.obligation);
        }
        sites_strictly_unique
    }

    #[allow(clippy::too_many_arguments)]
    fn collect_projection_goals(
        machine: &'module terminal_psi::TerminalMachine,
        module: &'module terminal_psi::TerminalModule,
        indexed_types: &std::sync::OnceLock<Vec<&'module terminal_psi::StructuralTypeDeclaration>>,
        dense_types: &[DenseTypeSlot<'module>],
        value_types_built: &mut bool,
        value_types_valid: &mut bool,
        value_types_overflow: &mut Option<terminal_semantics::SortedValueTypes>,
        dense_value_buf: &mut Vec<Option<semantic_vocabulary::ScalarType>>,
        dense_value_dirty: &mut Vec<usize>,
        places_built: &mut bool,
        places_use_dense: &mut bool,
        dense_place_buf: &mut Vec<DenseCarrierSlot>,
        dense_place_dirty: &mut Vec<usize>,
        sorted_place_buf: &mut Vec<(PlaceId, Option<StructuralTypeId>)>,
        goals: &mut Vec<ExecutionEvidenceGoal>,
        site: ExecutionSite,
        preceding: &[terminal_psi::Operation],
        projection: terminal_psi::OperationProjection<'_>,
    ) {
        let structural_types = &module.types.structural_types;
        let indices = projection
            .path
            .iter()
            .filter_map(terminal_psi::StructuralPathSegment::runtime_index);
        let first = goals.len();
        if !*places_built {
            *places_built = true;
            *places_use_dense = matches!(
                populate_machine_places(
                    machine,
                    dense_place_buf,
                    dense_place_dirty,
                    sorted_place_buf,
                ),
                MachineCarrierLookup::Dense(_)
            );
        }
        let place_lookup = if *places_use_dense {
            MachineCarrierLookup::Dense(dense_place_buf.as_slice())
        } else {
            MachineCarrierLookup::Sorted(sorted_place_buf.as_slice())
        };
        let root = place_lookup.lookup(projection.root);
        if !*value_types_built {
            *value_types_built = true;
            match populate_machine_value_types(machine, dense_value_buf, dense_value_dirty) {
                Some(MachineValueTypes::Dense(_)) => *value_types_valid = true,
                Some(MachineValueTypes::Sorted(sorted)) => {
                    *value_types_valid = true;
                    *value_types_overflow = Some(sorted);
                }
                None => {}
            }
        }
        let valid = if let Some(root) = root
            && *value_types_valid
        {
            let declarations = IndexedStructuralTypes {
                rows: structural_types_by_id(structural_types, indexed_types),
                dense: dense_types,
            };
            fn visit_with_types<'m, V: terminal_semantics::ValueTypes>(
                declarations: IndexedStructuralTypes<'m>,
                module: &terminal_psi::TerminalModule,
                root: StructuralTypeId,
                projection: terminal_psi::OperationProjection<'_>,
                types: &V,
                preceding: &[terminal_psi::Operation],
                site: ExecutionSite,
                goals: &mut Vec<ExecutionEvidenceGoal>,
            ) -> bool {
                let scalar_applications = &module.scalars.scalar_applications;
                terminal_semantics::visit_runtime_index_goals(
                    declarations,
                    |id| declarations.unique_row(id),
                    root,
                    projection.path,
                    types,
                    |application| {
                        scalar_applications
                            .declaration(application)
                            .and_then(|declaration| declaration.scalar_type())
                    },
                    |prefix| {
                        terminal_semantics::preceding_collection_length(
                            preceding,
                            projection.root,
                            prefix,
                            terminal_semantics::runtime_structural_field(
                                declarations,
                                root,
                                prefix,
                            )
                            .map(|field| field.id),
                        )
                    },
                    |obligation, proposition| {
                        goals.push(ExecutionEvidenceGoal {
                            site,
                            obligation,
                            proposition: Some(proposition),
                        })
                    },
                )
                .is_ok()
            }
            if let Some(sorted) = value_types_overflow.as_ref() {
                visit_with_types(
                    declarations,
                    module,
                    root,
                    projection,
                    sorted,
                    preceding,
                    site,
                    goals,
                )
            } else {
                let dense_lookup = MachineValueTypes::Dense(dense_value_buf.as_slice());
                visit_with_types(
                    declarations,
                    module,
                    root,
                    projection,
                    &dense_lookup,
                    preceding,
                    site,
                    goals,
                )
            }
        } else {
            false
        };
        if !valid {
            // A malformed path cannot corroborate a seal or disappear
            // as a competing owner of the same obligation.
            goals.truncate(first);
            goals.extend(indices.map(|(_, obligation)| ExecutionEvidenceGoal {
                site,
                obligation,
                proposition: None,
            }));
        }
    }

    pub(super) fn names_one_site(&self, site: ExecutionSite) -> bool {
        self.sites_strictly_unique || unique_by_id(&self.sites, site, |site| *site).is_some()
    }

    pub(super) fn obligation(&self, obligation: ObligationId) -> Option<&ExecutionEvidenceGoal> {
        unique_by_id(&self.goals, obligation, |row| row.obligation)
    }
}
