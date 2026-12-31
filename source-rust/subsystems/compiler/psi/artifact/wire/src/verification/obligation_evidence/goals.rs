use semantic_vocabulary::{ObligationId, PlaceId, Proposition, StructuralTypeId};
use terminal_psi::ExecutionSite;

use super::type_lookup::{
    EpochCarrierSlot, EpochValueSlot, IndexedStructuralTypes, MachineCarrierLookup,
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
        | OperationKind::AtomicFence { .. }
        | OperationKind::ScalarSelect { .. }
        | OperationKind::ScalarClassify { .. }
        | OperationKind::ScalarDeclassify { .. }
        | OperationKind::ReclassifyStorage { .. } => None,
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
        | OperationKind::ScalarSelect { .. }
        | OperationKind::ScalarClassify { .. }
        | OperationKind::ScalarDeclassify { .. }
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
        | OperationKind::ReclassifyStorage { source }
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
            WantedObligations::Only(ids) => crate::sorted_lookup::contains_sorted(ids, &obligation),
        }
    }
}

#[derive(Clone, Copy)]
pub(super) struct GoalTarget<'a, 'module> {
    pub(super) machine: &'module terminal_psi::TerminalMachine,
    pub(super) body: Option<(
        &'module terminal_psi::machines::body_slab::WaveBodySlab,
        terminal_psi::machines::body_slab::MachineBodySpan,
    )>,
    pub(super) module: &'module terminal_psi::TerminalModule,
    pub(super) declarations: IndexedStructuralTypes<'a>,
    pub(super) wanted: WantedObligations<'a>,
    pub(super) lookup_epoch: u32,
}

#[derive(Clone, Copy)]
struct ProjectionSite<'a> {
    site: ExecutionSite,
    preceding: &'a [terminal_psi::Operation],
    projection: terminal_psi::OperationProjection<'a>,
}

#[derive(Default)]
struct LazyGoalLookups {
    value_types_built: bool,
    value_types_valid: bool,
    value_types_overflow: Option<terminal_semantics::SortedValueTypes>,
    places_built: bool,
    places_use_dense: bool,
}

impl LazyGoalLookups {
    fn ensure_value_types(
        &mut self,
        machine: &terminal_psi::TerminalMachine,
        body: Option<(
            &terminal_psi::machines::body_slab::WaveBodySlab,
            terminal_psi::machines::body_slab::MachineBodySpan,
        )>,
        epoch: u32,
        dense_value_buf: &mut Vec<EpochValueSlot>,
    ) -> bool {
        if !self.value_types_built {
            self.value_types_built = true;
            match populate_machine_value_types(machine, body, epoch, dense_value_buf) {
                Some(MachineValueTypes::Dense { .. }) => self.value_types_valid = true,
                Some(MachineValueTypes::Sorted(sorted)) => {
                    self.value_types_valid = true;
                    self.value_types_overflow = Some(sorted);
                }
                None => {}
            }
        }
        self.value_types_valid
    }

    fn ensure_places<'a>(
        &mut self,
        machine: &terminal_psi::TerminalMachine,
        body: Option<(
            &terminal_psi::machines::body_slab::WaveBodySlab,
            terminal_psi::machines::body_slab::MachineBodySpan,
        )>,
        epoch: u32,
        dense_place_buf: &'a mut Vec<EpochCarrierSlot>,
        sorted_place_buf: &'a mut Vec<(PlaceId, Option<StructuralTypeId>)>,
    ) -> MachineCarrierLookup<'a> {
        if !self.places_built {
            self.places_built = true;
            self.places_use_dense = matches!(
                populate_machine_places(machine, body, epoch, dense_place_buf, sorted_place_buf),
                MachineCarrierLookup::Dense { .. }
            );
        }
        if self.places_use_dense {
            MachineCarrierLookup::Dense {
                epoch,
                slots: dense_place_buf.as_slice(),
            }
        } else {
            MachineCarrierLookup::Sorted(sorted_place_buf.as_slice())
        }
    }

    fn value_type(
        &self,
        epoch: u32,
        dense_value_buf: &[EpochValueSlot],
        value: semantic_vocabulary::ValueId,
    ) -> Option<semantic_vocabulary::ScalarType> {
        use terminal_semantics::ValueTypes;
        if let Some(sorted) = self.value_types_overflow.as_ref() {
            sorted.value_type(value)
        } else {
            MachineValueTypes::Dense {
                epoch,
                slots: dense_value_buf,
            }
            .value_type(value)
        }
    }

    fn collect_projection_goals(
        &mut self,
        target: GoalTarget<'_, '_>,
        dense_value_buf: &mut Vec<EpochValueSlot>,
        dense_place_buf: &mut Vec<EpochCarrierSlot>,
        sorted_place_buf: &mut Vec<(PlaceId, Option<StructuralTypeId>)>,
        goals: &mut Vec<ExecutionEvidenceGoal>,
        projection_site: ProjectionSite<'_>,
    ) {
        let indices = projection_site
            .projection
            .path
            .iter()
            .filter_map(terminal_psi::StructuralPathSegment::runtime_index);
        let first = goals.len();
        let place_lookup = self.ensure_places(
            target.machine,
            target.body,
            target.lookup_epoch,
            dense_place_buf,
            sorted_place_buf,
        );
        let root = place_lookup.lookup(projection_site.projection.root);
        let value_types_valid = self.ensure_value_types(
            target.machine,
            target.body,
            target.lookup_epoch,
            dense_value_buf,
        );
        let valid = if let Some(root) = root
            && value_types_valid
        {
            fn visit_with_types<'m, V: terminal_semantics::ValueTypes>(
                target: GoalTarget<'m, '_>,
                root: StructuralTypeId,
                projection_site: ProjectionSite<'_>,
                types: &V,
                goals: &mut Vec<ExecutionEvidenceGoal>,
            ) -> bool {
                let declarations = target.declarations;
                let scalar_applications = &target.module.scalars.scalar_applications;
                terminal_semantics::visit_runtime_index_goals(
                    declarations,
                    |id| declarations.unique_row(id),
                    root,
                    projection_site.projection.path,
                    types,
                    |application| {
                        scalar_applications
                            .declaration(application)
                            .and_then(|declaration| declaration.scalar_type())
                    },
                    |prefix| {
                        terminal_semantics::preceding_collection_length(
                            projection_site.preceding,
                            projection_site.projection.root,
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
                            site: projection_site.site,
                            obligation,
                            proposition: Some(proposition),
                        })
                    },
                )
                .is_ok()
            }
            if let Some(sorted) = self.value_types_overflow.as_ref() {
                visit_with_types(target, root, projection_site, sorted, goals)
            } else {
                let dense_lookup = MachineValueTypes::Dense {
                    epoch: target.lookup_epoch,
                    slots: dense_value_buf.as_slice(),
                };
                visit_with_types(target, root, projection_site, &dense_lookup, goals)
            }
        } else {
            false
        };
        if !valid {
            // A malformed path cannot corroborate a seal or disappear
            // as a competing owner of the same obligation.
            goals.truncate(first);
            goals.extend(indices.map(|(_, obligation)| ExecutionEvidenceGoal {
                site: projection_site.site,
                obligation,
                proposition: None,
            }));
        }
    }
}

impl<'module> MachineEvidenceGoals<'module> {
    #[cfg(test)]
    pub(super) fn new(
        machine: &'module terminal_psi::TerminalMachine,
        module: &'module terminal_psi::TerminalModule,
        indexed_types: &std::sync::OnceLock<Vec<&'module terminal_psi::StructuralTypeDeclaration>>,
        wanted: WantedObligations<'_>,
    ) -> Self {
        Self::new_with_body(machine, None, module, indexed_types, wanted)
    }

    pub(super) fn new_with_body(
        machine: &'module terminal_psi::TerminalMachine,
        body: Option<(
            &'module terminal_psi::machines::body_slab::WaveBodySlab,
            terminal_psi::machines::body_slab::MachineBodySpan,
        )>,
        module: &'module terminal_psi::TerminalModule,
        indexed_types: &std::sync::OnceLock<Vec<&'module terminal_psi::StructuralTypeDeclaration>>,
        wanted: WantedObligations<'_>,
    ) -> Self {
        let mut dense_value_buf = Vec::new();
        let mut dense_place_buf = Vec::new();
        let mut sorted_place_buf = Vec::new();
        let mut sites = Vec::new();
        let mut goals = Vec::new();
        let declarations = IndexedStructuralTypes {
            rows: structural_types_by_id(&module.types.structural_types, indexed_types),
            dense: &[],
        };
        let sites_strictly_unique = Self::populate_into(
            GoalTarget {
                machine,
                body,
                module,
                declarations,
                wanted,
                lookup_epoch: 1,
            },
            &mut dense_value_buf,
            &mut dense_place_buf,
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
    fn inspect_operation(
        target: GoalTarget<'_, 'module>,
        operation: &terminal_psi::Operation,
        preceding: &[terminal_psi::Operation],
        prev_op_id: &mut Option<semantic_vocabulary::OperationId>,
        sites_strictly_unique: &mut bool,
        lookups: &mut LazyGoalLookups,
        dense_value_buf: &mut Vec<EpochValueSlot>,
        dense_place_buf: &mut Vec<EpochCarrierSlot>,
        sorted_place_buf: &mut Vec<(PlaceId, Option<StructuralTypeId>)>,
        goals: &mut Vec<ExecutionEvidenceGoal>,
    ) {
        let machine = target.machine;
        let body = target.body;
        let module = target.module;
        let wanted = target.wanted;
        let epoch = target.lookup_epoch;
        let structural_types = &module.types.structural_types;
        let structural_domains = &module.types.structural_domains;
        if let Some(prev) = *prev_op_id
            && operation.id <= prev
        {
            *sites_strictly_unique = false;
        }
        *prev_op_id = Some(operation.id);
        let site = ExecutionSite::Operation(operation.id);
        if let Some(safety_obligation) = operation_safety_obligation(&operation.kind)
            && wanted.contains(safety_obligation)
        {
            if lookups.ensure_value_types(machine, body, epoch, dense_value_buf) {
                let goal_result = if let Some(sorted) = lookups.value_types_overflow.as_ref() {
                    terminal_semantics::operation_safety_goal(operation, sorted)
                } else {
                    let dense_lookup = MachineValueTypes::Dense {
                        epoch,
                        slots: dense_value_buf.as_slice(),
                    };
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
                let value_types_valid =
                    lookups.ensure_value_types(machine, body, epoch, dense_value_buf);
                let place_lookup =
                    lookups.ensure_places(machine, body, epoch, dense_place_buf, sorted_place_buf);
                let proposition = (|| {
                    let root = place_lookup.lookup(source.place)?;
                    if !value_types_valid {
                        return None;
                    }
                    let result = terminal_semantics::reference_byte_window_goal(
                        module,
                        root,
                        operation,
                        |id| lookups.value_type(epoch, dense_value_buf.as_slice(), id),
                    );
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
                let value_types_valid =
                    lookups.ensure_value_types(machine, body, epoch, dense_value_buf);
                let place_lookup =
                    lookups.ensure_places(machine, body, epoch, dense_place_buf, sorted_place_buf);
                let proposition = (|| {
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
                        lookups.value_type(epoch, dense_value_buf.as_slice(), *source_length);
                    if actual_len_type != Some(count) {
                        return None;
                    }
                    let declarations = target.declarations;
                    let result = operation.result.as_structural()?;
                    let result_type = declarations.unique_row(result.structural_type)?;
                    let element_type = declarations.unique_row(*element)?;
                    terminal_semantics::collection_backing(
                        [result_type, element_type].into_iter(),
                        result_type.id,
                        element_type.id,
                    )?;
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
            operation.kind.visit_storage_uses_with_arguments(
                |_| true,
                |storage, _| match storage {
                    terminal_psi::StructuralStorageUse::Projection(projection)
                    | terminal_psi::StructuralStorageUse::Element {
                        descriptor: projection,
                        ..
                    } => {
                        if projection.path.iter().any(|segment| {
                            segment
                                .runtime_index()
                                .is_some_and(|(_, obligation)| wanted.contains(obligation))
                        }) {
                            lookups.collect_projection_goals(
                                target,
                                dense_value_buf,
                                dense_place_buf,
                                sorted_place_buf,
                                goals,
                                ProjectionSite {
                                    site,
                                    preceding,
                                    projection,
                                },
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

    pub(super) fn populate_into(
        target: GoalTarget<'_, 'module>,
        dense_value_buf: &mut Vec<EpochValueSlot>,
        dense_place_buf: &mut Vec<EpochCarrierSlot>,
        sorted_place_buf: &mut Vec<(PlaceId, Option<StructuralTypeId>)>,
        sites: &mut Vec<ExecutionSite>,
        goals: &mut Vec<ExecutionEvidenceGoal>,
    ) -> bool {
        sites.clear();
        goals.clear();
        let machine = target.machine;
        let body = target.body;
        let wanted = target.wanted;
        let mut lookups = LazyGoalLookups::default();
        let mut prev_block_id: Option<semantic_vocabulary::BlockId> = None;
        let mut prev_op_id: Option<semantic_vocabulary::OperationId> = None;
        let mut sites_strictly_unique = true;
        if let Some((slab, span)) = body {
            let mut decoded_ops = Vec::new();
            for (position, row) in slab.blocks(span).iter().enumerate() {
                let block_id = slab.block_fields(span, position).id;
                if let Some(prev) = prev_block_id
                    && block_id <= prev
                {
                    sites_strictly_unique = false;
                }
                prev_block_id = Some(block_id);
                decoded_ops.clear();
                for op in slab.block_ops(row) {
                    let operation = op.decode_operation(slab);
                    Self::inspect_operation(
                        target,
                        &operation,
                        &decoded_ops,
                        &mut prev_op_id,
                        &mut sites_strictly_unique,
                        &mut lookups,
                        dense_value_buf,
                        dense_place_buf,
                        sorted_place_buf,
                        goals,
                    );
                    decoded_ops.push(operation);
                }
                let site = ExecutionSite::Block(block_id);
                let terminator = slab.terminator(row).decode_terminator(slab);
                for projection in terminator.storage_uses() {
                    if projection.path.iter().any(|segment| {
                        segment
                            .runtime_index()
                            .is_some_and(|(_, obligation)| wanted.contains(obligation))
                    }) {
                        lookups.collect_projection_goals(
                            target,
                            dense_value_buf,
                            dense_place_buf,
                            sorted_place_buf,
                            goals,
                            ProjectionSite {
                                site,
                                preceding: &decoded_ops,
                                projection,
                            },
                        );
                    }
                }
            }
        } else {
            for block in &machine.blocks {
                if let Some(prev) = prev_block_id
                    && block.id <= prev
                {
                    sites_strictly_unique = false;
                }
                prev_block_id = Some(block.id);
                for (position, operation) in block.operations.iter().enumerate() {
                    Self::inspect_operation(
                        target,
                        operation,
                        &block.operations[..position],
                        &mut prev_op_id,
                        &mut sites_strictly_unique,
                        &mut lookups,
                        dense_value_buf,
                        dense_place_buf,
                        sorted_place_buf,
                        goals,
                    );
                }
                let site = ExecutionSite::Block(block.id);
                let preceding = block.operations.as_slice();
                for projection in block.terminator.storage_uses() {
                    if projection.path.iter().any(|segment| {
                        segment
                            .runtime_index()
                            .is_some_and(|(_, obligation)| wanted.contains(obligation))
                    }) {
                        lookups.collect_projection_goals(
                            target,
                            dense_value_buf,
                            dense_place_buf,
                            sorted_place_buf,
                            goals,
                            ProjectionSite {
                                site,
                                preceding,
                                projection,
                            },
                        );
                    }
                }
            }
        }
        if !sites_strictly_unique {
            if let Some((slab, span)) = body {
                sites.reserve(span.blocks_len as usize + span.ops_len as usize);
                for (position, row) in slab.blocks(span).iter().enumerate() {
                    sites.push(ExecutionSite::Block(slab.block_fields(span, position).id));
                    sites.extend(
                        slab.block_ops(row)
                            .iter()
                            .map(|operation| ExecutionSite::Operation(operation.header(slab).id)),
                    );
                }
            } else {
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

    pub(super) fn names_one_site(&self, site: ExecutionSite) -> bool {
        self.sites_strictly_unique || unique_by_id(&self.sites, site, |site| *site).is_some()
    }

    pub(super) fn obligation(&self, obligation: ObligationId) -> Option<&ExecutionEvidenceGoal> {
        unique_by_id(&self.goals, obligation, |row| row.obligation)
    }
}
