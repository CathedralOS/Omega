// Collects every structural `PlaceId` accessed by an `AbstractOperation` and its attached cleanup rosters.

use abstract_operations::AbstractOperation as O;

use semantic_vocabulary::PlaceId;

pub(crate) fn operation_place_accesses(operation: &O) -> Vec<PlaceId> {
    match operation {
        O::DecomposeStructuralValue { subject, .. } => vec![subject.place],
        O::ActivateTaskRegister {
            gdt,
            task_state,
            scratch,
            ..
        } => vec![gdt.place, task_state.place, scratch.place],
        O::ReloadSegmentDescriptors { gdt, scratch, .. } => {
            vec![gdt.place, scratch.place]
        }
        O::ReadTaskRegister { .. } | O::ReadSegmentSelector { .. } => vec![],
        O::GlobalDescriptorTable { source, .. } | O::FxState { source, .. } => vec![source.place],
        O::AtomicEvent { event, .. } => event.place().into_iter().collect(),
        O::EstablishByteSequenceConcatenation { left, right, .. } => {
            vec![left.source(), right.source()]
        }
        O::EstablishStructuralArray { elements, .. } => {
            elements.iter().map(|argument| argument.place).collect()
        }
        abstract_operations::establish_case_or_record_fields_pattern!(fields) => fields
            .iter()
            .filter_map(|initializer| match &initializer.value {
                terminal_psi::RecordFieldValue::Structural(argument) => Some(argument.place),
                terminal_psi::RecordFieldValue::Uninitialized
                | terminal_psi::RecordFieldValue::Scalar { .. }
                | terminal_psi::RecordFieldValue::PendingScalar { .. } => None,
            })
            .collect(),
        O::Jump {
            structural_bindings,
            ..
        } => structural_bindings
            .iter()
            .map(|binding| binding.argument.place)
            .collect(),
        O::Conditional {
            when_true,
            when_false,
            ..
        } => when_true
            .structural_bindings
            .iter()
            .chain(&when_false.structural_bindings)
            .map(|binding| binding.argument.place)
            .collect(),
        O::PrimitiveLocalStore { destination, .. } => vec![*destination],
        O::WriteOnlyPrimitiveStore { destination, .. } => vec![destination.place()],
        O::StructuralScalarFieldStore { destination, .. } => vec![destination.place()],
        abstract_operations::boundary_or_structural_call_pair_pattern!(
            structural_arguments,
            ..
        ) => structural_arguments
            .iter()
            .map(|argument| argument.place)
            .collect(),
        abstract_operations::byte_sequence_store_pair_pattern!(destination, source, ..)
        | O::StructuralByteViewFieldStore {
            destination,
            source,
            ..
        } => vec![*destination, *source],
        O::MoveStructuralField { source, .. } => vec![source.place()],
        O::StoreStructuralField {
            destination, value, ..
        } => vec![destination.place(), value.place],
        O::PackedIntegerUnary { source, .. } | O::PackedFloatUnary { source, .. } => {
            vec![source.place]
        }
        O::PackedIntegerBinary { left, right, .. } | O::PackedFloatBinary { left, right, .. } => {
            vec![left.place, right.place]
        }
        O::PackedIntegerTernary { a, b, c, .. } | O::PackedFloatTernary { a, b, c, .. } => {
            vec![a.place, b.place, c.place]
        }
        O::StructuralLeafCopy { source, .. } => vec![*source],
        O::ReleaseActivationClaim { source, .. }
        | O::SplitActivationClaim { source, .. }
        | O::MoveStructuralValue { source, .. } => {
            vec![source.place]
        }
        O::MergeActivationClaim { lower, upper, .. } => vec![lower.place, upper.place],
        O::ByteSequencePredicate { operand, .. } => vec![operand.source()],
        O::ByteSequenceEqual { left, right, .. } => vec![left.source(), right.source()],
        O::InvokeNoNormal {
            structural_arguments,
            ..
        }
        | O::ExternalCompletion {
            structural_arguments,
            ..
        } => structural_arguments
            .iter()
            .map(|argument| argument.place)
            .collect(),
        O::TransformContent {
            source, parents, ..
        } => std::iter::once(source.place)
            .chain(parents.iter().map(|parent| parent.place))
            .collect(),
        O::EstablishReference { source, .. }
        | O::UpgradeMutability { source, .. }
        | O::EstablishAccessReference { source, .. }
        | O::ByteSequenceSubslice { source, .. }
        | O::ByteSequenceLength { source, .. }
        | O::ByteSequenceRead { source, .. }
        | O::EstablishElementView { source, .. }
        | O::ElementViewLength { source, .. }
        | O::ElementViewRead { source, .. }
        | O::ElementViewSubslice { source, .. }
        | O::ElementViewFixedArray { source, .. } => {
            vec![source.place]
        }
        O::ElementViewWrite { destination, .. } | O::ByteSequenceWrite { destination, .. } => {
            vec![destination.place]
        }
        O::ReleaseReference { source, .. }
        | O::RegisterAccess {
            event: terminal_psi::RegisterAccessEvent::PrefetchRead { source, .. },
            ..
        } => vec![*source],
        abstract_operations::primitive_storage_observation_pattern!(source, ..)
        | O::StructuralByteSequenceFieldByteStore {
            destination: source,
            ..
        }
        | abstract_operations::byte_len_or_field_read_pattern!(source, ..)
        | O::StructuralScalarFieldRead { source, .. }
        | O::ReturnStructural { source, .. } => {
            vec![*source]
        }
        O::StructuralCase { source, cases, .. } => std::iter::once(*source)
            .chain(
                cases
                    .iter()
                    .flat_map(|case| &case.structural_bindings)
                    .map(|binding| binding.argument.place),
            )
            .collect(),
        O::EstablishActivationClaim { .. }
        | O::EstablishNativeCodeLayout { .. }
        | O::EstablishScalarArray { .. }
        | O::EstablishPrimitiveLocal { .. }
        | O::EstablishByteSequenceLiteral { .. }
        | O::EstablishTrivialAffineLocal { .. }
        | O::EstablishZeroedStructural { .. }
        | O::EstablishStructuralLocal { .. }
        | O::SelectMachine { .. }
        | O::MachineAddress { .. }
        | O::PortWrite { .. }
        | O::RegisterAccess { .. }
        | O::Call { .. }
        | O::IntegerConstant { .. }
        | O::IeeeFloatConstant { .. }
        | O::FloatResultPolicy { .. }
        | O::NearestIeeeFloatFusedMultiplyAdd { .. }
        | O::IeeeFloatCompare { .. }
        | O::BooleanConstant { .. }
        | O::BooleanNot { .. }
        | O::BooleanEqual { .. }
        | O::IntegerEqual { .. }
        | O::IntegerLessThan { .. }
        | O::IntegerLessOrEqual { .. }
        | O::BorrowAt { .. }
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
        | O::Return { .. }
        | O::ReturnUnit { .. }
        | O::EliminateEmpty { .. }
        | O::Crash { .. }
        | O::PrivilegeExit {
            restored_registers: None,
            ..
        } => Vec::new(),
        O::PrivilegeExit {
            restored_registers: Some(source),
            ..
        } => vec![source.place],
    }
}

// Includes both direct operation place accesses and places named by edge cleanup rosters.
pub(crate) fn operation_place_inputs(operation: &O) -> Vec<PlaceId> {
    let mut inputs = operation_place_accesses(operation);
    for (_, actions) in operation.cleanup_rosters() {
        inputs.extend(actions.iter().map(|action| action.place()));
    }
    inputs
}

#[cfg(test)]
mod tests;
