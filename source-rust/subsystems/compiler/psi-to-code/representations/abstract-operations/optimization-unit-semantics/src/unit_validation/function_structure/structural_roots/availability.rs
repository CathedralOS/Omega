// Collects every structural `PlaceId` accessed by an `AbstractOperation` and its attached cleanup rosters.

use abstract_operations::AbstractOperation as O;

use semantic_vocabulary::PlaceId;

pub(crate) fn visit_operation_place_accesses(operation: &O, mut visit: impl FnMut(PlaceId)) {
    match operation {
        O::DecomposeStructuralValue { subject, .. } => visit(subject.place),
        O::ActivateTaskRegister {
            gdt,
            task_state,
            scratch,
            ..
        } => {
            visit(gdt.place);
            visit(task_state.place);
            visit(scratch.place);
        }
        O::ReloadSegmentDescriptors { gdt, scratch, .. } => {
            visit(gdt.place);
            visit(scratch.place);
        }
        O::ReadTaskRegister { .. } | O::ReadSegmentSelector { .. } => {}
        O::GlobalDescriptorTable { source, .. } | O::FxState { source, .. } => {
            visit(source.place);
        }
        O::AtomicEvent { event, .. } => {
            if let Some(place) = event.place() {
                visit(place);
            }
        }
        O::EstablishByteSequenceConcatenation { left, right, .. } => {
            visit(left.source());
            visit(right.source());
        }
        O::EstablishStructuralArray { elements, .. } => {
            for argument in elements {
                visit(argument.place);
            }
        }
        abstract_operations::establish_case_or_record_fields_pattern!(fields) => {
            for initializer in fields {
                match &initializer.value {
                    terminal_psi::RecordFieldValue::Structural(argument) => visit(argument.place),
                    terminal_psi::RecordFieldValue::Uninitialized
                    | terminal_psi::RecordFieldValue::Scalar { .. }
                    | terminal_psi::RecordFieldValue::PendingScalar { .. } => {}
                }
            }
        }
        O::Jump {
            structural_bindings,
            ..
        } => {
            for binding in structural_bindings {
                visit(binding.argument.place);
            }
        }
        O::Conditional {
            when_true,
            when_false,
            ..
        } => {
            for binding in &when_true.structural_bindings {
                visit(binding.argument.place);
            }
            for binding in &when_false.structural_bindings {
                visit(binding.argument.place);
            }
        }
        O::PrimitiveLocalStore { destination, .. } => visit(*destination),
        O::WriteOnlyPrimitiveStore { destination, .. } => visit(destination.place()),
        O::StructuralScalarFieldStore { destination, .. } => visit(destination.place()),
        abstract_operations::boundary_or_structural_call_pair_pattern!(
            structural_arguments,
            ..
        ) => {
            for argument in structural_arguments {
                visit(argument.place);
            }
        }
        abstract_operations::byte_sequence_store_pair_pattern!(destination, source, ..)
        | O::StructuralByteViewFieldStore {
            destination,
            source,
            ..
        } => {
            visit(*destination);
            visit(*source);
        }
        O::MoveStructuralField { source, .. } => visit(source.place()),
        O::StoreStructuralField {
            destination, value, ..
        } => {
            visit(destination.place());
            visit(value.place);
        }
        O::PackedIntegerUnary { source, .. } | O::PackedFloatUnary { source, .. } => {
            visit(source.place);
        }
        O::PackedIntegerBinary { left, right, .. } | O::PackedFloatBinary { left, right, .. } => {
            visit(left.place);
            visit(right.place);
        }
        O::PackedIntegerTernary {
            a: first_operand,
            b: second_operand,
            c: third_operand,
            ..
        }
        | O::PackedFloatTernary {
            a: first_operand,
            b: second_operand,
            c: third_operand,
            ..
        } => {
            visit(first_operand.place);
            visit(second_operand.place);
            visit(third_operand.place);
        }
        O::StructuralLeafCopy { source, .. } => visit(*source),
        O::ReleaseActivationClaim { source, .. }
        | O::SplitActivationClaim { source, .. }
        | O::MoveStructuralValue { source, .. } => {
            visit(source.place);
        }
        O::MergeActivationClaim { lower, upper, .. } => {
            visit(lower.place);
            visit(upper.place);
        }
        O::ByteSequencePredicate { operand, .. } => visit(operand.source()),
        O::ByteSequenceEqual { left, right, .. } => {
            visit(left.source());
            visit(right.source());
        }
        O::InvokeNoNormal {
            structural_arguments,
            ..
        }
        | O::ExternalCompletion {
            structural_arguments,
            ..
        } => {
            for argument in structural_arguments {
                visit(argument.place);
            }
        }
        O::TransformContent {
            source, parents, ..
        } => {
            visit(source.place);
            for parent in parents {
                visit(parent.place);
            }
        }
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
            visit(source.place);
        }
        O::ElementViewWrite { destination, .. } | O::ByteSequenceWrite { destination, .. } => {
            visit(destination.place);
        }
        O::ReleaseReference { source, .. }
        | O::RegisterAccess {
            event: terminal_psi::RegisterAccessEvent::PrefetchRead { source, .. },
            ..
        } => visit(*source),
        abstract_operations::primitive_storage_observation_pattern!(source, ..)
        | O::StructuralByteSequenceFieldByteStore {
            destination: source,
            ..
        }
        | abstract_operations::byte_len_or_field_read_pattern!(source, ..)
        | O::StructuralScalarFieldRead { source, .. }
        | O::ReturnStructural { source, .. } => {
            visit(*source);
        }
        O::StructuralCase { source, cases, .. } => {
            visit(*source);
            for case in cases {
                for binding in &case.structural_bindings {
                    visit(binding.argument.place);
                }
            }
        }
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
        | O::IntegerConstant { .. }
        | O::WideIntegerConstant { .. }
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
        | O::ScalarSelect { .. }
        | O::ScalarClassify { .. }
        | O::ScalarDeclassify { .. }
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
        } => {}
        O::PrivilegeExit {
            restored_registers: Some(source),
            ..
        } => visit(source.place),
    }
}

/// Zero-allocation visitor over every direct operation place access and every
/// place named by attached edge cleanup rosters.
pub(crate) fn visit_operation_place_inputs(operation: &O, mut visit: impl FnMut(PlaceId)) {
    visit_operation_place_accesses(operation, &mut visit);
    for (_, actions) in operation.cleanup_rosters() {
        for action in actions {
            visit(action.place());
        }
    }
}

// Includes both direct operation place accesses and places named by edge cleanup rosters.
#[cfg(test)]
pub(crate) fn operation_place_inputs(operation: &O) -> Vec<PlaceId> {
    let mut inputs = Vec::new();
    visit_operation_place_inputs(operation, |place| inputs.push(place));
    inputs
}

#[cfg(test)]
mod tests;
