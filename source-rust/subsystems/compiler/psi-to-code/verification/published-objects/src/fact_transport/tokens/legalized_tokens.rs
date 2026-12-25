use super::backed_facts::integer_value_to_i128;
use super::exact_tokens::{ProofKey, proof_key};
use super::operands::{
    ExactDefinition, OperandDefinitions, collect_field_reads, collect_parameter_lengths,
    collect_single_edge_inputs, initial_field_snapshot,
};
use super::{
    ExactArithmeticKind, ExactOperationTokenRecord, entry_lengths, register_fields,
    sort_by_key_if_needed, sort_if_needed, widening,
};
use legalized_operations::{
    LegalizedExactIntegerOperator, LegalizedOperationPlan, LegalizedScalarInstructionKind,
};
use selected_instructions::SelectedInstructionPlan;
use semantic_vocabulary::{MachineId, ObligationId, ValueId};
use terminal_psi::TerminalModule;

pub(super) fn collect_legalized_exact_tokens(
    module: &TerminalModule,
    legalized_plan: &LegalizedOperationPlan,
    selected_plan: &SelectedInstructionPlan,
    lowered_machines: &[MachineId],
    origins: Option<&operation_evidence::fact_transport::NativeFactTransportTable>,
) -> (
    Vec<ExactOperationTokenRecord>,
    Vec<ProofKey>,
    OperandDefinitions,
    Vec<(MachineId, ObligationId)>,
) {
    use operation_evidence::fact_transport::{ObligationOrigin, SealedSiteOwner};
    let mut evidence = Vec::new();
    if let Some(table) = origins {
        for row in table.all_sealed_site_facts() {
            if let SealedSiteOwner::Operation(operation) = row.owner {
                evidence.push((row.machine, operation, row.obligation, row.accepted_fact));
            }
        }
        for row in table.obligation_origins() {
            if let ObligationOrigin::Reconstructed {
                owner: SealedSiteOwner::Operation(operation),
                accepted_fact,
            } = row.origin
            {
                evidence.push((row.machine, operation, row.obligation, accepted_fact));
            }
        }
        sort_if_needed(&mut evidence);
    }
    let mut retained_proofs = Vec::new();
    let mut definitions = OperandDefinitions::default();
    let mut tokens = Vec::new();
    let mut origin_obligations = Vec::new();
    for function in &legalized_plan.scalar_functions {
        if lowered_machines.binary_search(&function.machine).is_err() {
            continue;
        }
        let start = definitions.forwarded.len();
        collect_single_edge_inputs(function, &mut definitions.forwarded);
        sort_by_key_if_needed(&mut definitions.forwarded[start..], |row| row.1);
        let inlined_origins = legalized_plan.inlined_origins_for(function.machine);
        let widened = widening::collect(
            function,
            inlined_origins,
            selected_plan,
            &definitions.forwarded[start..],
            &evidence,
        );
        definitions.forwarded.extend(widened);
        collect_parameter_lengths(module, function, &mut definitions.forwarded);
        entry_lengths::collect_hoisted(module, function, selected_plan, &mut definitions);
        register_fields::collect_register_fields(module, function, selected_plan, &mut definitions);
        // Adjacency within one block excludes intervening writes, calls and
        // predecessor changes. A snapshot captured here can outlive the record.
        for block in &function.blocks {
            collect_field_reads(
                function.machine,
                &block.instructions,
                &mut definitions.forwarded,
            );
            for pair in block.instructions.windows(2) {
                if let Some((captured, original)) =
                    initial_field_snapshot(module, &pair[0], &pair[1])
                {
                    definitions
                        .forwarded
                        .push((function.machine, captured, original));
                }
            }
        }
        for instruction in function.instructions() {
            match instruction.kind {
                LegalizedScalarInstructionKind::ExactBinary {
                    operator,
                    left,
                    right,
                    obligation,
                    accepted_fact,
                } => {
                    let exact_operator = match operator {
                        LegalizedExactIntegerOperator::Add => ExactArithmeticKind::Add,
                        LegalizedExactIntegerOperator::Subtract => ExactArithmeticKind::Subtract,
                        LegalizedExactIntegerOperator::Multiply => ExactArithmeticKind::Multiply,
                        LegalizedExactIntegerOperator::Divide => ExactArithmeticKind::Divide,
                        LegalizedExactIntegerOperator::Remainder => ExactArithmeticKind::Remainder,
                    };
                    tokens.push(ExactOperationTokenRecord {
                        machine: function.machine,
                        operator: exact_operator,
                        obligation,
                        accepted_fact,
                        left_value: Some(left),
                        right_value: Some(right),
                    });
                }
                LegalizedScalarInstructionKind::ExactShiftLeft {
                    value,
                    count,
                    obligation,
                    accepted_fact,
                } => {
                    tokens.push(ExactOperationTokenRecord {
                        machine: function.machine,
                        operator: ExactArithmeticKind::ShiftLeft,
                        obligation,
                        accepted_fact,
                        left_value: Some(value),
                        right_value: Some(count),
                    });
                }
                LegalizedScalarInstructionKind::ExactShiftRight {
                    value,
                    count,
                    obligation,
                    accepted_fact,
                } => {
                    tokens.push(ExactOperationTokenRecord {
                        machine: function.machine,
                        operator: ExactArithmeticKind::ShiftRight,
                        obligation,
                        accepted_fact,
                        left_value: Some(value),
                        right_value: Some(count),
                    });
                }
                LegalizedScalarInstructionKind::InstallStaticInterrupt { .. }
                | LegalizedScalarInstructionKind::StaticInterrupt { .. }
                | LegalizedScalarInstructionKind::AccessLifecycle { .. }
                | LegalizedScalarInstructionKind::EstablishActivationClaim { .. }
                | LegalizedScalarInstructionKind::ReleaseActivationClaim { .. }
                | LegalizedScalarInstructionKind::SplitActivationClaim { .. }
                | LegalizedScalarInstructionKind::MergeActivationClaim { .. }
                | LegalizedScalarInstructionKind::CoreResidentStore { .. }
                | LegalizedScalarInstructionKind::CoreResidentLoad { .. }
                | LegalizedScalarInstructionKind::CoreResidentProject { .. }
                | LegalizedScalarInstructionKind::EstablishNativeCodeLayout { .. }
                | LegalizedScalarInstructionKind::ProgramImageAddress { .. }
                | LegalizedScalarInstructionKind::MachineAddress { .. }
                | LegalizedScalarInstructionKind::ObserveStorageLocation { .. }
                | LegalizedScalarInstructionKind::ActivateTaskRegister { .. }
                | LegalizedScalarInstructionKind::ReloadSegmentDescriptors { .. }
                | LegalizedScalarInstructionKind::ReadSegmentSelector { .. }
                | LegalizedScalarInstructionKind::ReadTaskRegister { .. }
                | LegalizedScalarInstructionKind::GlobalDescriptorTable { .. }
                | LegalizedScalarInstructionKind::FxState { .. }
                | LegalizedScalarInstructionKind::RegisterAccess { .. }
                | LegalizedScalarInstructionKind::PortWrite { .. }
                | LegalizedScalarInstructionKind::AccessorScalarAccess { .. }
                | LegalizedScalarInstructionKind::AtomicFence { .. }
                | LegalizedScalarInstructionKind::SelectMachine { .. }
                | LegalizedScalarInstructionKind::FloatResultPolicy { .. }
                | LegalizedScalarInstructionKind::AtomicAccess { .. }
                | LegalizedScalarInstructionKind::IeeeFloatCompare { .. }
                | LegalizedScalarInstructionKind::IeeeFloatClassify { .. }
                | LegalizedScalarInstructionKind::NearestIeeeFloatArithmetic { .. }
                | LegalizedScalarInstructionKind::EstablishByteSequenceConcatenation { .. }
                | LegalizedScalarInstructionKind::PackedIntegerUnary { .. }
                | LegalizedScalarInstructionKind::PackedIntegerBinary { .. }
                | LegalizedScalarInstructionKind::PackedFloatUnary { .. }
                | LegalizedScalarInstructionKind::PackedFloatBinary { .. }
                | LegalizedScalarInstructionKind::PackedIntegerTernary { .. }
                | LegalizedScalarInstructionKind::PackedFloatTernary { .. }
                | LegalizedScalarInstructionKind::EstablishStructuralArray { .. }
                | LegalizedScalarInstructionKind::EstablishScalarArray { .. }
                | LegalizedScalarInstructionKind::EstablishRecord { .. }
                | LegalizedScalarInstructionKind::EstablishZeroedStructural { .. }
                | LegalizedScalarInstructionKind::EstablishStructuralLocal { .. }
                | LegalizedScalarInstructionKind::EstablishCase { .. }
                | LegalizedScalarInstructionKind::EstablishAccessReference { .. }
                | LegalizedScalarInstructionKind::ElementViewFixedArray { .. }
                | LegalizedScalarInstructionKind::BorrowAt { .. }
                | LegalizedScalarInstructionKind::UpgradeMutability { .. }
                | LegalizedScalarInstructionKind::EstablishReference { .. }
                | LegalizedScalarInstructionKind::ReleaseReference { .. }
                | LegalizedScalarInstructionKind::EstablishPrimitiveLocal { .. }
                | LegalizedScalarInstructionKind::PrimitiveLocalStore { .. }
                | LegalizedScalarInstructionKind::PrimitiveScalarRead { .. }
                | LegalizedScalarInstructionKind::StructuralScalarFieldRead { .. }
                | LegalizedScalarInstructionKind::StructuralByteSequenceFieldRead { .. }
                | LegalizedScalarInstructionKind::StructuralByteSequenceFieldLength { .. }
                | LegalizedScalarInstructionKind::ByteSequenceStore { .. }
                | LegalizedScalarInstructionKind::StructuralByteSequenceFieldStore { .. }
                | LegalizedScalarInstructionKind::StructuralByteViewFieldStore { .. }
                | LegalizedScalarInstructionKind::StructuralByteSequenceFieldByteStore { .. }
                | LegalizedScalarInstructionKind::StructuralCaseMembership { .. }
                | LegalizedScalarInstructionKind::StructuralLeafCopy { .. }
                | LegalizedScalarInstructionKind::StoreStructuralField { .. }
                | LegalizedScalarInstructionKind::DecomposeStructuralValue { .. }
                | LegalizedScalarInstructionKind::EstablishTrivialAffineLocal { .. }
                | LegalizedScalarInstructionKind::WriteOnlyPrimitiveStore { .. }
                | LegalizedScalarInstructionKind::HostedWriteByteI32 { .. }
                | LegalizedScalarInstructionKind::AlphaConsoleReadByte { .. }
                | LegalizedScalarInstructionKind::AlphaConsoleWriteByte { .. }
                | LegalizedScalarInstructionKind::AlphaHeapAllocate { .. }
                | LegalizedScalarInstructionKind::StructuralScalarFieldStore { .. }
                | LegalizedScalarInstructionKind::EstablishByteSequenceLiteral { .. }
                | LegalizedScalarInstructionKind::ByteSequenceSubslice { .. }
                | LegalizedScalarInstructionKind::ByteSequenceWrite { .. }
                | LegalizedScalarInstructionKind::ByteSequenceRead { .. }
                | LegalizedScalarInstructionKind::ByteSequenceLength { .. }
                | LegalizedScalarInstructionKind::ByteSequencePredicate { .. }
                | LegalizedScalarInstructionKind::ByteSequenceEqual { .. }
                | LegalizedScalarInstructionKind::EstablishElementView { .. }
                | LegalizedScalarInstructionKind::ElementViewWrite { .. }
                | LegalizedScalarInstructionKind::ElementViewSubslice { .. }
                | LegalizedScalarInstructionKind::ElementViewRead { .. }
                | LegalizedScalarInstructionKind::ElementViewLength { .. }
                | LegalizedScalarInstructionKind::Constant(_)
                | LegalizedScalarInstructionKind::BooleanNot { .. }
                | LegalizedScalarInstructionKind::IntegerWiden { .. }
                | LegalizedScalarInstructionKind::ScalarRepresentationView { .. }
                | LegalizedScalarInstructionKind::IntegerExactCast { .. }
                | LegalizedScalarInstructionKind::Call(_)
                | LegalizedScalarInstructionKind::BoundarySettlement(_)
                | LegalizedScalarInstructionKind::NormalizedForeignCall(_)
                | LegalizedScalarInstructionKind::SaturatingBinary { .. }
                | LegalizedScalarInstructionKind::TrappingBinary { .. }
                | LegalizedScalarInstructionKind::TrappingConvert { .. }
                | LegalizedScalarInstructionKind::WrappingRemainder { .. }
                | LegalizedScalarInstructionKind::WrappingDivide { .. }
                | LegalizedScalarInstructionKind::WrappingAdd { .. }
                | LegalizedScalarInstructionKind::WrappingSubtract { .. }
                | LegalizedScalarInstructionKind::WrappingMultiply { .. }
                | LegalizedScalarInstructionKind::WrappingShiftLeft { .. }
                | LegalizedScalarInstructionKind::WrappingShiftRight { .. }
                | LegalizedScalarInstructionKind::BitwiseAnd { .. }
                | LegalizedScalarInstructionKind::BitwiseOr { .. }
                | LegalizedScalarInstructionKind::BitwiseXor { .. }
                | LegalizedScalarInstructionKind::BitwiseNot { .. }
                | LegalizedScalarInstructionKind::BitOp { .. }
                | LegalizedScalarInstructionKind::Compare { .. } => continue,
            }
            let record = tokens.last().expect("exact instruction");
            let key = proof_key(record);
            let (evidence_machine, evidence_operation) = inlined_origins
                .map(|origins| origins.resolve_operation(function.machine, instruction.operation))
                .unwrap_or((function.machine, instruction.operation));
            origin_obligations.push((evidence_machine, key.1));
            if evidence
                .binary_search(&(evidence_machine, evidence_operation, key.1, key.2))
                .is_ok()
            {
                retained_proofs.push(key);
                if let Some(result) = instruction.result {
                    definitions.arithmetic.push(ExactDefinition {
                        operation: instruction.operation,
                        value: result.value,
                        scalar_type: result.scalar_type,
                        token: *record,
                    });
                }
            }
        }
    }
    sort_if_needed(&mut retained_proofs);
    sort_by_key_if_needed(&mut definitions.arithmetic, |row| {
        (row.token.machine, row.value)
    });
    sort_if_needed(&mut definitions.hoisted);
    sort_if_needed(&mut definitions.forwarded);
    (tokens, retained_proofs, definitions, origin_obligations)
}

pub(super) fn collect_integer_constants(
    terminal_module: &TerminalModule,
    legalized_plan: &LegalizedOperationPlan,
    lowered_machines: &[MachineId],
) -> Vec<(MachineId, ValueId, i128)> {
    let mut constants = Vec::new();
    for function in &legalized_plan.scalar_functions {
        if lowered_machines.binary_search(&function.machine).is_err() {
            continue;
        }
        if let Some(terminal_machine) = terminal_module.machine(function.machine) {
            let expected = super::contracts::independent_extract_machine_facts(terminal_machine);
            for (value_id, range) in expected.ranges.parameters {
                if range.min == range.max {
                    constants.push((function.machine, value_id, range.min));
                }
            }
        }
        for instruction in function.instructions() {
            if let LegalizedScalarInstructionKind::Constant(literal) = instruction.kind
                && let Some(constant_value) = integer_value_to_i128(literal)
                && let Some(definition) = instruction.result
            {
                constants.push((function.machine, definition.value, constant_value));
            }
        }
    }
    sort_if_needed(&mut constants);
    constants.dedup();
    constants
}

pub(super) fn lookup_integer_constant(
    integer_constants: &[(MachineId, ValueId, i128)],
    machine: MachineId,
    value_id: ValueId,
) -> Option<i128> {
    // Collection sorts and deduplicates complete triples. Two rows for the
    // same source value therefore disagree, so neither can justify a literal.
    let key = (machine, value_id);
    let first = integer_constants.partition_point(|row| (row.0, row.1) < key);
    let row = integer_constants.get(first)?;
    if (row.0, row.1) != key
        || integer_constants
            .get(first + 1)
            .is_some_and(|next| (next.0, next.1) == key)
    {
        return None;
    }
    Some(row.2)
}
