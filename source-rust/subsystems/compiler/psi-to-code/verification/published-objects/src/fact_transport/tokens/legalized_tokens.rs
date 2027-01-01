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
    for slab in &legalized_plan.scalar_slabs {
        let function = slab.header();
        if lowered_machines.binary_search(&function.machine).is_err() {
            continue;
        }
        let body = legalized_operations::native_geometry::NativeBody::from_slab(slab);
        let function = &body;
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
            let rows = block.instructions;
            collect_field_reads(function.machine, rows, &mut definitions.repeated_fields);
            for (establish, read) in rows.iter().zip(rows.iter().skip(1)) {
                if let Some((captured, original)) = initial_field_snapshot(module, establish, read)
                {
                    definitions
                        .forwarded
                        .push((function.machine, captured, original));
                }
            }
        }
        for instruction in slab.instructions() {
            match *instruction.kind() {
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
                | LegalizedScalarInstructionKind::WideIntegerConstant { .. }
                | LegalizedScalarInstructionKind::BooleanNot { .. }
                | LegalizedScalarInstructionKind::IntegerWiden { .. }
                | LegalizedScalarInstructionKind::ScalarRepresentationView { .. }
                | LegalizedScalarInstructionKind::ScalarSelect { .. }
                | LegalizedScalarInstructionKind::ScalarClassify { .. }
                | LegalizedScalarInstructionKind::ScalarDeclassify { .. }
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
    sort_if_needed(&mut definitions.repeated_fields);
    definitions
        .forwarded
        .extend_from_slice(&definitions.repeated_fields);
    sort_if_needed(&mut definitions.forwarded);
    (tokens, retained_proofs, definitions, origin_obligations)
}

pub(super) fn collect_integer_constants(
    terminal_module: &TerminalModule,
    legalized_plan: &LegalizedOperationPlan,
    lowered_machines: &[MachineId],
) -> Vec<(MachineId, ValueId, i128)> {
    let mut constants = Vec::new();
    for slab in &legalized_plan.scalar_slabs {
        let function = slab.header();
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
        for instruction in slab.instructions() {
            if let LegalizedScalarInstructionKind::Constant(literal) = *instruction.kind()
                && let Some(constant_value) = integer_value_to_i128(literal)
                && let Some(definition) = instruction.result
            {
                constants.push((function.machine, definition.value, constant_value));
            }
        }
    }
    sort_if_needed(&mut constants);
    constants.dedup();
    collect_closed_direct_call_constants(terminal_module, lowered_machines, &mut constants);
    propagate_widened_integer_constants(legalized_plan, lowered_machines, &mut constants);
    constants
}

/// Propagates already-proved unambiguous integer constants through value-preserving
/// `IntegerWiden` instructions within each lowered Stage 04 slab so immediate folding
/// after widening (for example `(3303u16 as u32)`) remains auditable in Stage 06.
fn propagate_widened_integer_constants(
    legalized_plan: &LegalizedOperationPlan,
    lowered_machines: &[MachineId],
    constants: &mut Vec<(MachineId, ValueId, i128)>,
) {
    use semantic_vocabulary::ClosedScalarType;
    let mut widen_edges: Vec<(MachineId, ValueId, ValueId)> = Vec::new();
    for slab in &legalized_plan.scalar_slabs {
        let function = slab.header();
        if lowered_machines.binary_search(&function.machine).is_err() {
            continue;
        }
        for instruction in slab.instructions() {
            if let LegalizedScalarInstructionKind::IntegerWiden {
                operand,
                source_type,
            } = *instruction.kind()
                && let Some(definition) = instruction.result
                && let ClosedScalarType::Integer(target) = definition.scalar_type
                && operand != definition.value
                && source_type.bits() < target.bits()
                && target.bits() <= 64
                && source_type.as_checking().can_widen_to(target.as_checking())
            {
                widen_edges.push((function.machine, operand, definition.value));
            }
        }
    }
    if widen_edges.is_empty() {
        return;
    }
    loop {
        let mut derived = Vec::new();
        for &(machine, operand, widened) in &widen_edges {
            if let Some(value) = lookup_integer_constant(constants, machine, operand)
                && lookup_integer_constant(constants, machine, widened) != Some(value)
            {
                derived.push((machine, widened, value));
            }
        }
        if derived.is_empty() {
            break;
        }
        let before = constants.len();
        constants.extend(derived);
        sort_if_needed(constants);
        constants.dedup();
        if constants.len() == before {
            break;
        }
    }
}

fn fits_fixed_integer_type(integer: semantic_vocabulary::ClosedIntegerType, value: i128) -> bool {
    use semantic_vocabulary::{IntegerCarrier, IntegerSign};
    if integer.carrier() != IntegerCarrier::Fixed {
        return false;
    }
    let bits = integer.bits();
    if bits == 0 || bits > 64 {
        return false;
    }
    match integer.sign() {
        IntegerSign::Unsigned => {
            if bits == 64 {
                value >= 0 && value <= i128::from(u64::MAX)
            } else {
                value >= 0 && value <= ((1_i128 << bits) - 1)
            }
        }
        IntegerSign::Signed => {
            let min = -(1_i128 << (bits - 1));
            let max = (1_i128 << (bits - 1)) - 1;
            value >= min && value <= max
        }
    }
}

/// Propagates sound, value-preserving algebraic identities (such as `x - 0 -> x`,
/// `x + 0 -> x`, `x * 1 -> x`, `x / 1 -> x`, `x << 0 -> x`, `x >> 0 -> x`,
/// `x | 0 -> x`, `x ^ 0 -> x`, `x & x -> x`, `x | x -> x`) and absorbing/constant
/// results (`x * 0 -> 0`, `x - x -> 0`, `x & 0 -> 0`, `x ^ x -> 0`, and checked
/// constant folding of exact integer operations) from Stage 04 slabs into
/// `definitions.forwarded` and `constants` so Stage 06 AEGraph algebraic folding
/// remains auditable without weakening operand verification.
pub(super) fn propagate_algebraic_identities(
    legalized_plan: &LegalizedOperationPlan,
    lowered_machines: &[MachineId],
    constants: &mut Vec<(MachineId, ValueId, i128)>,
    definitions: &mut OperandDefinitions,
) {
    use super::operands::canonical_forwarded_value;
    use semantic_vocabulary::{ClosedScalarType, IntegerCarrier};

    for _ in 0..32 {
        let mut new_forwarded: Vec<(MachineId, ValueId, ValueId)> = Vec::new();
        let mut new_constants: Vec<(MachineId, ValueId, i128)> = Vec::new();

        let resolve_const = |consts: &[(MachineId, ValueId, i128)],
                             defs: &OperandDefinitions,
                             machine: MachineId,
                             value: ValueId|
         -> Option<i128> {
            lookup_integer_constant(consts, machine, value).or_else(|| {
                let root = canonical_forwarded_value(defs, machine, value);
                (root != value)
                    .then(|| lookup_integer_constant(consts, machine, root))
                    .flatten()
            })
        };

        for slab in &legalized_plan.scalar_slabs {
            let function = slab.header();
            let machine = function.machine;
            if lowered_machines.binary_search(&machine).is_err() {
                continue;
            }
            for instruction in slab.instructions() {
                let Some(definition) = instruction.result else {
                    continue;
                };
                let ClosedScalarType::Integer(int_ty) = definition.scalar_type else {
                    continue;
                };
                if int_ty.carrier() != IntegerCarrier::Fixed
                    || int_ty.bits() == 0
                    || int_ty.bits() > 64
                {
                    continue;
                }
                let result = definition.value;
                let mut push_forward = |source: ValueId| {
                    if source != result
                        && definitions
                            .forwarded
                            .binary_search(&(machine, result, source))
                            .is_err()
                    {
                        new_forwarded.push((machine, result, source));
                    }
                };
                let mut push_const = |value: i128| {
                    if fits_fixed_integer_type(int_ty, value)
                        && lookup_integer_constant(constants, machine, result) != Some(value)
                    {
                        new_constants.push((machine, result, value));
                    }
                };
                let same_value = |left: ValueId, right: ValueId| -> bool {
                    left == right
                        || canonical_forwarded_value(definitions, machine, left)
                            == canonical_forwarded_value(definitions, machine, right)
                };

                match *instruction.kind() {
                    LegalizedScalarInstructionKind::ExactBinary {
                        operator,
                        left,
                        right,
                        ..
                    } => {
                        let lc = resolve_const(constants, definitions, machine, left);
                        let rc = resolve_const(constants, definitions, machine, right);
                        match operator {
                            LegalizedExactIntegerOperator::Add => {
                                if rc == Some(0) {
                                    push_forward(left);
                                } else if lc == Some(0) {
                                    push_forward(right);
                                }
                                if let (Some(l), Some(r)) = (lc, rc)
                                    && let Some(sum) = l.checked_add(r)
                                {
                                    push_const(sum);
                                }
                            }
                            LegalizedExactIntegerOperator::Subtract => {
                                if rc == Some(0) {
                                    push_forward(left);
                                } else if same_value(left, right) {
                                    push_const(0);
                                }
                                if let (Some(l), Some(r)) = (lc, rc)
                                    && let Some(diff) = l.checked_sub(r)
                                {
                                    push_const(diff);
                                }
                            }
                            LegalizedExactIntegerOperator::Multiply => {
                                if rc == Some(1) {
                                    push_forward(left);
                                } else if lc == Some(1) {
                                    push_forward(right);
                                } else if rc == Some(0) || lc == Some(0) {
                                    push_const(0);
                                }
                                if let (Some(l), Some(r)) = (lc, rc)
                                    && let Some(prod) = l.checked_mul(r)
                                {
                                    push_const(prod);
                                }
                            }
                            LegalizedExactIntegerOperator::Divide => {
                                if rc == Some(1) {
                                    push_forward(left);
                                } else if lc == Some(0) && rc.is_some_and(|r| r != 0) {
                                    push_const(0);
                                }
                                if let (Some(l), Some(r)) = (lc, rc)
                                    && r != 0
                                    && let Some(quot) = l.checked_div(r)
                                {
                                    push_const(quot);
                                }
                            }
                            LegalizedExactIntegerOperator::Remainder => {
                                if rc == Some(1) {
                                    push_const(0);
                                }
                                if let (Some(l), Some(r)) = (lc, rc)
                                    && r != 0
                                    && let Some(rem) = l.checked_rem(r)
                                {
                                    push_const(rem);
                                }
                            }
                        }
                    }
                    LegalizedScalarInstructionKind::ExactShiftLeft { value, count, .. }
                    | LegalizedScalarInstructionKind::ExactShiftRight { value, count, .. }
                    | LegalizedScalarInstructionKind::WrappingShiftLeft { value, count }
                    | LegalizedScalarInstructionKind::WrappingShiftRight { value, count } => {
                        let vc = resolve_const(constants, definitions, machine, value);
                        let cc = resolve_const(constants, definitions, machine, count);
                        if cc == Some(0) {
                            push_forward(value);
                        } else if vc == Some(0) {
                            push_const(0);
                        }
                    }
                    LegalizedScalarInstructionKind::WrappingAdd { left, right } => {
                        let lc = resolve_const(constants, definitions, machine, left);
                        let rc = resolve_const(constants, definitions, machine, right);
                        if rc == Some(0) {
                            push_forward(left);
                        } else if lc == Some(0) {
                            push_forward(right);
                        }
                    }
                    LegalizedScalarInstructionKind::WrappingSubtract { left, right } => {
                        let rc = resolve_const(constants, definitions, machine, right);
                        if rc == Some(0) {
                            push_forward(left);
                        } else if same_value(left, right) {
                            push_const(0);
                        }
                    }
                    LegalizedScalarInstructionKind::WrappingMultiply { left, right } => {
                        let lc = resolve_const(constants, definitions, machine, left);
                        let rc = resolve_const(constants, definitions, machine, right);
                        if rc == Some(1) {
                            push_forward(left);
                        } else if lc == Some(1) {
                            push_forward(right);
                        } else if rc == Some(0) || lc == Some(0) {
                            push_const(0);
                        }
                    }
                    LegalizedScalarInstructionKind::WrappingDivide { left, right, .. } => {
                        if resolve_const(constants, definitions, machine, right) == Some(1) {
                            push_forward(left);
                        }
                    }
                    LegalizedScalarInstructionKind::WrappingRemainder { right, .. } => {
                        if resolve_const(constants, definitions, machine, right) == Some(1) {
                            push_const(0);
                        }
                    }
                    LegalizedScalarInstructionKind::BitwiseAnd { left, right } => {
                        let lc = resolve_const(constants, definitions, machine, left);
                        let rc = resolve_const(constants, definitions, machine, right);
                        if rc == Some(0) || lc == Some(0) {
                            push_const(0);
                        } else if same_value(left, right) {
                            push_forward(left);
                        }
                    }
                    LegalizedScalarInstructionKind::BitwiseOr { left, right } => {
                        let lc = resolve_const(constants, definitions, machine, left);
                        let rc = resolve_const(constants, definitions, machine, right);
                        if rc == Some(0) {
                            push_forward(left);
                        } else if lc == Some(0) {
                            push_forward(right);
                        } else if same_value(left, right) {
                            push_forward(left);
                        }
                    }
                    LegalizedScalarInstructionKind::BitwiseXor { left, right } => {
                        let lc = resolve_const(constants, definitions, machine, left);
                        let rc = resolve_const(constants, definitions, machine, right);
                        if rc == Some(0) {
                            push_forward(left);
                        } else if lc == Some(0) {
                            push_forward(right);
                        } else if same_value(left, right) {
                            push_const(0);
                        }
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
                    | LegalizedScalarInstructionKind::EstablishByteSequenceConcatenation {
                        ..
                    }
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
                    | LegalizedScalarInstructionKind::StructuralByteSequenceFieldLength {
                        ..
                    }
                    | LegalizedScalarInstructionKind::ByteSequenceStore { .. }
                    | LegalizedScalarInstructionKind::StructuralByteSequenceFieldStore { .. }
                    | LegalizedScalarInstructionKind::StructuralByteViewFieldStore { .. }
                    | LegalizedScalarInstructionKind::StructuralByteSequenceFieldByteStore {
                        ..
                    }
                    | LegalizedScalarInstructionKind::StructuralCaseMembership { .. }
                    | LegalizedScalarInstructionKind::StructuralLeafCopy { .. }
                    | LegalizedScalarInstructionKind::StoreStructuralField { .. }
                    | LegalizedScalarInstructionKind::DecomposeStructuralValue { .. }
                    | LegalizedScalarInstructionKind::EstablishTrivialAffineLocal { .. }
                    | LegalizedScalarInstructionKind::WriteOnlyPrimitiveStore { .. }
                    | LegalizedScalarInstructionKind::HostedWriteByteI32 { .. }
                    | LegalizedScalarInstructionKind::AlphaConsoleReadByte { .. }
                    | LegalizedScalarInstructionKind::AlphaConsoleWriteByte { .. }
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
                    | LegalizedScalarInstructionKind::WideIntegerConstant { .. }
                    | LegalizedScalarInstructionKind::BooleanNot { .. }
                    | LegalizedScalarInstructionKind::IntegerWiden { .. }
                    | LegalizedScalarInstructionKind::ScalarRepresentationView { .. }
                    | LegalizedScalarInstructionKind::ScalarSelect { .. }
                    | LegalizedScalarInstructionKind::ScalarClassify { .. }
                    | LegalizedScalarInstructionKind::ScalarDeclassify { .. }
                    | LegalizedScalarInstructionKind::IntegerExactCast { .. }
                    | LegalizedScalarInstructionKind::Call(_)
                    | LegalizedScalarInstructionKind::BoundarySettlement(_)
                    | LegalizedScalarInstructionKind::NormalizedForeignCall(_)
                    | LegalizedScalarInstructionKind::SaturatingBinary { .. }
                    | LegalizedScalarInstructionKind::TrappingBinary { .. }
                    | LegalizedScalarInstructionKind::TrappingConvert { .. }
                    | LegalizedScalarInstructionKind::BitwiseNot { .. }
                    | LegalizedScalarInstructionKind::BitOp { .. }
                    | LegalizedScalarInstructionKind::Compare { .. } => {}
                }
            }
        }

        let before_fwd = definitions.forwarded.len();
        let before_const = constants.len();
        if !new_forwarded.is_empty() {
            definitions.forwarded.extend(new_forwarded);
            sort_if_needed(&mut definitions.forwarded);
            definitions.forwarded.dedup();
        }
        if !new_constants.is_empty() {
            constants.extend(new_constants);
            sort_if_needed(constants);
            constants.dedup();
        }
        if definitions.forwarded.len() == before_fwd && constants.len() == before_const {
            break;
        }
    }
}

/// Independently derives constant scalar parameters for closed private machines
/// whose only possible callers in `terminal_module` are direct
/// `module_invocations()` passing the exact same already-proved integer constant
/// at every call site. Fails closed whenever a machine is an entry, has a
/// callable descriptor, is exposed through interfaces/callbacks/interrupts/tasks,
/// or has any call site with a non-constant or disagreeing argument.
fn collect_closed_direct_call_constants(
    terminal_module: &TerminalModule,
    lowered_machines: &[MachineId],
    constants: &mut Vec<(MachineId, ValueId, i128)>,
) {
    let mut base_constants = constants.clone();
    // Include pure TerminalModule integer constants from callers even if the
    // caller was not lowered identically or held the literal only in Psi.
    for machine in &terminal_module.machines {
        for operation in machine.operations() {
            if let terminal_psi::OperationKind::IntegerConstant { value: literal } = operation.kind
                && let Some(value) = integer_value_to_i128(literal)
                && let Some(result) = operation.result.as_scalar()
            {
                base_constants.push((machine.id, result.id, value));
            }
        }
    }
    sort_if_needed(&mut base_constants);
    base_constants.dedup();

    // Fail closed if any calling-policy request failed resolution or if any
    // non-empty provider export / provider candidate surface could expose a
    // machine outside direct module invocations.
    let has_unresolved_calling_policy = terminal_module
        .interfaces
        .calling_policy_requests
        .iter()
        .any(|req| {
            req.instances.as_ref().is_err()
                || req
                    .instances
                    .as_ref()
                    .is_ok_and(|insts| insts.iter().any(|inst| inst.policy.is_err()))
        });
    if has_unresolved_calling_policy
        || !terminal_module.interfaces.provider_exports.is_empty()
        || !terminal_module.interfaces.provider_candidates.is_empty()
    {
        return;
    }

    let is_externally_reachable = |machine: &terminal_psi::TerminalMachine| -> bool {
        let id = machine.id;
        if terminal_module.entry == Some(terminal_psi::TargetMachineCallable::Machine(id)) {
            return true;
        }
        if machine.contract.selected_application.is_some() {
            return true;
        }
        if terminal_module
            .execution
            .callables
            .descriptors
            .iter()
            .any(|descriptor| descriptor.machine == id)
        {
            return true;
        }
        if terminal_module
            .interfaces
            .program_entry_contracts
            .iter()
            .any(|entry| entry.entry == id)
        {
            return true;
        }
        if terminal_module
            .interfaces
            .installed_interrupt_registrations
            .iter()
            .any(|reg| reg.machine == id)
        {
            return true;
        }
        if let Some(decl) = machine.contract.declaration.as_ref() {
            if terminal_module
                .interfaces
                .callback_applications
                .iter()
                .any(|cb| &cb.body == decl)
            {
                return true;
            }
            if terminal_module
                .execution
                .task_activation_demands
                .iter()
                .any(|task| task.machine_callable_identity == decl.callable)
            {
                return true;
            }
        } else if !terminal_module.interfaces.callback_applications.is_empty()
            || !terminal_module.execution.task_activation_demands.is_empty()
        {
            return true;
        }
        terminal_module
            .interfaces
            .calling_policy_requests
            .iter()
            .any(|req| {
                req.instances.as_ref().is_ok_and(|insts| {
                    insts.iter().any(|inst| {
                        inst.policy.as_ref()
                            == Ok(&terminal_psi::TargetMachineCallable::Machine(id))
                    })
                })
            })
    };

    // Map each direct call site `(callee, caller, arguments)`.
    let mut sites_by_callee: Vec<(MachineId, MachineId, &[ValueId])> = Vec::new();
    for caller in &terminal_module.machines {
        for invocation in caller.module_invocations() {
            sites_by_callee.push((
                invocation.inputs.callee,
                caller.id,
                invocation.inputs.arguments,
            ));
        }
    }
    sites_by_callee.sort_unstable_by_key(|row| row.0);

    let mut derived = Vec::new();
    for machine in &terminal_module.machines {
        if lowered_machines.binary_search(&machine.id).is_err()
            || machine.contract.parameters.is_empty()
            || is_externally_reachable(machine)
        {
            continue;
        }
        let start = sites_by_callee.partition_point(|row| row.0 < machine.id);
        let end = start
            + sites_by_callee[start..]
                .iter()
                .take_while(|row| row.0 == machine.id)
                .count();
        let sites = &sites_by_callee[start..end];
        if sites.is_empty() {
            continue;
        }
        let parameter_count = machine.contract.parameters.len();
        if sites.iter().any(|row| row.2.len() != parameter_count) {
            continue;
        }
        for (slot, parameter) in machine.contract.parameters.iter().enumerate() {
            let mut agreed: Option<i128> = None;
            let mut valid = true;
            for &(_, caller_id, args) in sites {
                let Some(value) = lookup_integer_constant(&base_constants, caller_id, args[slot])
                else {
                    valid = false;
                    break;
                };
                match agreed {
                    None => agreed = Some(value),
                    Some(prev) if prev == value => {}
                    Some(_) => {
                        valid = false;
                        break;
                    }
                }
            }
            if valid && let Some(value) = agreed {
                derived.push((machine.id, parameter.id, value));
            }
        }
    }
    if !derived.is_empty() {
        constants.extend(derived);
        sort_if_needed(constants);
        constants.dedup();
    }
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
