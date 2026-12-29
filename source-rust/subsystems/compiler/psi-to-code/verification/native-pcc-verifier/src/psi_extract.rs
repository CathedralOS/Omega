//! Independent checked `.psi` extractor for the native PCC verifier.
//!
//! Reads ONLY `CanonicalTerminalArtifact` (`terminal-codec` / `terminal-psi` /
//! `terminal-wire`), building dense per-machine summaries of valid operations,
//! scalar values, safety obligations, trapping ops, and verified Section 6
//! (`PSIALN\0\0`) / `PSIOEVD\0` proof certificates.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

use crate::verify::NativePccError;
use semantic_vocabulary::{MachineId, ObligationId, OperationId, ValueId};
use std::sync::Arc;
use terminal_codec::CanonicalTerminalArtifact;
use terminal_psi::machines::ByteSequenceOperand;
use terminal_psi::{
    AtomicAccessEvent, ElementViewRegion, FloatResultPolicy, Operation, OperationKind,
    RecordFieldValue, RegisterAccessEvent, StructuralArgument, StructuralPathSegment,
    TerminalAffineCleanupAction, TerminalMachine, Terminator, TrappingIntegerOperation,
};
use terminal_wire::{EvidenceSeals, ObligationEvidenceSeal};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CertificateSealError;

#[derive(Debug, Clone, Copy)]
pub struct PsiOpSummary {
    pub direct_callee: Option<MachineId>,
    pub id: OperationId,
    pub obligations_start: u32,
    pub obligations_len: u32,
    pub requires_runtime_trap: bool,
    pub is_cpu_nop: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum FullContextExit {
    Interrupt,
    System,
}

#[derive(Debug, Clone)]
pub struct PsiMachineSummary {
    pub(crate) full_context_exit: Option<FullContextExit>,
    pub(crate) direct_only: bool,
    pub assembly_verbatim: bool,
    pub cpu_nop_count: u32,
    pub machine_id: MachineId,
    pub valid_values: Arc<[u32]>,
    pub valid_obligations: Arc<[u32]>,
    pub operations: Arc<[PsiOpSummary]>,
    pub operation_obligations: Arc<[ObligationId]>,
}

impl PsiMachineSummary {
    pub fn extract(machine: &TerminalMachine) -> Self {
        let mut valid_values = Vec::new();
        for parameter in &machine.parameters {
            push_u32_id(&mut valid_values, parameter.id.get());
        }
        for block in &machine.blocks {
            for block_param in &block.parameters {
                push_u32_id(&mut valid_values, block_param.id.get());
            }
        }

        let mut valid_obligations = Vec::new();
        for clause in &machine.contract.ensures {
            push_u32_id(&mut valid_obligations, clause.obligation.get());
        }
        for ensure in &machine.contract.outcome_specific_ensures {
            push_u32_id(&mut valid_obligations, ensure.obligation.get());
        }
        let mut operations = Vec::new();
        let mut operation_obligations = Vec::new();
        let mut scratch_obls = Vec::new();
        let mut cpu_nop_count = 0u32;
        for block in &machine.blocks {
            for operation in &block.operations {
                scratch_obls.clear();
                let is_cpu_nop = matches!(
                    operation.kind,
                    OperationKind::RegisterAccess {
                        event: RegisterAccessEvent::CpuNop,
                        ..
                    }
                );
                if is_cpu_nop {
                    cpu_nop_count = cpu_nop_count.saturating_add(1);
                }
                let (result_value, requires_runtime_trap) =
                    summarize_operation(operation, &mut scratch_obls);
                if let Some(result_val) = result_value {
                    push_u32_id(&mut valid_values, result_val.get());
                }
                let obligations_start = operation_obligations.len() as u32;
                for &obligation in &scratch_obls {
                    push_u32_id(&mut valid_obligations, obligation.get());
                    operation_obligations.push(obligation);
                }
                let obligations_len = (operation_obligations.len() as u32) - obligations_start;
                operations.push(PsiOpSummary {
                    id: operation.id,
                    direct_callee: operation.kind.direct_callee(),
                    obligations_start,
                    obligations_len,
                    requires_runtime_trap,
                    is_cpu_nop,
                });
            }
            collect_terminator_obligations(&block.terminator, &mut valid_obligations);
        }

        valid_values.sort_unstable();
        valid_values.dedup();
        valid_obligations.sort_unstable();
        valid_obligations.dedup();
        operations.sort_unstable_by_key(|entry| entry.id.get());

        // Only a unique, checked privilege terminator can authorize a terminal
        // register restore. The witness cannot grant this authority.
        let mut exits = machine.blocks.iter().filter_map(|block| {
            if let Terminator::PrivilegeExit {
                kind,
                restored_registers: Some(_),
                ..
            } = &block.terminator
                && kind.restores_register_block()
            {
                return Some(if kind.is_interrupt_return() {
                    FullContextExit::Interrupt
                } else {
                    FullContextExit::System
                });
            }
            None
        });
        let full_context_exit = exits.next().filter(|_| exits.next().is_none());
        Self {
            full_context_exit,
            machine_id: machine.id,
            direct_only: false,
            assembly_verbatim: machine.assembly_verbatim,
            cpu_nop_count,
            valid_values: Arc::from(valid_values),
            valid_obligations: Arc::from(valid_obligations),
            operations: Arc::from(operations),
            operation_obligations: Arc::from(operation_obligations),
        }
    }

    pub fn has_value(&self, value_id: u32) -> bool {
        self.valid_values.binary_search(&value_id).is_ok()
    }

    pub fn has_obligation(&self, obligation_id: u32) -> bool {
        self.valid_obligations.binary_search(&obligation_id).is_ok()
    }

    pub fn operation(&self, operation_id: u32) -> Option<&PsiOpSummary> {
        let target = u64::from(operation_id);
        let index = self
            .operations
            .binary_search_by_key(&target, |entry| entry.id.get())
            .ok()?;
        self.operations.get(index)
    }

    pub fn operation_obligations(&self, summary: &PsiOpSummary) -> &[ObligationId] {
        let start = summary.obligations_start as usize;
        let end = start + summary.obligations_len as usize;
        &self.operation_obligations[start..end]
    }
}

fn push_u32_id(target: &mut Vec<u32>, raw_id: u64) {
    if let Ok(narrow) = u32::try_from(raw_id) {
        target.push(narrow);
    }
}

fn collect_path(
    path: &[StructuralPathSegment],
    inputs: &mut Vec<ValueId>,
    obligations: &mut Vec<ObligationId>,
) {
    for segment in path {
        match segment {
            StructuralPathSegment::RuntimeIndex { index, obligation } => {
                inputs.push(*index);
                obligations.push(*obligation);
            }
            StructuralPathSegment::AllElements
            | StructuralPathSegment::Field(_)
            | StructuralPathSegment::FixedIndex(_)
            | StructuralPathSegment::Referent
            | StructuralPathSegment::FixedRange { .. }
            | StructuralPathSegment::Case(_)
            | StructuralPathSegment::RepresentationView { .. } => {}
        }
    }
}

fn collect_structural_arg(
    argument: &StructuralArgument,
    inputs: &mut Vec<ValueId>,
    obligations: &mut Vec<ObligationId>,
) {
    collect_path(&argument.path, inputs, obligations);
}

fn collect_byte_seq_operand(
    operand: &ByteSequenceOperand,
    inputs: &mut Vec<ValueId>,
    obligations: &mut Vec<ObligationId>,
) {
    match operand {
        ByteSequenceOperand::Whole { source, length }
        | ByteSequenceOperand::Field { source, length, .. } => {
            collect_structural_arg(source, inputs, obligations);
            inputs.push(*length);
        }
    }
}

fn collect_terminator_obligations(terminator: &Terminator, obligations: &mut Vec<u32>) {
    let mut scratch_vals = Vec::new();
    let mut scratch_obls = Vec::new();
    match terminator {
        Terminator::InvokeNoNormal {
            requirement_obligations,
            structural_arguments,
            ..
        }
        | Terminator::ExternalCompletion {
            requirement_obligations,
            structural_arguments,
            ..
        } => {
            for obligation in requirement_obligations {
                push_u32_id(obligations, obligation.get());
            }
            for argument in structural_arguments {
                collect_structural_arg(argument, &mut scratch_vals, &mut scratch_obls);
            }
        }
        Terminator::EliminateEmpty { path, .. } => {
            collect_path(path, &mut scratch_vals, &mut scratch_obls);
        }
        Terminator::StructuralCase { path, cases, .. } => {
            collect_path(path, &mut scratch_vals, &mut scratch_obls);
            for case_edge in cases {
                for argument in &case_edge.structural_arguments {
                    collect_structural_arg(argument, &mut scratch_vals, &mut scratch_obls);
                }
            }
        }
        Terminator::Conditional {
            when_true,
            when_false,
            ..
        } => {
            for argument in &when_true.structural_arguments {
                collect_structural_arg(argument, &mut scratch_vals, &mut scratch_obls);
            }
            for argument in &when_false.structural_arguments {
                collect_structural_arg(argument, &mut scratch_vals, &mut scratch_obls);
            }
        }
        Terminator::Jump {
            structural_arguments,
            ..
        } => {
            for argument in structural_arguments {
                collect_structural_arg(argument, &mut scratch_vals, &mut scratch_obls);
            }
        }
        Terminator::PrivilegeExit {
            restored_registers, ..
        } => {
            if let Some(argument) = restored_registers {
                collect_structural_arg(argument, &mut scratch_vals, &mut scratch_obls);
            }
        }
        Terminator::Return { .. }
        | Terminator::ReturnUnit { .. }
        | Terminator::ReturnStructural { .. }
        | Terminator::Crash { .. } => {}
    }
    for (_, cleanup_actions) in terminator.cleanup_rosters() {
        for action in cleanup_actions {
            match action {
                TerminalAffineCleanupAction::DiscardRoot(_)
                | TerminalAffineCleanupAction::RetireHome(_) => {}
                TerminalAffineCleanupAction::DiscardResidual(discard) => {
                    collect_path(&discard.path, &mut scratch_vals, &mut scratch_obls);
                }
                TerminalAffineCleanupAction::InvokeOwned(cleanup) => {
                    collect_structural_arg(&cleanup.subject, &mut scratch_vals, &mut scratch_obls);
                    scratch_obls.extend_from_slice(&cleanup.requirement_obligations);
                }
            }
        }
    }
    for obligation in scratch_obls {
        push_u32_id(obligations, obligation.get());
    }
}

fn summarize_operation(
    operation: &Operation,
    safety_obligations: &mut Vec<ObligationId>,
) -> (Option<ValueId>, bool) {
    let result_value = operation.result.scalar().map(|decl| decl.id);
    let mut input_values = Vec::new();
    let mut requires_runtime_trap = false;
    let mut _is_call = false;
    let mut _is_constant = false;

    match &operation.kind {
        OperationKind::CpuSupports { .. }
        | OperationKind::ReadTaskRegister { .. }
        | OperationKind::ReadSegmentSelector { .. }
        | OperationKind::ReadScalarApplication { .. }
        | OperationKind::EstablishNativeCodeLayout { .. }
        | OperationKind::MachineAddress { .. }
        | OperationKind::EstablishZeroedStructural {}
        | OperationKind::EstablishStructuralLocal {}
        | OperationKind::EstablishTrivialAffineLocal { .. }
        | OperationKind::SelectMachine { .. }
        | OperationKind::PortWrite { .. }
        | OperationKind::EstablishByteSequenceLiteral { .. }
        | OperationKind::AtomicFence { .. } => {}
        OperationKind::IntegerConstant { .. }
        | OperationKind::BooleanConstant { .. }
        | OperationKind::IeeeFloatConstant { .. } => {
            _is_constant = true;
        }
        OperationKind::ActivateTaskRegister {
            gdt,
            task_state,
            selector,
            scratch,
            ..
        } => {
            collect_structural_arg(gdt, &mut input_values, safety_obligations);
            collect_structural_arg(task_state, &mut input_values, safety_obligations);
            input_values.push(*selector);
            collect_structural_arg(scratch, &mut input_values, safety_obligations);
        }
        OperationKind::PackedIntegerUnary { source, .. }
        | OperationKind::PackedFloatUnary { source, .. }
        | OperationKind::UpgradeMutability { source }
        | OperationKind::StorageAddress { source }
        | OperationKind::StorageAlignment { source }
        | OperationKind::FixedArrayLength { source }
        | OperationKind::GlobalDescriptorTable { source, .. }
        | OperationKind::FxState { source, .. }
        | OperationKind::ReleaseActivationClaim { source, .. }
        | OperationKind::MoveStructuralValue { source }
        | OperationKind::ByteSequenceLength { source }
        | OperationKind::ElementViewLength { source } => {
            collect_structural_arg(source, &mut input_values, safety_obligations);
        }
        OperationKind::DecomposeStructuralValue { subject } => {
            collect_structural_arg(subject, &mut input_values, safety_obligations);
        }
        OperationKind::PackedIntegerBinary { left, right, .. }
        | OperationKind::PackedFloatBinary { left, right, .. } => {
            collect_structural_arg(left, &mut input_values, safety_obligations);
            collect_structural_arg(right, &mut input_values, safety_obligations);
        }
        OperationKind::PackedIntegerTernary { a, b, c, .. }
        | OperationKind::PackedFloatTernary { a, b, c, .. } => {
            collect_structural_arg(a, &mut input_values, safety_obligations);
            collect_structural_arg(b, &mut input_values, safety_obligations);
            collect_structural_arg(c, &mut input_values, safety_obligations);
        }
        OperationKind::ReloadSegmentDescriptors {
            gdt,
            selector,
            scratch,
            ..
        } => {
            collect_structural_arg(gdt, &mut input_values, safety_obligations);
            input_values.push(*selector);
            collect_structural_arg(scratch, &mut input_values, safety_obligations);
        }
        OperationKind::BorrowAt {
            address,
            element_count,
        } => {
            input_values.push(*address);
            if let Some(count) = element_count {
                input_values.push(*count);
            }
        }
        OperationKind::EstablishAccessReference { source, .. } => {
            collect_structural_arg(source, &mut input_values, safety_obligations);
        }
        OperationKind::EstablishReference { source, storage } => {
            collect_structural_arg(source, &mut input_values, safety_obligations);
            if let Some(view) = storage {
                input_values.push(view.byte_offset);
                if let Some((_window_end, obligation)) = view.window_end {
                    safety_obligations.push(obligation);
                }
            }
        }
        OperationKind::ReleaseReference { path, .. }
        | OperationKind::PrimitiveScalarRead { path, .. }
        | OperationKind::StructuralByteSequenceFieldLength { path, .. }
        | OperationKind::MoveStructuralField { path, .. }
        | OperationKind::StructuralCaseMembership { path, .. }
        | OperationKind::StructuralLeafCopy { path, .. } => {
            collect_path(path, &mut input_values, safety_obligations);
        }
        OperationKind::BooleanStructuralField { .. }
        | OperationKind::ScalarStructuralField { .. }
        | OperationKind::StructuralCaseLeafCopy { .. } => {}
        OperationKind::EstablishScalarArray { elements } => {
            input_values.extend_from_slice(elements);
        }
        OperationKind::EstablishActivationClaim { committed, .. } => {
            input_values.push(*committed);
        }
        OperationKind::SplitActivationClaim {
            source,
            committed_at,
            ..
        } => {
            collect_structural_arg(source, &mut input_values, safety_obligations);
            input_values.push(*committed_at);
        }
        OperationKind::MergeActivationClaim { lower, upper, .. } => {
            collect_structural_arg(lower, &mut input_values, safety_obligations);
            collect_structural_arg(upper, &mut input_values, safety_obligations);
        }
        OperationKind::EstablishStructuralArray { elements } => {
            for element in elements {
                collect_structural_arg(element, &mut input_values, safety_obligations);
            }
        }
        OperationKind::EstablishPrimitiveLocal {
            value,
            range_obligation,
        } => {
            input_values.push(*value);
            if let Some(obligation) = range_obligation {
                safety_obligations.push(*obligation);
            }
        }
        OperationKind::StructuralByteSequenceFieldByteStore {
            path,
            index,
            value,
            obligation,
            ..
        } => {
            collect_path(path, &mut input_values, safety_obligations);
            input_values.push(*index);
            input_values.push(*value);
            safety_obligations.push(*obligation);
        }
        OperationKind::WriteOnlyPrimitiveStore {
            path,
            value,
            range_obligation,
            ..
        }
        | OperationKind::StructuralScalarFieldStore {
            path,
            value,
            range_obligation,
            ..
        } => {
            collect_path(path, &mut input_values, safety_obligations);
            input_values.push(*value);
            if let Some(obligation) = range_obligation {
                safety_obligations.push(*obligation);
            }
        }
        OperationKind::ByteSequenceStore {
            length, obligation, ..
        } => {
            input_values.push(*length);
            safety_obligations.push(*obligation);
        }
        OperationKind::StructuralByteSequenceFieldStore {
            path,
            length,
            obligation,
            ..
        } => {
            collect_path(path, &mut input_values, safety_obligations);
            input_values.push(*length);
            safety_obligations.push(*obligation);
        }
        OperationKind::StructuralByteViewFieldStore {
            path,
            predicate_obligation,
            ..
        } => {
            collect_path(path, &mut input_values, safety_obligations);
            if let Some(obligation) = predicate_obligation {
                safety_obligations.push(*obligation);
            }
        }
        OperationKind::StructuralByteSequenceFieldRead {
            path,
            index,
            obligation,
            ..
        } => {
            collect_path(path, &mut input_values, safety_obligations);
            input_values.push(*index);
            safety_obligations.push(*obligation);
        }
        OperationKind::StoreStructuralField { path, value, .. } => {
            collect_path(path, &mut input_values, safety_obligations);
            collect_structural_arg(value, &mut input_values, safety_obligations);
        }
        OperationKind::EstablishScalarCase { fields, .. } => {
            for field in fields {
                input_values.push(field.value);
                if let Some(obligation) = field.range_obligation {
                    safety_obligations.push(obligation);
                }
            }
        }
        OperationKind::EstablishStructuralCase { fields, .. }
        | OperationKind::EstablishRecord { fields } => {
            for initializer in fields {
                match &initializer.value {
                    RecordFieldValue::Uninitialized => {}
                    RecordFieldValue::PendingScalar { value } => input_values.push(*value),
                    RecordFieldValue::Scalar {
                        value,
                        range_obligation,
                    } => {
                        input_values.push(*value);
                        if let Some(obligation) = range_obligation {
                            safety_obligations.push(*obligation);
                        }
                    }
                    RecordFieldValue::Structural(argument) => {
                        collect_structural_arg(argument, &mut input_values, safety_obligations);
                    }
                }
            }
        }
        OperationKind::TransformContent {
            source, parents, ..
        } => {
            collect_structural_arg(source, &mut input_values, safety_obligations);
            for parent in parents {
                collect_structural_arg(parent, &mut input_values, safety_obligations);
            }
        }
        OperationKind::EstablishByteSequenceConcatenation {
            left,
            right,
            capacity_obligation,
        } => {
            collect_byte_seq_operand(left, &mut input_values, safety_obligations);
            collect_byte_seq_operand(right, &mut input_values, safety_obligations);
            safety_obligations.push(*capacity_obligation);
        }
        OperationKind::ByteSequenceRead {
            source,
            index,
            obligation,
            ..
        } => {
            collect_structural_arg(source, &mut input_values, safety_obligations);
            input_values.push(*index);
            safety_obligations.push(*obligation);
        }
        OperationKind::ByteSequenceWrite {
            destination,
            index,
            value,
            obligation,
            ..
        } => {
            collect_structural_arg(destination, &mut input_values, safety_obligations);
            input_values.push(*index);
            input_values.push(*value);
            safety_obligations.push(*obligation);
        }
        OperationKind::ByteSequenceSubslice {
            source,
            start,
            end,
            obligation,
            ..
        }
        | OperationKind::ElementViewSubslice {
            source,
            start,
            end,
            obligation,
            ..
        } => {
            collect_structural_arg(source, &mut input_values, safety_obligations);
            input_values.push(*start);
            input_values.push(*end);
            safety_obligations.push(*obligation);
        }
        OperationKind::ByteSequencePredicate { operand, .. } => {
            collect_byte_seq_operand(operand, &mut input_values, safety_obligations);
        }
        OperationKind::ByteSequenceEqual { left, right } => {
            collect_byte_seq_operand(left, &mut input_values, safety_obligations);
            collect_byte_seq_operand(right, &mut input_values, safety_obligations);
        }
        OperationKind::EstablishElementView { source, region, .. }
        | OperationKind::EstablishMutableElementView { source, region, .. } => {
            collect_structural_arg(source, &mut input_values, safety_obligations);
            match region {
                ElementViewRegion::WholeCollection => {}
                ElementViewRegion::WholeRepresentation { obligation, .. } => {
                    safety_obligations.push(*obligation);
                }
                ElementViewRegion::RepresentationBytes {
                    start,
                    end,
                    obligation,
                } => {
                    input_values.push(*start);
                    input_values.push(*end);
                    safety_obligations.push(*obligation);
                }
            }
        }
        OperationKind::ElementViewRead {
            source,
            index,
            obligation,
            path,
            ..
        } => {
            collect_structural_arg(source, &mut input_values, safety_obligations);
            collect_path(path, &mut input_values, safety_obligations);
            input_values.push(*index);
            safety_obligations.push(*obligation);
        }
        OperationKind::ElementViewFixedArray {
            source, obligation, ..
        } => {
            collect_structural_arg(source, &mut input_values, safety_obligations);
            safety_obligations.push(*obligation);
        }
        OperationKind::ElementViewWrite {
            destination,
            path,
            index,
            value,
            obligation,
            ..
        } => {
            collect_structural_arg(destination, &mut input_values, safety_obligations);
            collect_path(path, &mut input_values, safety_obligations);
            input_values.push(*index);
            input_values.push(*value);
            safety_obligations.push(*obligation);
        }
        OperationKind::CallMachine {
            callee,
            arguments,
            structural_arguments,
            requirement_obligations,
            ..
        } => {
            _is_call = true;
            input_values.push(*callee);
            input_values.extend_from_slice(arguments);
            for argument in structural_arguments {
                collect_structural_arg(argument, &mut input_values, safety_obligations);
            }
            safety_obligations.extend_from_slice(requirement_obligations);
        }
        OperationKind::Call {
            arguments,
            requirement_obligations,
            ..
        } => {
            _is_call = true;
            input_values.extend_from_slice(arguments);
            safety_obligations.extend_from_slice(requirement_obligations);
        }
        OperationKind::CallUnit {
            arguments,
            structural_arguments,
            requirement_obligations,
            ..
        }
        | OperationKind::CallStructuralScalar {
            arguments,
            structural_arguments,
            requirement_obligations,
            ..
        }
        | OperationKind::BoundaryCall {
            arguments,
            structural_arguments,
            requirement_obligations,
            ..
        } => {
            _is_call = true;
            input_values.extend_from_slice(arguments);
            for argument in structural_arguments {
                collect_structural_arg(argument, &mut input_values, safety_obligations);
            }
            safety_obligations.extend_from_slice(requirement_obligations);
        }
        OperationKind::CallStructuralWithScalarArguments {
            arguments,
            structural_arguments,
            requirement_obligations,
            selected_evidence,
            ..
        } => {
            _is_call = true;
            input_values.extend_from_slice(arguments);
            for argument in structural_arguments {
                collect_structural_arg(argument, &mut input_values, safety_obligations);
            }
            safety_obligations.extend_from_slice(requirement_obligations);
            for evidence in selected_evidence {
                for substitution in &evidence.argument_substitutions {
                    if let Some(path) = &substitution.structural_path {
                        collect_path(path, &mut input_values, safety_obligations);
                    }
                }
            }
        }
        OperationKind::CallStructural {
            structural_arguments,
            requirement_obligations,
            selected_evidence,
            ..
        } => {
            _is_call = true;
            for argument in structural_arguments {
                collect_structural_arg(argument, &mut input_values, safety_obligations);
            }
            safety_obligations.extend_from_slice(requirement_obligations);
            for evidence in selected_evidence {
                for substitution in &evidence.argument_substitutions {
                    if let Some(path) = &substitution.structural_path {
                        collect_path(path, &mut input_values, safety_obligations);
                    }
                }
            }
        }
        OperationKind::RegisterAccess { event, .. } => match event {
            RegisterAccessEvent::CpuPause
            | RegisterAccessEvent::CpuNop
            | RegisterAccessEvent::PrefetchRead { .. }
            | RegisterAccessEvent::ProcessorHalt
            | RegisterAccessEvent::SwapGsBase
            | RegisterAccessEvent::SoftwareInterrupt { .. }
            | RegisterAccessEvent::MemoryFence { .. }
            | RegisterAccessEvent::InterruptControl { .. }
            | RegisterAccessEvent::Read { .. }
            | RegisterAccessEvent::CpuFeatureProbe(_)
            | RegisterAccessEvent::TimeStampCounterRead => {}
            RegisterAccessEvent::Write { value, .. } => input_values.push(*value),
            RegisterAccessEvent::PortRead { port }
            | RegisterAccessEvent::PortRead16 { port }
            | RegisterAccessEvent::PortRead32 { port } => input_values.push(*port),
            RegisterAccessEvent::PortWrite { port, value }
            | RegisterAccessEvent::PortWrite16 { port, value }
            | RegisterAccessEvent::PortWrite32 { port, value } => {
                input_values.push(*port);
                input_values.push(*value);
            }
            RegisterAccessEvent::ModelSpecificRead { index }
            | RegisterAccessEvent::ModelSpecificEntryWrite { index, .. } => {
                input_values.push(*index);
            }
            RegisterAccessEvent::ModelSpecificWrite { index, value } => {
                input_values.push(*index);
                input_values.push(*value);
            }
        },
        OperationKind::FloatResultPolicy { policy } => match policy {
            FloatResultPolicy::Trapping { raw_result } => {
                input_values.push(*raw_result);
                requires_runtime_trap = true;
            }
            FloatResultPolicy::Saturating {
                raw_result,
                eligible,
            } => {
                input_values.push(*raw_result);
                input_values.push(*eligible);
            }
        },
        OperationKind::IeeeFloatCompare { left, right, .. }
        | OperationKind::BooleanEqual { left, right }
        | OperationKind::IntegerEqual { left, right }
        | OperationKind::IntegerLessThan { left, right }
        | OperationKind::IntegerLessOrEqual { left, right }
        | OperationKind::IntegerBitwiseAnd { left, right }
        | OperationKind::IntegerBitwiseOr { left, right }
        | OperationKind::IntegerBitwiseXor { left, right }
        | OperationKind::WrappingIntegerAdd { left, right }
        | OperationKind::SaturatingIntegerAdd { left, right }
        | OperationKind::WrappingIntegerSubtract { left, right }
        | OperationKind::SaturatingIntegerSubtract { left, right }
        | OperationKind::WrappingIntegerMultiply { left, right }
        | OperationKind::SaturatingIntegerMultiply { left, right } => {
            input_values.push(*left);
            input_values.push(*right);
        }
        OperationKind::WrappingIntegerShiftLeft { value, count }
        | OperationKind::WrappingIntegerShiftRight { value, count } => {
            input_values.push(*value);
            input_values.push(*count);
        }
        OperationKind::ExactIntegerShiftLeft {
            value,
            count,
            obligation,
        }
        | OperationKind::ExactIntegerShiftRight {
            value,
            count,
            obligation,
        } => {
            input_values.push(*value);
            input_values.push(*count);
            safety_obligations.push(*obligation);
        }
        OperationKind::ExactIntegerAdd {
            left,
            right,
            obligation,
        }
        | OperationKind::ExactIntegerSubtract {
            left,
            right,
            obligation,
        }
        | OperationKind::ExactIntegerMultiply {
            left,
            right,
            obligation,
        }
        | OperationKind::ExactIntegerDivide {
            left,
            right,
            obligation,
        }
        | OperationKind::ExactIntegerRemainder {
            left,
            right,
            obligation,
        }
        | OperationKind::WrappingIntegerDivide {
            left,
            right,
            obligation,
        }
        | OperationKind::WrappingIntegerRemainder {
            left,
            right,
            obligation,
        }
        | OperationKind::SaturatingIntegerDivide {
            left,
            right,
            obligation,
        }
        | OperationKind::SaturatingIntegerRemainder {
            left,
            right,
            obligation,
        } => {
            input_values.push(*left);
            input_values.push(*right);
            safety_obligations.push(*obligation);
        }
        OperationKind::ScalarRepresentationView {
            operand,
            landing_obligation,
        } => {
            input_values.push(*operand);
            if let Some(obligation) = landing_obligation {
                safety_obligations.push(*obligation);
            }
        }
        OperationKind::NearestIeeeFloatFusedMultiplyAdd {
            left,
            right,
            addend,
        } => {
            input_values.push(*left);
            input_values.push(*right);
            input_values.push(*addend);
        }
        OperationKind::BooleanNot { operand }
        | OperationKind::IntegerBitwiseNot { operand }
        | OperationKind::IntegerBitOp { operand, .. }
        | OperationKind::IntegerWiden { operand } => {
            input_values.push(*operand);
        }
        OperationKind::IntegerExactCast {
            operand,
            obligation,
        } => {
            input_values.push(*operand);
            safety_obligations.push(*obligation);
        }
        OperationKind::TrappingInteger { operation } => {
            requires_runtime_trap = true;
            match operation {
                TrappingIntegerOperation::Add { left, right }
                | TrappingIntegerOperation::Subtract { left, right }
                | TrappingIntegerOperation::Multiply { left, right }
                | TrappingIntegerOperation::Divide { left, right }
                | TrappingIntegerOperation::Remainder { left, right } => {
                    input_values.push(*left);
                    input_values.push(*right);
                }
                TrappingIntegerOperation::ShiftLeft { value, count }
                | TrappingIntegerOperation::ShiftRight { value, count } => {
                    input_values.push(*value);
                    input_values.push(*count);
                }
                TrappingIntegerOperation::Convert { operand } => {
                    input_values.push(*operand);
                }
            }
        }
        OperationKind::AtomicAccess {
            path,
            event,
            resident_obligation,
            ..
        } => {
            collect_path(path, &mut input_values, safety_obligations);
            match event {
                AtomicAccessEvent::Load { .. } => {}
                AtomicAccessEvent::Store { value, .. } | AtomicAccessEvent::Swap { value, .. } => {
                    input_values.push(*value);
                }
                AtomicAccessEvent::ReadModifyWrite { operand, .. } => {
                    input_values.push(*operand);
                }
                AtomicAccessEvent::CompareExchange {
                    expected,
                    replacement,
                    ..
                }
                | AtomicAccessEvent::CompareExchangeOnce {
                    expected,
                    replacement,
                    ..
                } => {
                    input_values.push(*expected);
                    input_values.push(*replacement);
                }
            }
            if let Some(obligation) = resident_obligation {
                safety_obligations.push(*obligation);
            }
        }
    }

    let _ = (&input_values, _is_call, _is_constant);
    (result_value, requires_runtime_trap)
}

/// Pre-extracted verification summary for one Section 6 `PSIALN\0\0` seal.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LedgerSealRecord {
    pub machine_id: u64,
    pub obligation_id: u32,
    pub cert_index: u32,
    pub intact: bool,
}

/// Compact, standalone checked-`.psi` verification index retained past the
/// compiler's phase-boundary `TerminalModule` compaction so Native PCC never
/// re-inflates the full unpacked `TerminalModule` during emission.
#[derive(Debug, Clone)]
pub struct PsiVerificationIndex {
    identity: terminal_psi::TerminalPsiIdentity,
    machines: Arc<[PsiMachineSummary]>,
    ledger_seals: Arc<[LedgerSealRecord]>,
    published_evidence: Option<Arc<EvidenceSeals>>,
    published_seals_sorted: bool,
}

impl PsiVerificationIndex {
    pub fn from_artifact(artifact: &CanonicalTerminalArtifact) -> Result<Self, NativePccError> {
        Self::from_admitted_program_with(
            artifact,
            std::iter::empty(),
            &native_pcc_witness::SerialExecutor,
        )
    }

    pub fn from_artifact_with<Executor: native_pcc_witness::ParallelExecutor>(
        artifact: &CanonicalTerminalArtifact,
        executor: &Executor,
    ) -> Result<Self, NativePccError> {
        Self::from_admitted_program_with(artifact, std::iter::empty(), executor)
    }

    /// Consume the direct-only roster from the checked deployment scope. Standalone
    /// verification has no such permission. Never take ABI overrides from a witness.
    pub fn from_admitted_program(
        artifact: &CanonicalTerminalArtifact,
        direct_only: impl Iterator<Item = MachineId>,
    ) -> Result<Self, NativePccError> {
        Self::from_admitted_program_with(artifact, direct_only, &native_pcc_witness::SerialExecutor)
    }

    /// Parallel equivalent of [`Self::from_admitted_program`] dispatching
    /// independent per-machine summary extraction and Section 6 ledger decoding
    /// onto the caller's existing worker pool via `ParallelExecutor`.
    pub fn from_admitted_program_with<Executor: native_pcc_witness::ParallelExecutor>(
        artifact: &CanonicalTerminalArtifact,
        direct_only: impl Iterator<Item = MachineId>,
        executor: &Executor,
    ) -> Result<Self, NativePccError> {
        // A saved program needs the decoded Section 6 commitment even if
        // every witness row claims a static discharge or a hardware trap.
        // Local source compilation has the checked program in memory.
        if !artifact.closed_module().is_locally_built() && artifact.proof_ledger().is_none() {
            return Err(NativePccError::MissingProofLedger);
        }
        let identity = artifact.view().identity();
        let semantic_module = artifact.semantic_module();
        let source_machines = semantic_module.machines.as_slice();
        let worker_count = executor.workers();
        let effective_workers = worker_count.clamp(1, source_machines.len().max(1));
        let mut machines: Vec<PsiMachineSummary> =
            if effective_workers <= 1 || source_machines.len() < 64 {
                source_machines
                    .iter()
                    .map(PsiMachineSummary::extract)
                    .collect()
            } else {
                let total_weight: usize = source_machines
                    .iter()
                    .map(|machine| machine.blocks.len().max(1))
                    .sum();
                let target_weight = total_weight.div_ceil(effective_workers).max(1);
                let mut jobs: Vec<(std::ops::Range<usize>, Vec<PsiMachineSummary>)> =
                    Vec::with_capacity(effective_workers);
                let mut start = 0usize;
                let mut acc = 0usize;
                for (index, machine) in source_machines.iter().enumerate() {
                    acc += machine.blocks.len().max(1);
                    if acc >= target_weight && jobs.len() + 1 < effective_workers {
                        jobs.push((start..index + 1, Vec::new()));
                        start = index + 1;
                        acc = 0;
                    }
                }
                if start < source_machines.len() {
                    jobs.push((start..source_machines.len(), Vec::new()));
                }
                executor.for_each_indexed(&mut jobs, |_, (range, out)| {
                    *out = source_machines[range.clone()]
                        .iter()
                        .map(PsiMachineSummary::extract)
                        .collect();
                });
                let mut merged = Vec::with_capacity(source_machines.len());
                for (_, part) in jobs {
                    merged.extend(part);
                }
                merged
            };
        if machines.len() > 1 && !machines.is_sorted_by_key(|row| row.machine_id) {
            machines.sort_unstable_by_key(|row| row.machine_id);
        }

        for machine in direct_only {
            if let Ok(position) = machines.binary_search_by_key(&machine, |row| row.machine_id) {
                machines[position].direct_only = true;
            }
        }
        let mut ledger_seals = Vec::new();
        if let Some(ledger) = artifact.proof_ledger() {
            let slot_count = ledger.machine_count();
            let ledger_workers = worker_count.clamp(1, slot_count.max(1));
            if ledger_workers <= 1 || slot_count < 64 {
                for slot in 0..slot_count {
                    let seals = ledger
                        .decode_machine_seals(slot)
                        .ok_or(NativePccError::ArtifactDecode)?;
                    for (certificate_index, seal) in seals.iter().enumerate() {
                        ledger_seals.push(LedgerSealRecord {
                            machine_id: seal.machine.get(),
                            obligation_id: u32::try_from(seal.obligation.get())
                                .map_err(|_| NativePccError::ArtifactDecode)?,
                            cert_index: u32::try_from(certificate_index)
                                .map_err(|_| NativePccError::ArtifactDecode)?,
                            intact: matches!(seal.intact(), Ok(true)),
                        });
                    }
                }
            } else {
                let slots_per_worker = slot_count.div_ceil(ledger_workers);
                let mut jobs: Vec<(
                    std::ops::Range<usize>,
                    Result<Vec<LedgerSealRecord>, NativePccError>,
                )> = Vec::with_capacity(ledger_workers);
                let mut start = 0usize;
                while start < slot_count {
                    let end = (start + slots_per_worker).min(slot_count);
                    jobs.push((start..end, Ok(Vec::new())));
                    start = end;
                }
                executor.for_each_indexed(&mut jobs, |_, (range, out)| {
                    let mut local = Vec::new();
                    for slot in range.clone() {
                        let Some(seals) = ledger.decode_machine_seals(slot) else {
                            *out = Err(NativePccError::ArtifactDecode);
                            return;
                        };
                        for (certificate_index, seal) in seals.iter().enumerate() {
                            let Ok(obligation_id) = u32::try_from(seal.obligation.get()) else {
                                *out = Err(NativePccError::ArtifactDecode);
                                return;
                            };
                            let Ok(cert_index) = u32::try_from(certificate_index) else {
                                *out = Err(NativePccError::ArtifactDecode);
                                return;
                            };
                            local.push(LedgerSealRecord {
                                machine_id: seal.machine.get(),
                                obligation_id,
                                cert_index,
                                intact: matches!(seal.intact(), Ok(true)),
                            });
                        }
                    }
                    *out = Ok(local);
                });
                for (_, part) in jobs {
                    ledger_seals.extend(part?);
                }
            }
            ledger_seals
                .sort_unstable_by_key(|row| (row.machine_id, row.obligation_id, row.cert_index));
        }

        let published_evidence = artifact.published_evidence().cloned();
        let published_seals_sorted = published_evidence.as_ref().is_some_and(|published| {
            published.seals.as_slice().windows(2).all(|pair| {
                (pair[0].machine, pair[0].obligation) < (pair[1].machine, pair[1].obligation)
            })
        });

        Ok(Self {
            identity,
            machines: Arc::from(machines),
            ledger_seals: Arc::from(ledger_seals),
            published_evidence,
            published_seals_sorted,
        })
    }

    pub const fn identity(&self) -> terminal_psi::TerminalPsiIdentity {
        self.identity
    }

    pub fn machine(&self, machine_id: MachineId) -> Option<&PsiMachineSummary> {
        let index = self
            .machines
            .binary_search_by_key(&machine_id, |entry| entry.machine_id)
            .ok()?;
        self.machines.get(index)
    }

    pub fn has_any_seals_for_machine(&self, machine: MachineId) -> bool {
        let raw_machine = machine.get();
        if !self.ledger_seals.is_empty() {
            let index = self
                .ledger_seals
                .partition_point(|row| row.machine_id < raw_machine);
            if self
                .ledger_seals
                .get(index)
                .is_some_and(|row| row.machine_id == raw_machine)
            {
                return true;
            }
        }
        if let Some(published) = &self.published_evidence {
            let seals = published.seals.as_slice();
            if self.published_seals_sorted {
                let index = seals.partition_point(|seal| seal.machine < machine);
                return seals.get(index).is_some_and(|seal| seal.machine == machine);
            }
            if seals.iter().any(|seal| seal.machine == machine) {
                return true;
            }
        }
        false
    }

    pub fn verify_certificate(
        &self,
        machine: MachineId,
        obligation: ObligationId,
        cert_index: u32,
    ) -> Result<bool, CertificateSealError> {
        let raw_machine = machine.get();
        if !self.ledger_seals.is_empty()
            && let Ok(obl_u32) = u32::try_from(obligation.get())
        {
            if cert_index != u32::MAX
                && let Ok(index) = self
                    .ledger_seals
                    .binary_search_by_key(&(raw_machine, obl_u32, cert_index), |row| {
                        (row.machine_id, row.obligation_id, row.cert_index)
                    })
            {
                return if self.ledger_seals[index].intact {
                    Ok(true)
                } else {
                    Err(CertificateSealError)
                };
            }
            let start = self.ledger_seals.partition_point(|row| {
                (row.machine_id, row.obligation_id) < (raw_machine, obl_u32)
            });
            if let Some(row) = self.ledger_seals.get(start)
                && row.machine_id == raw_machine
                && row.obligation_id == obl_u32
            {
                return if row.intact {
                    Ok(true)
                } else {
                    Err(CertificateSealError)
                };
            }
        }
        if let Some(published) = &self.published_evidence {
            if published.module != self.identity {
                return Err(CertificateSealError);
            }
            if let Some(found) = lookup_seal(
                published.seals.as_slice(),
                machine,
                obligation,
                cert_index,
                self.published_seals_sorted,
            ) {
                return match found.intact() {
                    Ok(true) => Ok(true),
                    Ok(false) | Err(_) => Err(CertificateSealError),
                };
            }
        }
        Ok(false)
    }
}

fn lookup_seal(
    seals: &[ObligationEvidenceSeal],
    machine: MachineId,
    obligation: ObligationId,
    cert_index: u32,
    known_sorted: bool,
) -> Option<&ObligationEvidenceSeal> {
    if cert_index != u32::MAX
        && let Some(candidate) = seals.get(cert_index as usize)
        && candidate.machine == machine
        && candidate.obligation == obligation
    {
        return Some(candidate);
    }
    if known_sorted {
        let index = seals
            .binary_search_by_key(&(machine, obligation), |seal| {
                (seal.machine, seal.obligation)
            })
            .ok()?;
        return seals.get(index);
    }
    seals
        .iter()
        .find(|seal| seal.machine == machine && seal.obligation == obligation)
}
