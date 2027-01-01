// Resumable Terminal Psi execution engine: step dispatch loop, capability
// preflight, processor-state operations, atomic and scalar evaluation, and
// content transformations.
//
// `resume_with_components` is the single entry point for stepping a live
// `TerminalExecution`. On the first resume it closes entry storage and
// captures entry reference backings; on any error it wraps the failure in
// `ExecutionSite` and latches it into `self.failure` so subsequent resumes
// cannot step past a broken invariant. Inside `resume_operations`, every
// admitted program executes through ONE flat compiled bytecode loop
// (`resume_compiled_operations`): hot straight-line scalar and flat
// record/array opcodes run inline (with block-level deferred metering when
// headroom suffices) and complete without bailing out, while cold compiled
// opcodes, `CompiledOp::Cold` operations (custody, atomics, effects, views,
// capabilities, waits), and cold terminators dispatch directly to outlined
// `#[cold] #[inline(never)]` handlers from the same loop. Uncompiled mutable
// `ProgramStorage::Fixture` tests are strictly `#[cfg(test)]`-gated.

// Scope boundary: this module owns the step loop, block/terminator dispatch,
// and direct operation execution. Call-frame suspension, argument binding, and
// boundary-call custody live in `instructions/calls/`; runtime storage tables
// live in `storage/`; and bytecode lowering lives in `instructions/vm/`.

// Provenance: cursor restoration and `DispatchBlock` mismatch tests live in
// `cursor_tests.rs`; capability preflight and modeled processor-state tests
// live in `capabilities/tests.rs`.

#[path = "operations/atomic_operations.rs"]
pub(crate) mod atomic_operations;
#[path = "capabilities/capabilities.rs"]
pub(crate) mod capabilities;
#[path = "operations/content_transformations.rs"]
pub(crate) mod content_transformations;
#[path = "operations/native_code_layouts.rs"]
pub(crate) mod native_code_layouts;
#[path = "scalar_operations/scalar_operations.rs"]
pub(crate) mod scalar_operations;

#[cfg(test)]
#[path = "runtime/cursor.rs"]
mod cursor;

pub(crate) fn validate_projected_operation(
    original: &terminal_psi::Operation,
    selected: &terminal_psi::Operation,
) -> Result<(), TerminalInterpretError> {
    projected::validate(original, selected)
}
#[path = "runtime/dispatch.rs"]
mod dispatch;
#[path = "runtime/processor_state.rs"]
mod processor_state;
#[path = "operations/projected.rs"]
mod projected;
#[path = "runtime/startup.rs"]
mod startup;

#[cfg(test)]
mod cursor_tests;

use crate::boundary::effects::original_storage::{OriginalByteCell, OriginalStorageAllocation};
use crate::boundary::effects::{TerminalEffect, TerminalEffectHandler, TerminalRuntimeSupplies};
use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::results::meter_status;
use crate::boundary::results::{TerminalCrash, TerminalExecutionResult, TerminalExecutionStatus};
use crate::boundary::structural_inputs::TerminalEstablishedErasedField;
use crate::boundary::structural_inputs::access_views::{
    AccessViewOccurrence, establish_access_view_inputs,
};
use crate::boundary::structural_inputs::byte_arrays::storage::StructuralByteArrayStorage;
use crate::boundary::structural_inputs::case_membership::StructuralCaseContents;
use crate::boundary::values::{
    StructuralByteSequenceRuntimeField, StructuralRuntimePlace, StructuralScalarRuntimeField,
};
use crate::boundary::values::{TerminalScalarValue, TerminalStructuralValue};
use crate::embedding::instance::{ComponentBindings, TerminalProcessExitAdmission};
use crate::embedding::program::ProgramDeclarations;
use crate::engine::custody::{
    bind_affine_frontier, bind_arguments, bind_entry_claims, bind_structural_arguments,
};
use crate::storage::activation_storage::RuntimeActivationStorage;
use crate::storage::byte_sequences::binding::ByteSequenceBinding;
use crate::storage::provider_storage::RuntimeProviderStorage;
use crate::storage::reference::{AggregateBacking, ReferenceReferent};
use crate::storage::runtime_rows::{DensePlaceRows, LocalAccount, RuntimeRows};
use crate::storage::scalar_array::initialization::ArrayInitialization;
use crate::storage::scalar_storage::ScalarStorageRows;
use crate::storage::structural_identities::LocalStructuralIdentities;
use crate::storage::structural_storage::HostStructuralPayload;
use build_model::accounting::{EvaluationInvocationAccount, EvaluationStorageLease};
use semantic_vocabulary::{
    BlockId, BoundaryMachineId, ClaimId, EdgeId, IntegerType, IntegerValue, MachineId, PlaceId,
    StructuralTypeId, ValueId,
};
use terminal_psi::{
    StructuralAffineDiscard, StructuralMultiplicity, StructuralOperationResult,
    StructuralPathSegment, StructuralTypeDeclaration, TerminalAccessViewInput, Terminator,
};
use terminal_work::ExecutionMeter;

#[path = "runtime/state.rs"]
mod state;
pub use state::TerminalExecution;
pub(crate) use state::{
    CleanupContinuation, CompletedReturn, FailedReturn, LiveClaim, OperationFlow,
    ResultClaimOrigin, SuspendedCall, SuspendedCallResult, TerminatorFlow, dispatched_operation,
    frame_field_mut, operation_kind,
};

use terminal_psi::OperationKind;

macro_rules! dispatch_operations {
    (
        $receiver:ident, $operation:ident, $kind:expr;
        literal { $( $pat:pat => $body:block )* }
        dispatch { $( $($variant:ident)|+ => $tail:ident $method:ident ),* $(,)? }
    ) => {
        match $kind {
            $( $pat => $body )*
            $(
                $( OperationKind::$variant { .. } )|+ => {
                    dispatch_operations!(@body $receiver, $operation, $tail, $method)
                }
            )*
        }
    };
    ( @body $receiver:ident, $operation:ident, advance, $method:ident ) => {
        {
            $receiver.$method($operation)?;
            OperationFlow::Advance
        }
    };
    ( @body $receiver:ident, $operation:ident, flow, $method:ident ) => {
        {
            $receiver.$method($operation)?
        }
    };
}

impl<H: TerminalEffectHandler> crate::embedding::instance::CertifiedStep<'_, '_, '_, H> {
    pub(crate) fn dispatch(
        self,
        meter: &mut (impl ExecutionMeter + ?Sized),
    ) -> Result<TerminalExecutionStatus, TerminalInterpretError> {
        let (execution, handler, components) = self.into_parts();
        execution.resume_with_components(meter, handler, components)
    }
}

impl<'artifact> TerminalExecution<'artifact> {
    // Instruction fixtures exercise individual operations on synthetic
    // frames. No production or integration-test build exports this entry.
    #[cfg(test)]
    pub(crate) fn resume(
        &mut self,
        meter: &mut (impl ExecutionMeter + ?Sized),
        handler: &mut impl TerminalEffectHandler,
    ) -> Result<TerminalExecutionStatus, TerminalInterpretError> {
        self.resume_with_components(meter, handler, &mut ComponentBindings::new())
    }

    fn resume_with_components(
        &mut self,
        meter: &mut (impl ExecutionMeter + ?Sized),
        handler: &mut impl TerminalEffectHandler,
        components: &mut ComponentBindings<'_, 'artifact>,
    ) -> Result<TerminalExecutionStatus, TerminalInterpretError> {
        if let Some(failure) = &self.failure {
            return Err(failure.clone());
        }
        let entry_capture = if self.entry_storage_open {
            self.entry_storage_open = false;
            self.capture_entry_reference_backings()
        } else {
            Ok(())
        };
        let outcome = entry_capture
            .and_then(|()| self.resume_operations(meter, handler, components))
            .map_err(|error| {
                let operation = self
                    .program
                    .machine_body(self.current_machine)
                    .and_then(|body| body.operation_at_block_id(self.current, self.next_operation));
                TerminalInterpretError::ExecutionSite {
                    machine: self.current_machine,
                    block: self.current,
                    operation: operation.as_ref().map(|operation| operation.id),
                    operation_tag: operation.as_ref().map(|operation| {
                        terminal_semantics::OperationSemanticTag::for_operation(&operation.kind)
                    }),
                    cause: std::sync::Arc::new(error),
                }
            });
        if let Err(error) = &outcome {
            self.failure = Some(error.clone());
        }
        outcome
    }

    // A slot locates a grant. Only its owner can authorize this exact
    // program, simulated process domain, public requirement and outcome.
    pub(crate) fn admits_external_completion(
        &self,
        demand: crate::engine::capabilities::TerminalExternalCompletionDemand,
    ) -> bool {
        self.external_bindings
            .get(&demand.boundary)
            .is_some_and(|admission| {
                admission.answers(
                    self.program.identity.semantic(),
                    self.process_domain.as_ref(),
                    demand,
                )
            })
    }

    fn resume_operations(
        &mut self,
        meter: &mut (impl ExecutionMeter + ?Sized),
        handler: &mut impl TerminalEffectHandler,
        components: &mut ComponentBindings<'_, 'artifact>,
    ) -> Result<TerminalExecutionStatus, TerminalInterpretError> {
        if let Some(completion) = &self.external_completion {
            return Ok(TerminalExecutionStatus::ExternalCompletion(
                completion.clone(),
            ));
        }
        if self.result.is_some() {
            self.retire_access_view_occurrences();
            let result = self.result.clone().expect("checked above");
            return Ok(TerminalExecutionStatus::Complete(result));
        }
        if let Some(crash) = &self.crash {
            return Ok(TerminalExecutionStatus::Crashed(crash.clone()));
        }

        if !self.external_demands.is_empty() {
            let missing = self
                .external_demands
                .iter()
                .copied()
                .filter(|demand| !self.admits_external_completion(*demand))
                .collect::<Vec<_>>();
            if !missing.is_empty() {
                return Err(TerminalInterpretError::UnboundExternalCompletions { missing });
            }
        }

        if let Some(finished_slot) = self.draining_tail_returns {
            if let Some(status) = self.drain_tail_return_edges(finished_slot, meter)? {
                return Ok(status);
            }
            self.draining_tail_returns = None;
        }

        let program = std::sync::Arc::clone(&self.program);
        #[cfg(test)]
        if program.compiled().is_none() {
            return self.resume_fixture_operations(&program, meter, handler, components);
        }
        self.resume_compiled_operations(&program, meter, handler, components)
    }

    /// Single flat compiled bytecode execution loop for every admitted program.
    ///
    /// Executes hot straight-line scalar and flat record/array opcodes inline
    /// (batching block/edge work charges when deferred headroom suffices), and
    /// dispatches all cold compiled opcodes, `CompiledOp::Cold` general
    /// operations, returns, and cold terminators to outlined `#[cold]` handlers
    /// directly from this loop with zero mid-block fallback shuttles.
    fn resume_compiled_operations(
        &mut self,
        program: &std::sync::Arc<crate::embedding::program::AdmittedTerminalProgram<'artifact>>,
        meter: &mut (impl ExecutionMeter + ?Sized),
        handler: &mut impl TerminalEffectHandler,
        components: &mut ComponentBindings<'_, 'artifact>,
    ) -> Result<TerminalExecutionStatus, TerminalInterpretError> {
        const MAX_DEFERRED_BLOCKS: usize = 128;

        #[cold]
        #[inline(never)]
        fn flush_deferred_work(
            meter: &mut (impl terminal_work::ExecutionMeter + ?Sized),
            machine_code: &crate::instructions::vm::CompiledMachine,
            deferred_blocks: &mut [u32; MAX_DEFERRED_BLOCKS],
            deferred_edges: &mut [u32; MAX_DEFERRED_BLOCKS * 2],
            deferred_total: &mut u64,
        ) {
            if *deferred_total == 0 {
                return;
            }
            meter.commit_deferred_total(*deferred_total);
            *deferred_total = 0;
            let block_len = machine_code.blocks.len().min(MAX_DEFERRED_BLOCKS);
            for (bidx, count) in deferred_blocks[..block_len].iter_mut().enumerate() {
                if *count != 0 {
                    let executions = u64::from(*count);
                    *count = 0;
                    let blk = &machine_code.blocks[bidx];
                    for &(op_id, op_units) in blk.ops.slice(&machine_code.pools.op_charge_sites) {
                        meter.attribute_deferred_operation(op_id, op_units, executions);
                    }
                }
            }
            for (bidx, pair) in deferred_edges[..block_len * 2]
                .as_chunks_mut::<2>()
                .0
                .iter_mut()
                .enumerate()
            {
                let first_count = pair[0];
                let second_count = pair[1];
                if first_count != 0 || second_count != 0 {
                    pair[0] = 0;
                    pair[1] = 0;
                    match &machine_code.blocks[bidx].terminator {
                        crate::instructions::vm::CompiledTerminator::FastJump(edge) => {
                            if first_count != 0 {
                                meter.attribute_deferred_edge(
                                    edge.edge,
                                    edge.edge_units,
                                    u64::from(first_count),
                                );
                            }
                        }
                        crate::instructions::vm::CompiledTerminator::FastConditional {
                            when_true,
                            when_false,
                            ..
                        } => {
                            if first_count != 0 {
                                meter.attribute_deferred_edge(
                                    when_true.edge,
                                    when_true.edge_units,
                                    u64::from(first_count),
                                );
                            }
                            if second_count != 0 {
                                meter.attribute_deferred_edge(
                                    when_false.edge,
                                    when_false.edge_units,
                                    u64::from(second_count),
                                );
                            }
                        }
                        crate::instructions::vm::CompiledTerminator::FastReturnUnit { .. }
                        | crate::instructions::vm::CompiledTerminator::FastReturnScalar {
                            ..
                        }
                        | crate::instructions::vm::CompiledTerminator::FastReturnStructural {
                            ..
                        }
                        | crate::instructions::vm::CompiledTerminator::Cold => {}
                    }
                }
            }
        }

        #[cold]
        #[inline(never)]
        fn charge_prefix_ops(
            meter: &mut (impl terminal_work::ExecutionMeter + ?Sized),
            charge_sites: &[(semantic_vocabulary::OperationId, u64)],
            up_to_inclusive: usize,
        ) -> Result<(), terminal_work::WorkMeterError> {
            for &(op_id, op_units) in &charge_sites[..=up_to_inclusive] {
                meter.charge_verified_operation(op_id, op_units)?;
            }
            Ok(())
        }

        let (_cur_machine, mut cur_body, mut machine_code, mut block_idx) =
            dispatch::resolve_compiled_block(program, self.current_machine, self.current)?;
        let mut pc = self.next_operation;
        let mut plain_env_clean = self.is_plain_fast_env();
        let mut transfers_clean = !self.has_pending_storage_transfers();
        let mut verified_place: Option<(
            semantic_vocabulary::PlaceId,
            semantic_vocabulary::StructuralTypeId,
            u64,
        )> = None;
        let mut deferred_blocks = [0u32; MAX_DEFERRED_BLOCKS];
        let mut deferred_edges = [0u32; MAX_DEFERRED_BLOCKS * 2];
        let mut deferred_total: u64 = 0;
        let mut deferred_headroom = if machine_code.blocks.len() <= MAX_DEFERRED_BLOCKS {
            meter.deferred_work_headroom()
        } else {
            None
        };

        'block_loop: loop {
            let compiled_block = &machine_code.blocks[block_idx];
            let pools = &machine_code.pools;
            let compiled_ops = compiled_block.ops.slice(&pools.ops);
            let charge_sites = compiled_block.ops.slice(&pools.op_charge_sites);
            let op_count = compiled_ops.len();

            if pc > op_count {
                if deferred_total != 0 {
                    flush_deferred_work(
                        meter,
                        machine_code,
                        &mut deferred_blocks,
                        &mut deferred_edges,
                        &mut deferred_total,
                    );
                }
                return Err(malformed());
            }

            let mut cold_hooks = self.awaiting_effect.is_some()
                || self.owned_step.is_some()
                || self.call_observations.is_some()
                || self.entry_results.is_some()
                || self.scalar_entry_checks.is_some();

            // Straight-line deferred-metering fast path: every op in the block
            // is a hot opcode that completes without bailing out, so one headroom
            // check covers the entire block.
            if pc == 0
                && !cold_hooks
                && !self.retired_storage_dirty
                && let Some(block_units) = compiled_block.straight_line_op_units
                && let Some(rem) = deferred_headroom
                && rem >= block_units
                && block_idx < MAX_DEFERRED_BLOCKS
                && deferred_blocks[block_idx] < u32::MAX
            {
                for (op_pc, compiled_op) in compiled_ops.iter().enumerate() {
                    if let Err(error) = self.execute_hot_compiled_op(
                        compiled_op,
                        crate::embedding::program::body_view::LazyOperation::new(
                            cur_body, block_idx, op_pc,
                        ),
                        &mut plain_env_clean,
                        &mut verified_place,
                    ) {
                        if deferred_total != 0 {
                            flush_deferred_work(
                                meter,
                                machine_code,
                                &mut deferred_blocks,
                                &mut deferred_edges,
                                &mut deferred_total,
                            );
                        }
                        let _ = charge_prefix_ops(meter, charge_sites, op_pc);
                        self.next_operation = op_pc;
                        return Err(error);
                    }
                }
                if block_units != 0 {
                    deferred_headroom = Some(rem - block_units);
                    deferred_total += block_units;
                    deferred_blocks[block_idx] += 1;
                }
                pc = op_count;
            } else if pc < op_count {
                if deferred_total != 0 {
                    flush_deferred_work(
                        meter,
                        machine_code,
                        &mut deferred_blocks,
                        &mut deferred_edges,
                        &mut deferred_total,
                    );
                }
                while pc < op_count {
                    let compiled_op = &compiled_ops[pc];
                    if !cold_hooks
                        && !self.retired_storage_dirty
                        && compiled_op.is_hot_straight_line()
                    {
                        let (op_id, op_units) = charge_sites[pc];
                        if let Err(error) = meter.charge_verified_operation(op_id, op_units) {
                            self.next_operation = pc;
                            return meter_status(error);
                        }
                        if let Err(error) = self.execute_hot_compiled_op(
                            compiled_op,
                            crate::embedding::program::body_view::LazyOperation::new(
                                cur_body, block_idx, pc,
                            ),
                            &mut plain_env_clean,
                            &mut verified_place,
                        ) {
                            self.next_operation = pc;
                            return Err(error);
                        }
                        pc += 1;
                        continue;
                    }
                    plain_env_clean = false;
                    transfers_clean = false;
                    verified_place = None;
                    let source_op = cur_body.operation_at(block_idx, pc).ok_or(malformed())?;
                    match self.execute_cold_compiled_step(
                        compiled_block,
                        compiled_op,
                        crate::embedding::program::body_view::LazyOperation::new(
                            cur_body, block_idx, pc,
                        ),
                        source_op.as_ref(),
                        pools,
                        pc,
                        op_count,
                        program,
                        meter,
                        handler,
                        components,
                    )? {
                        ColdStepOutcome::Advance => {
                            pc += 1;
                            self.next_operation = pc;
                            cold_hooks = self.awaiting_effect.is_some()
                                || self.owned_step.is_some()
                                || self.call_observations.is_some()
                                || self.entry_results.is_some()
                                || self.scalar_entry_checks.is_some();
                        }
                        ColdStepOutcome::EnterMachine { callee_idx } => {
                            cur_body = program
                                .machine_body_by_slot(callee_idx)
                                .ok_or(malformed())?;
                            machine_code = program.compiled_machine(callee_idx)?;
                            block_idx = machine_code.entry_block_idx;
                            pc = 0;
                            plain_env_clean = self.is_plain_fast_env();
                            transfers_clean = !self.has_pending_storage_transfers();
                            deferred_headroom = if machine_code.blocks.len() <= MAX_DEFERRED_BLOCKS
                            {
                                meter.deferred_work_headroom()
                            } else {
                                None
                            };
                            continue 'block_loop;
                        }
                        ColdStepOutcome::Redispatch => {
                            let (_next_machine, next_body, next_code, next_block_idx) =
                                dispatch::resolve_compiled_block(
                                    program,
                                    self.current_machine,
                                    self.current,
                                )?;
                            cur_body = next_body;
                            machine_code = next_code;
                            block_idx = next_block_idx;
                            pc = self.next_operation;
                            plain_env_clean = self.is_plain_fast_env();
                            transfers_clean = !self.has_pending_storage_transfers();
                            deferred_headroom = if machine_code.blocks.len() <= MAX_DEFERRED_BLOCKS
                            {
                                meter.deferred_work_headroom()
                            } else {
                                None
                            };
                            continue 'block_loop;
                        }
                        ColdStepOutcome::Yield(status) => {
                            return Ok(status);
                        }
                    }
                }
                deferred_headroom = if machine_code.blocks.len() <= MAX_DEFERRED_BLOCKS {
                    meter.deferred_work_headroom()
                } else {
                    None
                };
            }

            if self.awaiting_effect.is_some()
                || self
                    .owned_step
                    .as_ref()
                    .and_then(|control| control.stopped_at())
                    .is_some()
            {
                if deferred_total != 0 {
                    flush_deferred_work(
                        meter,
                        machine_code,
                        &mut deferred_blocks,
                        &mut deferred_edges,
                        &mut deferred_total,
                    );
                }
                return Err(malformed());
            }

            self.next_operation = pc;
            if self.retired_storage_dirty {
                self.end_binding_lifetimes(None);
            }

            if !cold_hooks {
                let selected_edge = match &compiled_block.terminator {
                    crate::instructions::vm::CompiledTerminator::FastJump(edge) => {
                        Some((edge, block_idx * 2))
                    }
                    crate::instructions::vm::CompiledTerminator::FastConditional {
                        cond_slot,
                        when_true,
                        when_false,
                    } => self
                        .values
                        .get_dense(*cond_slot)
                        .and_then(TerminalScalarValue::boolean_value)
                        .map(|cond| {
                            if cond {
                                (when_true, block_idx * 2)
                            } else {
                                (when_false, block_idx * 2 + 1)
                            }
                        }),
                    crate::instructions::vm::CompiledTerminator::FastReturnUnit { .. }
                    | crate::instructions::vm::CompiledTerminator::FastReturnScalar { .. }
                    | crate::instructions::vm::CompiledTerminator::FastReturnStructural {
                        ..
                    }
                    | crate::instructions::vm::CompiledTerminator::Cold => None,
                };
                if let Some((edge, edge_slot)) = selected_edge {
                    if let Some(rem) = deferred_headroom
                        && edge.edge_units >= 1
                        && rem >= edge.edge_units
                        && edge_slot < MAX_DEFERRED_BLOCKS * 2
                        && deferred_edges[edge_slot] < u32::MAX
                    {
                        match self.try_execute_plain_fast_edge_deferred(
                            edge,
                            pools,
                            plain_env_clean,
                            &mut transfers_clean,
                            &mut verified_place,
                        ) {
                            Ok(true) => {
                                deferred_headroom = Some(rem - edge.edge_units);
                                deferred_total += edge.edge_units;
                                deferred_edges[edge_slot] += 1;
                                block_idx = edge.target_block_idx;
                                pc = 0;
                                continue 'block_loop;
                            }
                            Ok(false) => {}
                            Err(error) => {
                                if deferred_total != 0 {
                                    flush_deferred_work(
                                        meter,
                                        machine_code,
                                        &mut deferred_blocks,
                                        &mut deferred_edges,
                                        &mut deferred_total,
                                    );
                                }
                                let _ = meter.charge_verified_edge(edge.edge, edge.edge_units);
                                return Err(error);
                            }
                        }
                    }
                    if deferred_total != 0 {
                        flush_deferred_work(
                            meter,
                            machine_code,
                            &mut deferred_blocks,
                            &mut deferred_edges,
                            &mut deferred_total,
                        );
                    }
                    verified_place = None;
                    if let Some(flow) = self.try_execute_fast_edge_with_hints(
                        edge,
                        pools,
                        meter,
                        &mut plain_env_clean,
                        &mut transfers_clean,
                    )? {
                        match flow {
                            TerminatorFlow::Continue => {
                                deferred_headroom =
                                    if machine_code.blocks.len() <= MAX_DEFERRED_BLOCKS {
                                        meter.deferred_work_headroom()
                                    } else {
                                        None
                                    };
                                block_idx = edge.target_block_idx;
                                pc = 0;
                                continue 'block_loop;
                            }
                            TerminatorFlow::ContinueNoSettle => {
                                if let Some(finished_slot) = self.draining_tail_returns {
                                    if let Some(status) =
                                        self.drain_tail_return_edges(finished_slot, meter)?
                                    {
                                        return Ok(status);
                                    }
                                    self.draining_tail_returns = None;
                                }
                                let (_next_machine, next_body, next_code, next_block_idx) =
                                    dispatch::resolve_compiled_block(
                                        program,
                                        self.current_machine,
                                        self.current,
                                    )?;
                                cur_body = next_body;
                                machine_code = next_code;
                                block_idx = next_block_idx;
                                pc = self.next_operation;
                                plain_env_clean = self.is_plain_fast_env();
                                transfers_clean = !self.has_pending_storage_transfers();
                                deferred_headroom =
                                    if machine_code.blocks.len() <= MAX_DEFERRED_BLOCKS {
                                        meter.deferred_work_headroom()
                                    } else {
                                        None
                                    };
                                continue 'block_loop;
                            }
                            TerminatorFlow::Yield(status) => {
                                if matches!(status, TerminalExecutionStatus::Complete(_)) {
                                    self.retire_access_view_occurrences();
                                }
                                return Ok(status);
                            }
                        }
                    }
                }
            }

            if deferred_total != 0 {
                flush_deferred_work(
                    meter,
                    machine_code,
                    &mut deferred_blocks,
                    &mut deferred_edges,
                    &mut deferred_total,
                );
            }
            verified_place = None;
            match self.execute_compiled_terminator(cur_body, machine_code, block_idx, meter)? {
                CompiledTerminatorOutcome::SameMachineBlock(target_idx) => {
                    block_idx = target_idx;
                    pc = 0;
                    plain_env_clean = self.is_plain_fast_env();
                    transfers_clean = !self.has_pending_storage_transfers();
                    deferred_headroom = if machine_code.blocks.len() <= MAX_DEFERRED_BLOCKS {
                        meter.deferred_work_headroom()
                    } else {
                        None
                    };
                }
                CompiledTerminatorOutcome::Resolve { settle } => {
                    if let Some(finished_slot) = self.draining_tail_returns {
                        if let Some(status) = self.drain_tail_return_edges(finished_slot, meter)? {
                            return Ok(status);
                        }
                        self.draining_tail_returns = None;
                    }
                    if settle {
                        self.settle_storage_transfers();
                    }
                    let (_next_machine, next_body, next_code, next_block_idx) =
                        dispatch::resolve_compiled_block(
                            program,
                            self.current_machine,
                            self.current,
                        )?;
                    cur_body = next_body;
                    machine_code = next_code;
                    block_idx = next_block_idx;
                    pc = self.next_operation;
                    plain_env_clean = self.is_plain_fast_env();
                    transfers_clean = !self.has_pending_storage_transfers();
                    deferred_headroom = if machine_code.blocks.len() <= MAX_DEFERRED_BLOCKS {
                        meter.deferred_work_headroom()
                    } else {
                        None
                    };
                }
                CompiledTerminatorOutcome::Yield(status) => {
                    return Ok(status);
                }
            }
        }
    }

    #[cold]
    #[inline(never)]
    #[allow(clippy::too_many_arguments)]
    fn execute_cold_compiled_step(
        &mut self,
        compiled_block: &crate::instructions::vm::CompiledBlock,
        compiled_op: &crate::instructions::vm::CompiledOp,
        lazy_op: crate::embedding::program::body_view::LazyOperation<'_>,
        original_op: &terminal_psi::Operation,
        pools: &crate::instructions::vm::CompiledMachinePools,
        pc: usize,
        op_count: usize,
        program: &std::sync::Arc<crate::embedding::program::AdmittedTerminalProgram<'artifact>>,
        meter: &mut (impl ExecutionMeter + ?Sized),
        handler: &mut impl TerminalEffectHandler,
        components: &mut ComponentBindings<'_, 'artifact>,
    ) -> Result<ColdStepOutcome, TerminalInterpretError> {
        self.next_operation = pc;
        if let Some(effect) = &self.awaiting_effect {
            dispatch::validate_wait(self, original_op, effect.site()?)?;
        }
        if let Some(site) = self
            .owned_step
            .as_ref()
            .and_then(|control| control.stopped_at())
        {
            dispatch::validate_wait(self, original_op, site)?;
        }
        if self.retired_storage_dirty {
            self.end_binding_lifetimes(None);
        }
        let pending_component = matches!(
            &original_op.kind,
            terminal_psi::OperationKind::BoundaryCall { boundary, .. }
                if components
                    .get(boundary)
                    .is_some_and(|binding| binding.pending_at(original_op.id))
        );
        let skip_charge = self.awaiting_effect.is_some()
            || self
                .owned_step
                .as_ref()
                .and_then(|control| control.stopped_at())
                .is_some()
            || pending_component;
        if !skip_charge && let Err(error) = meter.charge_operation(original_op) {
            return Ok(ColdStepOutcome::Yield(meter_status(error)?));
        }

        if self.call_observations.is_none()
            && self.awaiting_effect.is_none()
            && self.owned_step.is_none()
        {
            if compiled_op.is_hot_straight_line() {
                let mut plain_env_clean = false;
                let mut verified_place = None;
                self.execute_hot_compiled_op(
                    compiled_op,
                    lazy_op,
                    &mut plain_env_clean,
                    &mut verified_place,
                )?;
                if self.entry_results.is_some()
                    && let Some(result) = original_op.result.scalar()
                {
                    self.observe_completed_entry_result(result.id)?;
                }
                return Ok(ColdStepOutcome::Advance);
            }
            if !matches!(compiled_op, crate::instructions::vm::CompiledOp::Cold) {
                let call_target = if let crate::instructions::vm::CompiledOp::FastBorrowedCall {
                    callee_idx,
                    scalar_args,
                    structural_args,
                    dst,
                } = compiled_op
                {
                    if self.entry_results.is_none()
                        && self.scalar_entry_checks.is_none()
                        && pc + 1 == op_count
                        && matches!(dst, crate::instructions::vm::FastCallDestination::Unit)
                        && let crate::instructions::vm::CompiledTerminator::FastReturnUnit {
                            edge: return_edge,
                            edge_units: return_units,
                            has_primitive_locals: false,
                            cleanup_actions,
                        } = &compiled_block.terminator
                        && cleanup_actions.len == 0
                        && self.try_execute_tail_borrowed_call(
                            *callee_idx,
                            scalar_args.slice(&pools.slot_indices),
                            structural_args.slice(&pools.structural_args),
                            *return_edge,
                            *return_units,
                            program,
                        )?
                    {
                        return Ok(ColdStepOutcome::EnterMachine {
                            callee_idx: *callee_idx,
                        });
                    }
                    Some(*callee_idx)
                } else if let crate::instructions::vm::CompiledOp::PureScalarCall {
                    callee_idx,
                    ..
                } = compiled_op
                {
                    Some(*callee_idx)
                } else {
                    None
                };
                if let Some(flow) =
                    self.try_execute_cold_compiled_op(compiled_op, pools, program)?
                {
                    return match flow {
                        OperationFlow::Advance => {
                            if self.entry_results.is_some()
                                && let Some(result) = original_op.result.scalar()
                            {
                                self.observe_completed_entry_result(result.id)?;
                            }
                            Ok(ColdStepOutcome::Advance)
                        }
                        OperationFlow::Redispatch => {
                            if let Some(callee_idx) = call_target {
                                Ok(ColdStepOutcome::EnterMachine { callee_idx })
                            } else {
                                Ok(ColdStepOutcome::Redispatch)
                            }
                        }
                        OperationFlow::Yield(status) => {
                            if matches!(status, TerminalExecutionStatus::Complete(_)) {
                                self.retire_access_view_occurrences();
                            }
                            Ok(ColdStepOutcome::Yield(status))
                        }
                    };
                }
            }
        }

        let selected = self.select_operation_projections(original_op)?;
        projected::validate(original_op, selected.as_ref())?;
        let operation = selected.as_ref();
        if self.call_observations.is_some()
            && let Some(call) = terminal_psi::direct_call_parts(&operation.kind)
        {
            self.observe_direct_call(operation.id, call)?;
        }
        if Self::scalar_trace_enabled() {
            self.trace_scalar_state(format_args!("before operation {:?}", operation.kind));
        }
        let flow =
            self.execute_general_operation(operation, program, meter, handler, components)?;
        if matches!(
            operation.kind,
            OperationKind::MoveStructuralField { .. }
                | OperationKind::MoveStructuralValue { .. }
                | OperationKind::TransformContent { .. }
                | OperationKind::DecomposeStructuralValue { .. }
                | OperationKind::StoreStructuralField { .. }
        ) {
            self.mark_retired_storage_dirty_if_needed();
        }
        match flow {
            OperationFlow::Advance => {
                if self.entry_results.is_some()
                    && let Some(result) = operation.result.scalar()
                {
                    self.observe_completed_entry_result(result.id)?;
                }
                Ok(ColdStepOutcome::Advance)
            }
            OperationFlow::Redispatch => Ok(ColdStepOutcome::Redispatch),
            OperationFlow::Yield(status) => {
                if matches!(status, TerminalExecutionStatus::Complete(_)) {
                    self.retire_access_view_occurrences();
                }
                Ok(ColdStepOutcome::Yield(status))
            }
        }
    }

    #[cold]
    #[inline(never)]
    fn execute_compiled_terminator(
        &mut self,
        cur_body: crate::embedding::program::body_view::MachineBodyView<'_>,
        machine_code: &crate::instructions::vm::CompiledMachine,
        block_idx: usize,
        meter: &mut (impl ExecutionMeter + ?Sized),
    ) -> Result<CompiledTerminatorOutcome, TerminalInterpretError> {
        let compiled_block = &machine_code.blocks[block_idx];
        let pools = &machine_code.pools;
        let mut fast_target = None;
        let fast_flow = match &compiled_block.terminator {
            crate::instructions::vm::CompiledTerminator::FastJump(edge) => {
                fast_target = Some(edge.target_block_idx);
                self.try_execute_fast_edge(edge, pools, meter)?
            }
            crate::instructions::vm::CompiledTerminator::FastConditional {
                cond_slot,
                when_true,
                when_false,
            } => {
                if let Some(cond) = self
                    .values
                    .get_dense(*cond_slot)
                    .and_then(TerminalScalarValue::boolean_value)
                {
                    let selected = if cond { when_true } else { when_false };
                    fast_target = Some(selected.target_block_idx);
                    self.try_execute_fast_edge(selected, pools, meter)?
                } else {
                    None
                }
            }
            crate::instructions::vm::CompiledTerminator::FastReturnScalar {
                edge,
                edge_units,
                value_slot,
                expected_type,
                has_primitive_locals,
                cleanup_actions,
            } => self.try_execute_fast_return(
                *edge,
                *edge_units,
                Some((*value_slot, *expected_type)),
                *has_primitive_locals,
                machine_code.primitive_local_places.slice(&pools.places),
                cleanup_actions.slice(&pools.cleanups),
                meter,
            )?,
            crate::instructions::vm::CompiledTerminator::FastReturnUnit {
                edge,
                edge_units,
                has_primitive_locals,
                cleanup_actions,
            } => self.try_execute_fast_return(
                *edge,
                *edge_units,
                None,
                *has_primitive_locals,
                machine_code.primitive_local_places.slice(&pools.places),
                cleanup_actions.slice(&pools.cleanups),
                meter,
            )?,
            crate::instructions::vm::CompiledTerminator::FastReturnStructural {
                edge,
                edge_units,
                source,
                expected_type,
                expected_qualifications,
                multiplicity,
                has_primitive_locals,
                cleanup_actions,
            } => self.try_execute_fast_return_structural(
                *edge,
                *edge_units,
                *source,
                *expected_type,
                expected_qualifications.slice(&pools.domains),
                *multiplicity,
                *has_primitive_locals,
                cleanup_actions.slice(&pools.cleanups),
                meter,
            )?,
            crate::instructions::vm::CompiledTerminator::Cold => None,
        };
        if let Some(flow) = fast_flow {
            return Ok(match flow {
                TerminatorFlow::Continue => match fast_target {
                    Some(target_idx) => CompiledTerminatorOutcome::SameMachineBlock(target_idx),
                    None => CompiledTerminatorOutcome::Resolve { settle: true },
                },
                TerminatorFlow::ContinueNoSettle => {
                    CompiledTerminatorOutcome::Resolve { settle: false }
                }
                TerminatorFlow::Yield(status) => {
                    if matches!(status, TerminalExecutionStatus::Complete(_)) {
                        self.retire_access_view_occurrences();
                    }
                    CompiledTerminatorOutcome::Yield(status)
                }
            });
        }
        let terminator = cur_body.terminator_at(block_idx).ok_or(malformed())?;
        let flow = self.execute_general_terminator(terminator.as_ref(), meter)?;
        Ok(match flow {
            TerminatorFlow::Continue => CompiledTerminatorOutcome::Resolve { settle: true },
            TerminatorFlow::ContinueNoSettle => {
                CompiledTerminatorOutcome::Resolve { settle: false }
            }
            TerminatorFlow::Yield(status) => {
                if matches!(status, TerminalExecutionStatus::Complete(_)) {
                    self.retire_access_view_occurrences();
                }
                CompiledTerminatorOutcome::Yield(status)
            }
        })
    }

    fn execute_general_terminator(
        &mut self,
        terminator: &Terminator,
        meter: &mut (impl ExecutionMeter + ?Sized),
    ) -> Result<TerminatorFlow, TerminalInterpretError> {
        if Self::scalar_trace_enabled() {
            self.trace_scalar_state(format_args!("before terminator {terminator:?}"));
        }
        match terminator {
            // The checked actual storage path has no admitted value.
            // Reaching it signals an invalid runtime input or engine
            // invariant; it is neither a language crash nor a return.
            Terminator::EliminateEmpty { .. } => Err(malformed()),
            Terminator::InvokeNoNormal { .. } => self.settle_invoke_no_normal(terminator, meter),
            Terminator::Jump { .. } => self.settle_jump(terminator, meter),
            Terminator::Conditional { .. } => self.settle_conditional(terminator, meter),
            Terminator::StructuralCase { .. } => self.settle_structural_case(terminator, meter),
            Terminator::Return { .. } | Terminator::ReturnUnit { .. } => {
                self.settle_return(terminator, meter)
            }
            Terminator::ReturnStructural { .. } => self.settle_return_structural(terminator, meter),
            Terminator::Crash { .. } => self.settle_crash(terminator, meter),
            Terminator::PrivilegeExit { kind, .. } => {
                Err(TerminalInterpretError::UnsupportedCapability(
                    crate::engine::capabilities::TerminalUnsupportedCapability::RegisterAccess {
                        operation: terminal_psi::RegisterOperation::PrivilegeExit(*kind),
                    },
                ))
            }
            Terminator::ExternalCompletion { .. } => {
                self.settle_external_completion(terminator, meter)
            }
        }
    }

    /// Test-only uncompiled stepping loop for mutable `ProgramStorage::Fixture`
    /// modules that bypass `CompiledProgram`. Compiled out in non-test builds.
    #[cfg(test)]
    fn resume_fixture_operations(
        &mut self,
        program: &std::sync::Arc<crate::embedding::program::AdmittedTerminalProgram<'artifact>>,
        meter: &mut (impl ExecutionMeter + ?Sized),
        handler: &mut impl TerminalEffectHandler,
        components: &mut ComponentBindings<'_, 'artifact>,
    ) -> Result<TerminalExecutionStatus, TerminalInterpretError> {
        let mut block =
            dispatch::DispatchBlock::resolve(program, self.current_machine, self.current)?;
        loop {
            while let Some(operation) = block.operation(self)? {
                let operation = operation.as_ref();
                if self.retired_storage_dirty {
                    self.end_binding_lifetimes(None);
                }
                let pending_component = matches!(
                    &operation.kind,
                    terminal_psi::OperationKind::BoundaryCall { boundary, .. }
                        if components
                            .get(boundary)
                            .is_some_and(|binding| binding.pending_at(operation.id))
                );
                if self
                    .owned_step
                    .as_ref()
                    .and_then(|control| control.stopped_at())
                    .is_none()
                    && !pending_component
                    && self.awaiting_effect.is_none()
                    && let Err(error) = meter.charge_operation(operation)
                {
                    return meter_status(error);
                }
                let selected = self.select_operation_projections(operation)?;
                projected::validate(operation, selected.as_ref())?;
                let operation = selected.as_ref();
                if self.call_observations.is_some()
                    && let Some(call) = terminal_psi::direct_call_parts(&operation.kind)
                {
                    self.observe_direct_call(operation.id, call)?;
                }
                if Self::scalar_trace_enabled() {
                    self.trace_scalar_state(format_args!("before operation {:?}", operation.kind));
                }
                let flow =
                    self.execute_general_operation(operation, program, meter, handler, components)?;
                if matches!(
                    operation.kind,
                    OperationKind::MoveStructuralField { .. }
                        | OperationKind::MoveStructuralValue { .. }
                        | OperationKind::TransformContent { .. }
                        | OperationKind::DecomposeStructuralValue { .. }
                        | OperationKind::StoreStructuralField { .. }
                ) {
                    self.mark_retired_storage_dirty_if_needed();
                }
                match flow {
                    OperationFlow::Advance => {
                        if self.entry_results.is_some()
                            && let Some(result) = operation.result.scalar()
                        {
                            self.observe_completed_entry_result(result.id)?;
                        }
                    }
                    OperationFlow::Redispatch => {
                        block = dispatch::DispatchBlock::resolve(
                            program,
                            self.current_machine,
                            self.current,
                        )?;
                        continue;
                    }
                    OperationFlow::Yield(status) => {
                        if matches!(status, TerminalExecutionStatus::Complete(_)) {
                            self.retire_access_view_occurrences();
                        }
                        return Ok(status);
                    }
                }
                self.next_operation += 1;
            }
            if self.retired_storage_dirty {
                self.end_binding_lifetimes(None);
            }
            let terminator = block.terminator()?;
            match self.execute_general_terminator(terminator.as_ref(), meter)? {
                TerminatorFlow::Continue => {
                    self.settle_storage_transfers();
                    block = dispatch::DispatchBlock::resolve(
                        program,
                        self.current_machine,
                        self.current,
                    )?;
                }
                TerminatorFlow::ContinueNoSettle => {
                    block = dispatch::DispatchBlock::resolve(
                        program,
                        self.current_machine,
                        self.current,
                    )?;
                }
                TerminatorFlow::Yield(status) => {
                    if matches!(status, TerminalExecutionStatus::Complete(_)) {
                        self.retire_access_view_occurrences();
                    }
                    return Ok(status);
                }
            }
        }
    }

    fn execute_general_operation(
        &mut self,
        operation: &terminal_psi::Operation,
        program: &std::sync::Arc<crate::embedding::program::AdmittedTerminalProgram<'artifact>>,
        meter: &mut (impl ExecutionMeter + ?Sized),
        handler: &mut impl TerminalEffectHandler,
        components: &mut ComponentBindings<'_, 'artifact>,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        let flow = dispatch_operations!(self, operation, operation.kind;
                            literal {
                            OperationKind::ReadScalarApplication { application } => {
                                let value = self.scalar_applications.as_ref()
                                    .and_then(|values| values.value(application))
                                    .ok_or(TerminalInterpretError::UnclosedScalarApplication(application))?;
                                let result = operation.result.scalar().ok_or(crate::boundary::errors::malformed())?;
                                if result.scalar_type != value.scalar_type() {
                                    return Err(crate::boundary::errors::malformed());
                                }
                                self.values.insert(result.id, value)?;
                                OperationFlow::Advance
                            }
                            OperationKind::EstablishNativeCodeLayout { machine } => {
                                self.execute_native_code_layout(operation, machine)?;
                                OperationFlow::Advance
                            }
                            OperationKind::CpuSupports { feature } => {
                                let supported = self.processor_state()
                                    .and_then(|state| state.runtime_cpu_supports(feature))
                                    .ok_or(TerminalInterpretError::UnsupportedSemanticVariant(
                                        "CPU feature query requires observations for its ISA",
                                    ))?;
                                self.store_scalar(operation, TerminalScalarValue::BooleanBits(supported, semantic_vocabulary::BooleanWidth::BYTE))?
                            }
                            OperationKind::FixedArrayLength { .. } => {
                                let machine = self.program.machine(self.current_machine)?;
                                let length = terminal_semantics::fixed_array_length(self.structural_types(), machine, operation)
                                    .ok().and_then(terminal_psi::ArrayExtent::literal)
                                    .ok_or(crate::boundary::errors::malformed())?;
                                let result = operation.result.scalar().ok_or_else(crate::boundary::errors::malformed)?;
                                let integer = result.scalar_type.as_integer().ok_or(crate::boundary::errors::malformed())?;
                                self.values.insert(result.id, TerminalScalarValue::Integer {
                                    scalar_type: integer,
                                    value: semantic_vocabulary::IntegerValue::Unsigned(length.into()),
                                })?;
                                OperationFlow::Advance
                            }
                            OperationKind::StorageAlignment { ref source } => {
                                self.execute_storage_alignment(operation, source)?;
                                OperationFlow::Advance
                            }
                            OperationKind::StorageAddress { ref source } => {
                                self.execute_storage_address(operation, source)?;
                                OperationFlow::Advance
                            }
                            OperationKind::MachineAddress { machine } => {
                                self.execute_machine_address(operation, machine)?;
                                OperationFlow::Advance
                            }
                            OperationKind::BorrowAt { .. } => {
                                return Err(crate::engine::capabilities::native_address_borrow_error(
                                    &self.program, self.current_machine, operation,
                                ));
                            }
                            OperationKind::UpgradeMutability { ref source } => {
                                self.upgrade_mutability(operation, source)?;
                                OperationFlow::Advance
                            }
                            OperationKind::EstablishAccessReference { ref source, .. } => {
                                self.establish_access_reference(operation, source)?;
                                OperationFlow::Advance
                            }
                            OperationKind::EstablishReference {
                                ref source,
                                storage,
                            } => {
                                self.establish_reference(operation, source, storage)?;
                                OperationFlow::Advance
                            }
                            OperationKind::ReleaseReference { source, ref path } => {
                                self.release_reference(operation, source, path)?;
                                OperationFlow::Advance
                            }
                            OperationKind::ExactIntegerAdd { left, right, .. }
                            | OperationKind::WrappingIntegerAdd { left, right }
                            | OperationKind::SaturatingIntegerAdd { left, right }
                            | OperationKind::ExactIntegerSubtract { left, right, .. }
                            | OperationKind::WrappingIntegerSubtract { left, right }
                            | OperationKind::SaturatingIntegerSubtract { left, right }
                            | OperationKind::ExactIntegerMultiply { left, right, .. }
                            | OperationKind::WrappingIntegerMultiply { left, right }
                            | OperationKind::SaturatingIntegerMultiply { left, right }
                            | OperationKind::ExactIntegerDivide { left, right, .. }
                            | OperationKind::WrappingIntegerDivide { left, right, .. }
                            | OperationKind::SaturatingIntegerDivide { left, right, .. }
                            | OperationKind::ExactIntegerRemainder { left, right, .. }
                            | OperationKind::WrappingIntegerRemainder { left, right, .. }
                            | OperationKind::SaturatingIntegerRemainder { left, right, .. } => {
                                self.execute_integer_arithmetic(operation, left, right)?
                            }
                            OperationKind::PackedIntegerBinary {
                                operation: packed_operation,
                                ref left,
                                ref right,
                            } => {
                                self.execute_packed_integer_binary(
                                    operation,
                                    packed_operation,
                                    left,
                                    right,
                                )?;
                                OperationFlow::Advance
                            }
                            OperationKind::PackedIntegerUnary {
                                operation: packed_operation,
                                ref source,
                            } => {
                                self.execute_packed_integer_unary(
                                    operation,
                                    packed_operation,
                                    source,
                                )?;
                                OperationFlow::Advance
                            }
                            OperationKind::PackedIntegerTernary {
                                operation: packed_operation,
                                a: ref first,
                                b: ref second,
                                c: ref third,
                            } => {
                                self.execute_packed_integer_ternary(
                                    operation,
                                    packed_operation,
                                    first,
                                    second,
                                    third,
                                )?;
                                OperationFlow::Advance
                            }
                            OperationKind::PackedFloatBinary {
                                operation: packed_operation,
                                ref left,
                                ref right,
                            } => {
                                self.execute_packed_float_binary(
                                    operation,
                                    packed_operation,
                                    left,
                                    right,
                                )?;
                                OperationFlow::Advance
                            }
                            OperationKind::PackedFloatUnary {
                                operation: packed_operation,
                                ref source,
                            } => {
                                self.execute_packed_float_unary(
                                    operation,
                                    packed_operation,
                                    source,
                                )?;
                                OperationFlow::Advance
                            }
                            OperationKind::PackedFloatTernary {
                                operation: packed_operation,
                                a: ref first,
                                b: ref second,
                                c: ref third,
                            } => {
                                self.execute_packed_float_ternary(
                                    operation,
                                    packed_operation,
                                    first,
                                    second,
                                    third,
                                )?;
                                OperationFlow::Advance
                            }
                            OperationKind::EstablishScalarArray { ref elements } => {
                                self.execute_scalar_array_establishment(operation, elements)?;
                                OperationFlow::Advance
                            }
                            OperationKind::EstablishPrimitiveLocal { value, .. } => {
                                self.execute_primitive_establishment(operation, value)?;
                                OperationFlow::Advance
                            }
                            OperationKind::PrimitiveScalarRead { source, ref path } => {
                                self.execute_primitive_read(operation, source, path)?;
                                OperationFlow::Advance
                            }
                            OperationKind::BoundaryCall { .. } => {
                                self.execute_boundary_call(operation, handler, meter, components)?
                            }
                            OperationKind::PortWrite { .. }
                            | OperationKind::RegisterAccess { event: terminal_psi::RegisterAccessEvent::PortWrite { .. }, .. } => {
                                self.execute_port_write(operation, handler)?
                            }
                            OperationKind::RegisterAccess {
                                event:
                                    terminal_psi::RegisterAccessEvent::CpuPause
                                    | terminal_psi::RegisterAccessEvent::CpuNop
                                    | terminal_psi::RegisterAccessEvent::PrefetchRead { .. },
                                ..
                            } => {
                                if operation.result != terminal_psi::OperationResult::Unit {
                                    return Err(malformed());
                                }
                                OperationFlow::Advance
                            }
                            OperationKind::RegisterAccess { event: terminal_psi::RegisterAccessEvent::MemoryFence { kind }, .. } => {
                                if !matches!(operation.result, terminal_psi::OperationResult::Unit) { return Err(malformed()); }
                                if !self.memory_ordering.is_some_and(|model| model.supports(kind)) {
                                    return Err(TerminalInterpretError::UnsupportedCapability(
                                        crate::engine::capabilities::TerminalUnsupportedCapability::RegisterAccess {
                                            operation: terminal_psi::RegisterOperation::MemoryFence(kind),
                                        },
                                    ));
                                }
                                self.effects.push(crate::boundary::effects::TerminalEffect::MemoryFence { operation: operation.id, kind });
                                OperationFlow::Advance
                            }
                            OperationKind::RegisterAccess { event: terminal_psi::RegisterAccessEvent::Read { register: terminal_psi::SystemRegister::Rflags }, .. } => {
                                let image = self.x86_flags.ok_or(TerminalInterpretError::UnsupportedCapability(crate::engine::capabilities::TerminalUnsupportedCapability::RegisterAccess { operation: terminal_psi::RegisterOperation::SystemRead(terminal_psi::SystemRegister::Rflags) }))?.snapshot();
                                let scalar_type = crate::engine::scalar_operations::integer_scalar_type(operation)?;
                                if scalar_type != IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64).map_err(|_| malformed())? { return Err(malformed()); }
                                self.store_scalar(operation, TerminalScalarValue::Integer { scalar_type, value: IntegerValue::Unsigned(image.into()) })?
                            }
                            OperationKind::RegisterAccess { event: terminal_psi::RegisterAccessEvent::Write { register: terminal_psi::SystemRegister::Rflags, value }, .. } => {
                                if !matches!(operation.result, terminal_psi::OperationResult::Unit) {
                                    return Err(malformed());
                                }
                                let Some(mut environment) = self.x86_flags else {
                                    return Err(TerminalInterpretError::UnsupportedCapability(crate::engine::capabilities::TerminalUnsupportedCapability::RegisterAccess { operation: terminal_psi::RegisterOperation::SystemWrite(terminal_psi::SystemRegister::Rflags) }));
                                };
                                let carrier = IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64).map_err(|_| malformed())?;
                                let image = self.unsigned_integer_value(value, carrier)?;
                                environment.restore_arithmetic_bits(image);
                                self.x86_flags = Some(environment);
                                OperationFlow::Advance
                            }
                            OperationKind::RegisterAccess { event: terminal_psi::RegisterAccessEvent::Read { register }, .. } => {
                                self.execute_system_register_read(operation, register)?
                            }
                            OperationKind::RegisterAccess { event: terminal_psi::RegisterAccessEvent::Write { register, value }, .. } => {
                                self.execute_system_register_write(operation, register, value)?
                            }
                            OperationKind::RegisterAccess { event: terminal_psi::RegisterAccessEvent::InterruptControl { kind }, .. } => {
                                self.execute_interrupt_control(operation, kind)?
                            }
                            OperationKind::RegisterAccess { event: terminal_psi::RegisterAccessEvent::ModelSpecificRead { index }, .. } => {
                                self.execute_msr_read(operation, index)?
                            }
                            OperationKind::RegisterAccess { event: terminal_psi::RegisterAccessEvent::ModelSpecificWrite { index, value }, .. } => {
                                self.execute_msr_write(operation, index, value)?
                            }
                            OperationKind::RegisterAccess { event: terminal_psi::RegisterAccessEvent::PortRead { port }, .. } => {
                                self.execute_port_read(operation, port)?
                            }
                            OperationKind::ActivateTaskRegister { entries, ref gdt, ref task_state, selector, ref scratch, .. } => {
                                self.execute_activate_task_register(operation, entries, gdt, task_state, selector, scratch)?
                            }
                            OperationKind::ReadTaskRegister { .. } => {
                                self.execute_read_task_register(operation)?
                            }
                            OperationKind::ReloadSegmentDescriptors { entries, kind, ref gdt, selector, ref scratch, .. } => {
                                self.execute_reload_segment_descriptors(operation, entries, kind, gdt, selector, scratch)?
                            }
                            OperationKind::ReadSegmentSelector { register, .. } => {
                                self.execute_read_segment_selector(operation, register)?
                            }
                            OperationKind::GlobalDescriptorTable { operation: action, ref source, .. } => {
                                self.execute_global_descriptor_table(operation, action, source)?
                            }
                            OperationKind::FxState { operation: action, .. } => {
                                return Err(TerminalInterpretError::UnsupportedCapability(
                                    crate::engine::capabilities::TerminalUnsupportedCapability::RegisterAccess {
                                        operation: terminal_psi::RegisterOperation::FxState(action),
                                    },
                                ));
                            }
                            OperationKind::RegisterAccess { event, .. } => {
                                return Err(TerminalInterpretError::UnsupportedCapability(
                                    crate::engine::capabilities::TerminalUnsupportedCapability::RegisterAccess {
                                        operation: event.operation(),
                                    },
                                ));
                            }
                            OperationKind::Call { .. } => {
                                self.execute_call(operation, program)?
                            }
                            OperationKind::SelectMachine { descriptor } => {
                                let selected = program.catalogs.execution.callables.descriptor(descriptor).ok_or_else(malformed)?;
                                let result = operation.result.scalar().ok_or_else(malformed)?;
                                if result.scalar_type != semantic_vocabulary::ScalarType::Callable(selected.contract)
                                    || program.catalogs.execution.callables.contract(selected.contract).is_none() {
                                    return Err(malformed());
                                }
                                self.store_scalar(operation, TerminalScalarValue::Callable { contract: selected.contract, descriptor })?
                            }
                            OperationKind::CallMachine { .. } => {
                                self.execute_call_machine(operation, program)?
                            }
                            OperationKind::WriteOnlyPrimitiveStore {
                                destination,
                                value,
                                ref path,
                                ..
                            } => {
                                self.execute_primitive_store(operation, destination, value, path)?;
                                OperationFlow::Advance
                            }
                            OperationKind::AtomicFence { .. } => {
                                OperationFlow::Advance
                            }
                            OperationKind::ScalarSelect {
                                condition,
                                when_true,
                                when_false,
                            } => {
                                let result_decl = operation.result.scalar().ok_or_else(malformed)?;
                                let cond_val = self.scalar_value(condition)?;
                                let cond_bit: u128 = match cond_val {
                                    TerminalScalarValue::UnsizedBoolean(flag)
                                    | TerminalScalarValue::BooleanBits(flag, _) => u128::from(flag),
                                    TerminalScalarValue::Integer { .. }
                                    | TerminalScalarValue::WideInteger { .. }
                                    | TerminalScalarValue::IeeeFloat(_)
                                    | TerminalScalarValue::Callable { .. }
                                    | TerminalScalarValue::HostAddress { .. }
                                    | TerminalScalarValue::UndeterminedNaN(_) => {
                                        return Err(malformed());
                                    }
                                };
                                let mask: u128 = 0u128.wrapping_sub(cond_bit);
                                let true_val = self.scalar_value(when_true)?;
                                let false_val = self.scalar_value(when_false)?;
                                let selected = match (true_val, false_val) {
                                    (
                                        TerminalScalarValue::Integer {
                                            scalar_type: left_type,
                                            value: left_val,
                                        },
                                        TerminalScalarValue::Integer {
                                            scalar_type: right_type,
                                            value: right_val,
                                        },
                                    ) if left_type == right_type
                                        && semantic_vocabulary::ScalarType::Integer(left_type)
                                            == result_decl.scalar_type =>
                                    {
                                        match (left_val, right_val) {
                                            (
                                                semantic_vocabulary::IntegerValue::Unsigned(left_bits),
                                                semantic_vocabulary::IntegerValue::Unsigned(right_bits),
                                            ) => TerminalScalarValue::Integer {
                                                scalar_type: left_type,
                                                value: semantic_vocabulary::IntegerValue::Unsigned(
                                                    (left_bits & mask) | (right_bits & !mask),
                                                ),
                                            },
                                            (
                                                semantic_vocabulary::IntegerValue::Signed(left_bits),
                                                semantic_vocabulary::IntegerValue::Signed(right_bits),
                                            ) => {
                                                let bits = ((left_bits as u128) & mask)
                                                    | ((right_bits as u128) & !mask);
                                                TerminalScalarValue::Integer {
                                                    scalar_type: left_type,
                                                    value: semantic_vocabulary::IntegerValue::Signed(
                                                        bits as i128,
                                                    ),
                                                }
                                            }
                                            _ => return Err(malformed()),
                                        }
                                    }
                                    (
                                        TerminalScalarValue::UnsizedBoolean(left_flag),
                                        TerminalScalarValue::UnsizedBoolean(right_flag),
                                    ) if result_decl.scalar_type
                                        == semantic_vocabulary::ScalarType::UnsizedBoolean =>
                                    {
                                        let bit = (u8::from(left_flag) & (mask as u8))
                                            | (u8::from(right_flag) & !(mask as u8));
                                        TerminalScalarValue::UnsizedBoolean(bit != 0)
                                    }
                                    (
                                        TerminalScalarValue::BooleanBits(left_flag, left_width),
                                        TerminalScalarValue::BooleanBits(right_flag, right_width),
                                    ) if left_width == right_width
                                        && result_decl.scalar_type
                                            == semantic_vocabulary::ScalarType::BooleanBits(
                                                left_width,
                                            ) =>
                                    {
                                        let bit = (u8::from(left_flag) & (mask as u8))
                                            | (u8::from(right_flag) & !(mask as u8));
                                        TerminalScalarValue::BooleanBits(bit != 0, left_width)
                                    }
                                    (
                                        TerminalScalarValue::WideInteger { .. },
                                        TerminalScalarValue::WideInteger { .. },
                                    ) if result_decl.secrecy.is_secret() => {
                                        return Err(
                                            TerminalInterpretError::UnsupportedSemanticVariant(
                                                "secret wide integer selection is not supported by the compliant interpreter",
                                            ),
                                        );
                                    }
                                    (
                                        TerminalScalarValue::WideInteger {
                                            scalar_type: left_type,
                                            value: left_val,
                                        },
                                        TerminalScalarValue::WideInteger {
                                            scalar_type: right_type,
                                            value: right_val,
                                        },
                                    ) if left_type == right_type
                                        && semantic_vocabulary::ScalarType::Integer(left_type)
                                            == result_decl.scalar_type =>
                                    {
                                        TerminalScalarValue::WideInteger {
                                            scalar_type: left_type,
                                            value: if cond_bit != 0 { left_val } else { right_val },
                                        }
                                    }
                                    _ => return Err(malformed()),
                                };
                                self.store_scalar(operation, selected)?
                            }
                            OperationKind::ScalarClassify { value } => {
                                let result_decl = operation.result.scalar().ok_or_else(malformed)?;
                                if !result_decl.secrecy.is_secret() {
                                    return Err(malformed());
                                }
                                let runtime_value = self.scalar_value(value)?;
                                if matches!(runtime_value, TerminalScalarValue::WideInteger { .. }) {
                                    return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                                        "secret scalar wider than 128 bits is not supported by the compliant interpreter",
                                    ));
                                }
                                self.store_scalar(operation, runtime_value)?
                            }
                            OperationKind::ScalarDeclassify { value, service } => {
                                let result_decl = operation.result.scalar().ok_or_else(malformed)?;
                                let Some(service_id) = service else {
                                    return Err(malformed());
                                };
                                if !result_decl.secrecy.is_public()
                                    || !program.catalogs.is_core_declassification_service(service_id)
                                {
                                    return Err(malformed());
                                }
                                let runtime_value = self.scalar_value(value)?;
                                self.store_scalar(operation, runtime_value)?
                            }
                            OperationKind::ReclassifyStorage { .. } => {
                                self.execute_reclassify_storage(operation)?
                            }
                            OperationKind::AtomicAccess {
                                place,
                                ref path,
                                event,
                                ..
                            } => {
                                self.execute_atomic_access(operation, place, path, event)?;
                                OperationFlow::Advance
                            }
                                }
        dispatch {
                            EstablishZeroedStructural => advance execute_establish_zeroed_structural,
                            EstablishStructuralLocal => advance execute_establish_structural_local,
                            EstablishScalarCase => flow execute_establish_scalar_case,
                            EstablishByteSequenceConcatenation => flow execute_byte_sequence_concatenation,
                            EstablishByteSequenceLiteral => flow execute_establish_byte_sequence_literal,
                            EstablishTrivialAffineLocal => flow execute_establish_trivial_affine_local,
                            EstablishStructuralArray => flow execute_establish_structural_array,
                            EstablishRecord => flow execute_establish_record,
                            EstablishStructuralCase => flow execute_establish_structural_case,
                            EstablishActivationClaim => flow execute_establish_activation_claim,
                            ReleaseActivationClaim => flow execute_release_activation_claim,
                            SplitActivationClaim => flow execute_split_activation_claim,
                            MergeActivationClaim => flow execute_merge_activation_claim,
                            CallStructuralScalar | CallStructural | CallStructuralWithScalarArguments | CallUnit => flow execute_direct_structural_call,
                            StructuralScalarFieldStore => flow execute_structural_scalar_field_store,
                            MoveStructuralField => advance execute_move_structural_field,
                            MoveStructuralValue | TransformContent => advance execute_move_structural_value,
                            DecomposeStructuralValue => advance execute_decompose_structural_value,
                            StoreStructuralField => advance execute_store_structural_field,
                            ByteSequenceStore => advance execute_byte_sequence_store,
                            StructuralByteSequenceFieldStore => advance execute_structural_byte_sequence_field_store,
                            StructuralByteViewFieldStore => advance execute_structural_byte_view_field_store,
                            StructuralByteSequenceFieldLength => advance execute_structural_byte_sequence_field_length,
                            StructuralByteSequenceFieldByteStore => advance execute_structural_byte_sequence_field_byte_store,
                            StructuralByteSequenceFieldRead => advance execute_structural_byte_sequence_field_read,
                            IntegerConstant => flow execute_integer_constant,
                            IeeeFloatConstant => flow execute_ieee_float_constant,
                            IeeeFloatCompare => flow execute_ieee_float_compare,
                            ScalarRepresentationView => flow execute_scalar_representation_view,
                            NearestIeeeFloatFusedMultiplyAdd => flow execute_nearest_ieee_float_fused_multiply_add,
                            BooleanConstant => flow execute_boolean_constant,
                            StructuralCaseMembership => flow execute_structural_case_membership,
                            StructuralLeafCopy | StructuralCaseLeafCopy => advance execute_structural_leaf_copy,
                            ScalarStructuralField => flow execute_scalar_structural_field,
                            BooleanNot => flow execute_boolean_not,
                            BooleanEqual => flow execute_boolean_equal,
                            EstablishElementView | EstablishMutableElementView => flow execute_establish_element_view,
                            ElementViewLength => flow execute_element_view_length,
                            ElementViewRead => flow execute_element_view_read,
                            ElementViewWrite => flow execute_element_view_write,
                            ElementViewSubslice => advance execute_element_view_subslice,
                            ElementViewFixedArray => advance execute_element_view_fixed_array,
                            ByteSequenceSubslice => advance execute_byte_sequence_subslice,
                            ByteSequenceWrite => advance execute_byte_sequence_write,
                            ByteSequencePredicate => flow execute_byte_sequence_predicate,
                            ByteSequenceEqual => flow execute_byte_sequence_equal,
                            ByteSequenceRead => flow execute_byte_sequence_read,
                            ByteSequenceLength => flow execute_byte_sequence_length,
                            IntegerLessThan | IntegerLessOrEqual => flow execute_integer_less_than,
                            IntegerEqual => flow execute_integer_equal,
                            IntegerBitwiseNot => flow execute_integer_bitwise_not,
                            IntegerBitOp => flow execute_integer_bit_op,
                            IntegerExactCast => flow execute_integer_exact_cast,
                            IntegerWiden => flow execute_integer_widen,
                            IntegerBitwiseAnd | IntegerBitwiseOr | IntegerBitwiseXor => flow execute_integer_bitwise_binary,
                            WrappingIntegerShiftLeft | WrappingIntegerShiftRight | ExactIntegerShiftLeft | ExactIntegerShiftRight => flow execute_integer_shift,
                            TrappingInteger => flow execute_trapping_integer,
                            FloatResultPolicy => flow execute_float_result_policy
                            }
                        );
        Ok(flow)
    }

    fn retire_access_view_occurrences(&mut self) {
        self.access_view_occurrences.clear();
    }

    pub(crate) fn record_retired_structural_home(
        &mut self,
        place: PlaceId,
        value: TerminalStructuralValue,
        origin: Option<ReferenceReferent>,
    ) {
        let machine = self.program.machine_with_body(self.current_machine);
        crate::storage::reference::push_retired_structural_home(
            &mut self.retired_structural_homes,
            machine,
            place,
            value,
            origin,
        );
    }
}

enum ColdStepOutcome {
    Advance,
    EnterMachine { callee_idx: usize },
    Redispatch,
    Yield(TerminalExecutionStatus),
}

enum CompiledTerminatorOutcome {
    SameMachineBlock(usize),
    Resolve { settle: bool },
    Yield(TerminalExecutionStatus),
}
