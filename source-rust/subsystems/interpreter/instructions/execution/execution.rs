// Resumable Terminal Psi execution engine: step dispatch loop, capability
// preflight, processor-state operations, atomic and scalar evaluation, and
// content transformations.
//
// `resume_with_components` is the single entry point for stepping a live
// `TerminalExecution`. On the first resume it closes entry storage and
// captures entry reference backings; on any error it wraps the failure in
// `ExecutionSite` and latches it into `self.failure` so subsequent resumes
// cannot step past a broken invariant. Inside `resume_operations` we resolve
// `(current_machine, current)` once into a `DispatchBlock` and loop over
// operations under the sponsor's `ExecutionMeter`. When a compiled translation
// is present and no accounting lease, pending effect, owned-step control,
// observer, or dirty retired storage interferes, we execute directly through
// `try_execute_compiled_op` and `CompiledTerminator` fast edges without
// re-resolving or projecting runtime indices. Otherwise we collect retired
// descriptor storage, resolve any runtime index projections, verify via
// `projected::validate` that projection did not alter the operation identity
// or call/atomic target, and dispatch through `dispatch_operations!`.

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

#[path = "runtime/cursor.rs"]
mod cursor;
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
use terminal_semantics::validate_empty_erased_invocation_inputs;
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
                    .machines()
                    .get(&self.current_machine)
                    .and_then(|machine| machine.block(&self.current))
                    .and_then(|block| block.operations.get(self.next_operation));
                TerminalInterpretError::ExecutionSite {
                    machine: self.current_machine,
                    block: self.current,
                    operation: operation.map(|operation| operation.id),
                    operation_tag: operation.map(|operation| {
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

        let program = std::sync::Arc::clone(&self.program);
        let resolve_block = |execution: &Self| {
            dispatch::DispatchBlock::resolve(&program, execution.current_machine, execution.current)
        };
        let mut block = resolve_block(self)?;
        let mut needs_resolve = false;
        loop {
            if needs_resolve {
                self.settle_storage_transfers();
                block = resolve_block(self)?;
                needs_resolve = false;
            }
            while let Some(dispatch::DispatchOperation {
                original: operation,
                compiled,
            }) = block.operation(self)?
            {
                // Generic always falls through. Exclude it from both charge routes
                // so it never enters the compiled dispatch table.
                let compiled = compiled.filter(|(_, operation)| {
                    !matches!(operation, crate::instructions::vm::CompiledOp::Generic)
                });
                let direct_charge = compiled.is_some()
                    && !self.retired_storage_dirty
                    && self.awaiting_effect.is_none()
                    && self.owned_step.is_none()
                    && self.call_observations.is_none()
                    && self.entry_results.is_none();
                if direct_charge {
                    if let Err(error) = meter.charge_operation(operation) {
                        return meter_status(error);
                    }
                } else {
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
                    // The block fetch validated both pending sites before any charge.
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
                }
                if let Some((pools, compiled_op)) = compiled
                    && self.call_observations.is_none()
                    && self.awaiting_effect.is_none()
                    && self.owned_step.is_none()
                {
                    let fast_result = self.try_execute_compiled_op(compiled_op, pools, &program)?;
                    if let Some(flow) = fast_result {
                        match flow {
                            OperationFlow::Advance => {
                                if !direct_charge
                                    && self.entry_results.is_some()
                                    && let Some(result) = operation.result.scalar()
                                {
                                    self.observe_completed_entry_result(result.id)?;
                                }
                            }
                            OperationFlow::Redispatch => {
                                block = resolve_block(self)?;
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
                        continue;
                    }
                }
                // A directly charged operation can still decline the compiled path.
                if direct_charge && self.retired_storage_dirty {
                    self.end_binding_lifetimes(None);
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
                                        self.store_scalar(operation, TerminalScalarValue::Boolean(supported))?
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
                                        self.execute_call(operation, &program)?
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
                                        self.execute_call_machine(operation, &program)?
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
                                    BooleanStructuralField => flow execute_boolean_structural_field,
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
                        block = resolve_block(self)?;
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
            let (terminator, compiled) = block.terminator();
            if let Some((pools, compiled)) = compiled {
                let mut successor = None;
                let fast_flow = match compiled {
                    crate::instructions::vm::CompiledTerminator::FastJump(edge) => {
                        successor = Some(block.successor(edge)?);
                        self.try_execute_fast_edge(edge, pools, terminator, meter)?
                    }
                    crate::instructions::vm::CompiledTerminator::FastConditional {
                        cond_slot,
                        when_true,
                        when_false,
                    } => {
                        if let Some(TerminalScalarValue::BooleanBits(cond, _)) =
                            self.values.get_dense(*cond_slot)
                        {
                            let selected = if *cond { when_true } else { when_false };
                            successor = Some(block.successor(selected)?);
                            self.try_execute_fast_edge(selected, pools, terminator, meter)?
                        } else {
                            None
                        }
                    }
                    crate::instructions::vm::CompiledTerminator::FastReturnScalar {
                        value_slot,
                        expected_type,
                        has_primitive_locals,
                        cleanup_actions,
                    } => self.try_execute_fast_return(
                        Some((*value_slot, *expected_type)),
                        *has_primitive_locals,
                        block.primitive_local_places(),
                        cleanup_actions.slice(&pools.cleanups),
                        terminator,
                        meter,
                    )?,
                    crate::instructions::vm::CompiledTerminator::FastReturnUnit {
                        has_primitive_locals,
                        cleanup_actions,
                    } => self.try_execute_fast_return(
                        None,
                        *has_primitive_locals,
                        block.primitive_local_places(),
                        cleanup_actions.slice(&pools.cleanups),
                        terminator,
                        meter,
                    )?,
                    crate::instructions::vm::CompiledTerminator::FastReturnStructural {
                        source,
                        expected_type,
                        expected_qualifications,
                        multiplicity,
                        has_primitive_locals,
                        cleanup_actions,
                    } => self.try_execute_fast_return_structural(
                        *source,
                        *expected_type,
                        expected_qualifications.slice(&pools.domains),
                        *multiplicity,
                        *has_primitive_locals,
                        cleanup_actions.slice(&pools.cleanups),
                        terminator,
                        meter,
                    )?,
                    crate::instructions::vm::CompiledTerminator::Generic => None,
                };
                if let Some(flow) = fast_flow {
                    match flow {
                        TerminatorFlow::Continue => {
                            if let Some(target) = successor {
                                block = target;
                            } else {
                                needs_resolve = true;
                            }
                            continue;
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
            if Self::scalar_trace_enabled() {
                self.trace_scalar_state(format_args!("before terminator {terminator:?}"));
            }
            let flow = match &terminator {
                // The checked actual storage path has no admitted value.
                // Reaching it signals an invalid runtime input or engine
                // invariant; it is neither a language crash nor a return.
                Terminator::EliminateEmpty { .. } => return Err(malformed()),
                Terminator::InvokeNoNormal { .. } => {
                    self.settle_invoke_no_normal(terminator, meter)?
                }
                Terminator::Jump { .. } => self.settle_jump(terminator, meter)?,
                Terminator::Conditional { .. } => self.settle_conditional(terminator, meter)?,
                Terminator::StructuralCase { .. } => {
                    self.settle_structural_case(terminator, meter)?
                }
                Terminator::Return { .. } | Terminator::ReturnUnit { .. } => {
                    self.settle_return(terminator, meter)?
                }
                Terminator::ReturnStructural { .. } => {
                    self.settle_return_structural(terminator, meter)?
                }
                Terminator::Crash { .. } => self.settle_crash(terminator, meter)?,
                Terminator::PrivilegeExit { kind, .. } => {
                    return Err(TerminalInterpretError::UnsupportedCapability(
                        crate::engine::capabilities::TerminalUnsupportedCapability::RegisterAccess {
                            operation: terminal_psi::RegisterOperation::PrivilegeExit(*kind),
                        },
                    ));
                }
                Terminator::ExternalCompletion { .. } => {
                    self.settle_external_completion(terminator, meter)?
                }
            };
            match flow {
                TerminatorFlow::Continue => {
                    needs_resolve = true;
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

    fn retire_access_view_occurrences(&mut self) {
        self.access_view_occurrences.clear();
    }

    pub(crate) fn record_retired_structural_home(
        &mut self,
        place: PlaceId,
        value: TerminalStructuralValue,
        origin: Option<ReferenceReferent>,
    ) {
        let machine = self.program.machines().get(&self.current_machine);
        crate::storage::reference::push_retired_structural_home(
            &mut self.retired_structural_homes,
            machine,
            place,
            value,
            origin,
        );
    }
}
