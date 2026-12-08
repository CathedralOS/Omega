// Evaluated normalized foreign call identity encoding.
//
// `encode` serializes a `LegalizedNormalizedForeignCall` — its import/component/table/kernel
// mechanism, admitted provider execution, boundary-entry plan, exact scalar and structural
// argument homes, runtime indices, result home, callback roster rows, and descriptor input guard
// — as one indivisible record. Empty target names cannot be import locators, so `encode_call_binding`
// reserves the empty target-name discriminant for `SystemCall` entries while keeping existing
// import encodings unchanged. Admitted same-stack contributions encode the requirement identity
// index directly so encode and decode round-trip without consulting the module identity table.

use super::calling::{encode_call_plan, encode_native_place, encode_placement, encode_shape};
use super::structural::encode_external_execution;
use super::structural_types::{encode_string, encode_target_structural_argument};
use super::{
    encode_integer, encode_integer_type, encode_layout, encode_len, encode_option,
    encode_scalar_type,
};
use crate::LegalizedNormalizedForeignCall;
use crate::{
    NormalizedForeignCallBinding, TargetUnitScalarArgumentSource, TargetUnitScalarHomeRequirement,
};
use calling_conventions::encode_state_plan_identity;
use target::ForeignLocatorCandidate;

pub fn encode(bytes: &mut Vec<u8>, call: &LegalizedNormalizedForeignCall) {
    super::calling::encode_suspension_site(bytes, call.suspension_crossing);
    crate::codec_bytes::push_encoded(bytes, call.boundary.get().to_le_bytes());
    encode_external_execution(bytes, call.provider_execution);
    encode_call_binding(bytes, &call.binding);
    encode_len(bytes, call.scalar_arguments.len());
    for argument in &call.scalar_arguments {
        crate::codec_bytes::push_encoded(bytes, argument.parameter_index.to_le_bytes());
        encode_scalar_source(bytes, argument.source);
        encode_placement(bytes, &argument.placement);
    }
    encode_len(bytes, call.structural_arguments.len());
    for argument in &call.structural_arguments {
        encode_target_structural_argument(bytes, argument);
    }
    encode_len(bytes, call.structural_indices.len());
    for indices in &call.structural_indices {
        super::encode_runtime_indices(bytes, indices);
    }
    match &call.result {
        crate::TargetBoundaryResult::Scalar(home) => {
            bytes.push(1);
            encode_scalar_home(bytes, home);
        }
        crate::TargetBoundaryResult::Unit => bytes.push(0),
        crate::TargetBoundaryResult::Structural(home)
        | crate::TargetBoundaryResult::ScalarReference { home, .. } => {
            bytes.push(if call.result.scalar_reference_codec().is_some() {
                3
            } else {
                2
            });
            match &home.origin {
                crate::TargetStructuralHomeOrigin::OperationResult { operation, result } => {
                    bytes.push(0);
                    crate::codec_bytes::push_encoded(bytes, operation.get().to_le_bytes());
                    super::structural::encode_operation_result(bytes, result);
                }
                crate::TargetStructuralHomeOrigin::BlockParameter { block, declaration } => {
                    bytes.push(1);
                    crate::codec_bytes::push_encoded(bytes, block.get().to_le_bytes());
                    super::structural_types::encode_structural_parameter(bytes, declaration);
                }
            }
            match &home.layout {
                crate::TargetStructuralHomeLayout::Aggregate(shape) => {
                    bytes.push(0);
                    encode_shape(bytes, *shape);
                }
                crate::TargetStructuralHomeLayout::Sum(layout) => {
                    bytes.push(1);
                    encode_layout(bytes, layout);
                }
            }
            if let Some(codec) = call.result.scalar_reference_codec() {
                crate::codec_bytes::push_encoded(bytes, codec.to_le_bytes());
            }
        }
    }
    encode_len(bytes, call.callbacks.len());
    for callback in &call.callbacks {
        encode_native_callback_argument(bytes, callback);
    }
    encode_option(bytes, call.descriptor_input, |bytes, guard| {
        crate::codec_bytes::push_encoded(bytes, (guard.count_scalar_argument as u64).to_le_bytes());
        crate::codec_bytes::push_encoded(bytes, (guard.structural_argument as u64).to_le_bytes());
        crate::codec_bytes::push_encoded(bytes, guard.max_bytes.to_le_bytes());
        encode_integer_type(bytes, guard.count_type);
    });
}

pub fn encode_native_callback_argument(
    bytes: &mut Vec<u8>,
    callback: &crate::TargetNativeCallbackArgument,
) {
    crate::codec_bytes::push_encoded(bytes, callback.registrar_machine.get().to_le_bytes());
    crate::codec_bytes::push_encoded(bytes, callback.terminal_operation.get().to_le_bytes());
    crate::codec_bytes::push_encoded(bytes, (callback.placement_index as u64).to_le_bytes());
    encode_machine_function_identity(bytes, &callback.callback_function);
    crate::codec_bytes::push_encoded(bytes, callback.application.parameter.get().to_le_bytes());
    crate::codec_bytes::push_encoded(bytes, callback.application.native_ordinal.to_le_bytes());
    encode_shape(bytes, callback.application.shape);
    encode_placement(bytes, &callback.application.placement);
    encode_native_place(bytes, &callback.destination);
    encode_option(
        bytes,
        callback.field_placements.as_ref(),
        |bytes, placements| {
            calling_conventions::encode_private_callback_placements(bytes, placements);
        },
    );
    encode_call_plan(bytes, &callback.registrar_boundary_entry_plan.call);
    encode_state_plan_identity(bytes, &callback.registrar_boundary_entry_plan.state);
    encode_len(bytes, callback.registrar_context.binders.len());
    for row in &callback.registrar_context.binders {
        crate::codec_bytes::push_encoded(bytes, row.binder.get().to_le_bytes());
        crate::codec_bytes::push_encoded(bytes, row.requirement.get().to_le_bytes());
    }
    encode_len(bytes, callback.registrar_context.demands.len());
    for demand in &callback.registrar_context.demands {
        encode_native_place(bytes, &demand.destination);
        crate::codec_bytes::push_encoded(bytes, demand.requirement.get().to_le_bytes());
    }
    bytes.extend_from_slice(&callback.registrar_application_commitment);
    bytes.push(u8::from(callback.registrar_invokes_callback));
}

pub fn encode_machine_function_identity(
    bytes: &mut Vec<u8>,
    identity: &function_identity::MachineFunctionIdentity,
) {
    bytes.extend_from_slice(&identity.to_bytes());
}

pub fn encode_call_binding(bytes: &mut Vec<u8>, binding: &NormalizedForeignCallBinding) {
    let contribution = match &binding.mechanism {
        crate::NormalizedForeignCallMechanism::FixedActivation(call) => {
            encode_string(bytes, "@fixed-activation");
            call.encode(bytes);
            encode_call_plan(bytes, &binding.boundary_entry_plan.call);
            encode_state_plan_identity(bytes, &binding.boundary_entry_plan.state);
            return;
        }
        crate::NormalizedForeignCallMechanism::CompilerImport {
            import,
            requirement_identity,
            selected_plan,
        } => {
            encode_string(bytes, "@compiler-import");
            bytes.push(import.tag());
            bytes.extend_from_slice(selected_plan);
            encode_string(bytes, requirement_identity);
            encode_call_plan(bytes, &binding.boundary_entry_plan.call);
            encode_state_plan_identity(bytes, &binding.boundary_entry_plan.state);
            return;
        }
        crate::NormalizedForeignCallMechanism::BuildImport {
            stack,
            locator,
            receipt,
            requirement_identity,
        } => {
            encode_string(bytes, "@build-import");
            bytes.extend_from_slice(&stack.commitment());
            encode_locator(bytes, locator);
            bytes.extend_from_slice(receipt);
            encode_string(bytes, requirement_identity);
            encode_call_plan(bytes, &binding.boundary_entry_plan.call);
            encode_state_plan_identity(bytes, &binding.boundary_entry_plan.state);
            return;
        }
        crate::NormalizedForeignCallMechanism::Import {
            locator,
            same_stack_contribution,
        } => {
            encode_locator(bytes, locator);
            same_stack_contribution
        }
        crate::NormalizedForeignCallMechanism::Component {
            locator,
            provider,
            candidate,
            application_commitment,
            same_stack_contribution,
        } => {
            encode_string(bytes, "@component");
            encode_string(bytes, locator.target().target_name());
            bytes.extend_from_slice(&provider.vocabulary_marker.get().to_le_bytes());
            bytes.extend_from_slice(provider.program_fingerprint.as_bytes());
            bytes.extend_from_slice(&candidate.get().to_le_bytes());
            bytes.extend_from_slice(application_commitment);
            bytes.extend_from_slice(locator.image_digest());
            bytes.extend_from_slice(locator.slot_commitment());
            same_stack_contribution
        }
        crate::NormalizedForeignCallMechanism::Table {
            target,
            byte_offset,
            table_operand,
            dispatch_only,
            source,
        } => {
            encode_string(bytes, "@table");
            encode_string(bytes, target.target_name());
            bytes.extend_from_slice(&byte_offset.to_le_bytes());
            bytes.extend_from_slice(&table_operand.to_le_bytes());
            bytes.push(u8::from(*dispatch_only));
            bytes.extend_from_slice(&source.commitment());
            encode_call_plan(bytes, &binding.boundary_entry_plan.call);
            encode_state_plan_identity(bytes, &binding.boundary_entry_plan.state);
            return;
        }
        crate::NormalizedForeignCallMechanism::SystemCall(kernel) => {
            encode_string(bytes, "");
            encode_string(bytes, kernel.target.target_name());
            crate::codec_bytes::push_encoded(bytes, kernel.number.to_le_bytes());
            encode_foreign_execution(bytes, kernel.execution);
            encode_string(bytes, &kernel.requirement_identity);
            encode_call_plan(bytes, &binding.boundary_entry_plan.call);
            encode_state_plan_identity(bytes, &binding.boundary_entry_plan.state);
            return;
        }
    };
    encode_call_plan(bytes, &binding.boundary_entry_plan.call);
    encode_state_plan_identity(bytes, &binding.boundary_entry_plan.state);
    bytes.extend_from_slice(
        &contribution
            .report_identity()
            .normalized_identity()
            .to_le_bytes(),
    );
    bytes.extend_from_slice(&contribution.commitment().as_bytes());
    bytes.extend_from_slice(&contribution.provider_plan_report_identity().to_le_bytes());
    bytes.extend_from_slice(&contribution.provider_plan_commitment().as_bytes());
    crate::codec_bytes::push_encoded(bytes, contribution.requirement_identity().0.to_le_bytes());
    crate::codec_bytes::push_encoded(
        bytes,
        contribution.receipt().normalized_identity().to_le_bytes(),
    );
    crate::codec_bytes::push_encoded(bytes, contribution.bytes().to_le_bytes());
    crate::codec_bytes::push_encoded(bytes, contribution.alignment().to_le_bytes());
}

pub fn encode_foreign_execution(bytes: &mut Vec<u8>, execution: crate::NormalizedForeignExecution) {
    match execution {
        crate::NormalizedForeignExecution::ProviderPlan { report, commitment } => {
            bytes.push(0);
            bytes.extend_from_slice(&report.to_le_bytes());
            bytes.extend_from_slice(&commitment);
        }
        crate::NormalizedForeignExecution::NativeBinding(binding) => {
            bytes.push(1);
            bytes.extend_from_slice(&binding);
        }
    }
}

pub fn encode_locator(bytes: &mut Vec<u8>, locator: &target::NormalizedForeignLocator) {
    encode_string(bytes, locator.target().target_name());
    match locator.locator() {
        ForeignLocatorCandidate::PeByName { library, export } => {
            bytes.push(1);
            encode_bytes(bytes, library);
            encode_bytes(bytes, export);
        }
        ForeignLocatorCandidate::PeByOrdinal { library, ordinal } => {
            bytes.push(2);
            encode_bytes(bytes, library);
            crate::codec_bytes::push_encoded(bytes, ordinal.to_le_bytes());
        }
        ForeignLocatorCandidate::ElfVersioned {
            object,
            symbol,
            version,
        } => {
            bytes.push(3);
            encode_bytes(bytes, object);
            encode_bytes(bytes, symbol);
            encode_bytes(bytes, version);
        }
        ForeignLocatorCandidate::MachODylibSymbol {
            install_name,
            symbol,
        } => {
            bytes.push(4);
            encode_bytes(bytes, install_name);
            encode_bytes(bytes, symbol);
        }
        ForeignLocatorCandidate::WasmImport { module, name } => {
            bytes.push(5);
            encode_bytes(bytes, module);
            encode_bytes(bytes, name);
        }
    }
}

fn encode_bytes(bytes: &mut Vec<u8>, value: &[u8]) {
    encode_len(bytes, value.len());
    bytes.extend_from_slice(value);
}

fn encode_scalar_home(bytes: &mut Vec<u8>, home: &TargetUnitScalarHomeRequirement) {
    crate::codec_bytes::push_encoded(bytes, home.defining_operation.get().to_le_bytes());
    crate::codec_bytes::push_encoded(bytes, home.source_value.get().to_le_bytes());
    encode_scalar_type(bytes, home.scalar_type);
    encode_shape(bytes, home.shape);
}

pub fn encode_scalar_source(bytes: &mut Vec<u8>, source: TargetUnitScalarArgumentSource) {
    match source {
        TargetUnitScalarArgumentSource::IeeeFloatImmediate {
            defining_operation,
            source_value,
            value,
        } => {
            bytes.push(1);
            crate::codec_bytes::push_encoded(bytes, defining_operation.get().to_le_bytes());
            crate::codec_bytes::push_encoded(bytes, source_value.get().to_le_bytes());
            match value {
                semantic_vocabulary::IeeeFloatValue::Binary32(bits) => {
                    bytes.push(1);
                    crate::codec_bytes::push_encoded(bytes, bits.to_le_bytes());
                }
                semantic_vocabulary::IeeeFloatValue::Binary64(bits) => {
                    bytes.push(2);
                    crate::codec_bytes::push_encoded(bytes, bits.to_le_bytes());
                }
            }
        }
        TargetUnitScalarArgumentSource::BlockParameter(parameter) => {
            bytes.push(2);
            crate::codec_bytes::push_encoded(bytes, parameter.block.get().to_le_bytes());
            crate::codec_bytes::push_encoded(bytes, parameter.value.get().to_le_bytes());
            encode_scalar_type(bytes, parameter.scalar_type);
        }
        TargetUnitScalarArgumentSource::Parameter {
            parameter_index,
            source_value,
            scalar_type,
        } => {
            bytes.push(3);
            crate::codec_bytes::push_encoded(bytes, parameter_index.to_le_bytes());
            crate::codec_bytes::push_encoded(bytes, source_value.get().to_le_bytes());
            encode_scalar_type(bytes, scalar_type);
        }
        TargetUnitScalarArgumentSource::IntegerImmediate {
            defining_operation,
            source_value,
            scalar_type,
            value,
        } => {
            bytes.push(4);
            crate::codec_bytes::push_encoded(bytes, defining_operation.get().to_le_bytes());
            crate::codec_bytes::push_encoded(bytes, source_value.get().to_le_bytes());
            encode_integer_type(bytes, scalar_type);
            encode_integer(bytes, value);
        }
        TargetUnitScalarArgumentSource::BooleanImmediate {
            defining_operation,
            source_value,
            value,
        } => {
            bytes.push(5);
            crate::codec_bytes::push_encoded(bytes, defining_operation.get().to_le_bytes());
            crate::codec_bytes::push_encoded(bytes, source_value.get().to_le_bytes());
            bytes.push(u8::from(value));
        }
        TargetUnitScalarArgumentSource::Home(home) => {
            bytes.push(6);
            encode_scalar_home(bytes, &home);
        }
    }
}

impl LegalizedNormalizedForeignCall {
    pub fn canonical_bytes(&self) -> Vec<u8> {
        let mut bytes = Vec::new();
        encode(&mut bytes, self);
        bytes
    }

    pub fn canonical_bytes_with_effects(
        &self,
        effect: operation_evidence::provenance::EffectLink,
        ownership: &[operation_evidence::provenance::OwnershipEvent],
    ) -> Vec<u8> {
        let mut bytes = self.canonical_bytes();
        super::structural::encode_effect(&mut bytes, effect);
        super::structural::encode_ownership_roster(&mut bytes, ownership);
        bytes
    }
}
