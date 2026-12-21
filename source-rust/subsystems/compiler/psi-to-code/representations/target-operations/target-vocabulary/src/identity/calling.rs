// Canonical identity byte encoders for calling plans, legalized calls, and boundary execution
// and realization bindings.

use super::structural::encode_call_source;
use super::structural_types::{
    encode_claim_transfers, encode_structural_argument, encode_target_structural_argument,
};
use super::{
    encode_access_call_bindings, encode_ids, encode_len, encode_option, encode_register,
    encode_scalar_type,
};
use crate::{
    BoundaryExecutionBinding, BoundaryRealization, BoundarySettlementBinding,
    BoundarySettlementRealization, CompilerBuiltinExecution,
};
use crate::{
    LegalizedBoundarySettlement, LegalizedScalarArgument, LegalizedScalarCall,
    LegalizedStructuralContract,
};
use calling_conventions::{
    CallPlan, CallbackMaterialization, CallingPolicy, EntryControl, IndirectPointerLocation,
    NativePlace, SystemVEightbyteClass, ValueClass, ValueLocation, ValuePlacement, ValueShape,
};

pub fn encode_call_plan(bytes: &mut Vec<u8>, plan: &CallPlan) {
    bytes.push(match plan.policy {
        CallingPolicy::MicrosoftX64 => 1,
        CallingPolicy::SystemVAMD64 => 2,
        CallingPolicy::Aapcs64 => 3,
        CallingPolicy::LinuxSyscallX86_64 => 4,
        CallingPolicy::LinuxSyscallAarch64 => 5,
        CallingPolicy::DarwinAapcs64 => 6,
        CallingPolicy::Wasm32Core => 7,
        CallingPolicy::Wasm64Core => 8,
        CallingPolicy::WasmCanonicalAbi => 9,
        CallingPolicy::Alpha => 10,
        CallingPolicy::RiscvLp64d => 11,
        CallingPolicy::LinuxSyscallRiscv64 => 12,
    });
    encode_len(bytes, plan.parameters.len());
    for placement in &plan.parameters {
        encode_placement(bytes, placement);
    }
    encode_option(bytes, plan.result.as_ref(), encode_placement);
    encode_len(bytes, plan.callback_materializations.len());
    for materialization in &plan.callback_materializations {
        encode_callback_materialization(bytes, materialization);
    }
    encode_len(bytes, plan.ordinary_clobbers.as_slice().len());
    for register in plan.ordinary_clobbers.as_slice() {
        encode_register(bytes, *register);
    }
    crate::codec_bytes::push_encoded(bytes, plan.stack_alignment.to_le_bytes());
    crate::codec_bytes::push_encoded(bytes, plan.shadow_bytes.to_le_bytes());
    match plan.entry_control {
        EntryControl::CallReturn => bytes.push(1),
        EntryControl::SupervisorCall {
            number_register,
            immediate,
        } => {
            bytes.push(2);
            encode_register(bytes, number_register);
            crate::codec_bytes::push_encoded(bytes, immediate.to_le_bytes());
        }
        EntryControl::InterruptReturn => bytes.push(3),
    }
}

pub fn encode_callback_materialization(bytes: &mut Vec<u8>, row: &CallbackMaterialization) {
    crate::codec_bytes::push_encoded(bytes, row.binder.get().to_le_bytes());
    encode_native_place(bytes, &row.destination);
}

pub fn encode_native_place(bytes: &mut Vec<u8>, destination: &NativePlace) {
    match destination {
        NativePlace::Parameter(parameter) => {
            bytes.push(1);
            crate::codec_bytes::push_encoded(bytes, parameter.get().to_le_bytes());
        }
        NativePlace::Field {
            parameter,
            layout,
            field_path,
        } => {
            bytes.push(2);
            crate::codec_bytes::push_encoded(bytes, parameter.get().to_le_bytes());
            crate::codec_bytes::push_encoded(bytes, layout.get().to_le_bytes());
            encode_len(bytes, field_path.len());
            for slot in field_path {
                crate::codec_bytes::push_encoded(bytes, slot.get().to_le_bytes());
            }
        }
    }
}

pub fn encode_placement(bytes: &mut Vec<u8>, placement: &ValuePlacement) {
    encode_shape(bytes, placement.shape);
    encode_len(bytes, placement.locations.len());
    for location in &placement.locations {
        match *location {
            ValueLocation::Register {
                register,
                value_byte_offset,
                byte_size,
            } => {
                bytes.push(1);
                encode_register(bytes, register);
                crate::codec_bytes::push_encoded(bytes, value_byte_offset.to_le_bytes());
                crate::codec_bytes::push_encoded(bytes, byte_size.to_le_bytes());
            }
            ValueLocation::Stack {
                stack_byte_offset,
                value_byte_offset,
                byte_size,
                alignment,
            } => {
                bytes.push(2);
                crate::codec_bytes::push_encoded(bytes, stack_byte_offset.to_le_bytes());
                crate::codec_bytes::push_encoded(bytes, value_byte_offset.to_le_bytes());
                crate::codec_bytes::push_encoded(bytes, byte_size.to_le_bytes());
                crate::codec_bytes::push_encoded(bytes, alignment.to_le_bytes());
            }
            ValueLocation::Indirect {
                pointer,
                copy_stack_byte_offset,
                byte_size,
                alignment,
            } => {
                bytes.push(3);
                encode_indirect_pointer(bytes, pointer);
                encode_option(bytes, copy_stack_byte_offset, |bytes, offset| {
                    crate::codec_bytes::push_encoded(bytes, offset.to_le_bytes())
                });
                crate::codec_bytes::push_encoded(bytes, byte_size.to_le_bytes());
                crate::codec_bytes::push_encoded(bytes, alignment.to_le_bytes());
            }
        }
    }
}

pub fn encode_indirect_pointer(bytes: &mut Vec<u8>, pointer: IndirectPointerLocation) {
    match pointer {
        IndirectPointerLocation::Register(register) => {
            bytes.push(1);
            encode_register(bytes, register);
        }
        IndirectPointerLocation::Stack {
            stack_byte_offset,
            alignment,
        } => {
            bytes.push(2);
            crate::codec_bytes::push_encoded(bytes, stack_byte_offset.to_le_bytes());
            crate::codec_bytes::push_encoded(bytes, alignment.to_le_bytes());
        }
    }
}

pub fn encode_shape(bytes: &mut Vec<u8>, shape: ValueShape) {
    match shape.class {
        ValueClass::Integer => bytes.push(1),
        ValueClass::IntegerAggregate => bytes.push(7),
        ValueClass::Float => bytes.push(2),
        ValueClass::Vector128 => bytes.push(8),
        ValueClass::BorrowedReference => bytes.push(5),
        ValueClass::BorrowedScalarReference => bytes.push(6),
        ValueClass::HomogeneousFloatAggregate { members } => {
            bytes.push(3);
            bytes.push(members);
        }
        ValueClass::SystemVAggregate { first, second } => {
            bytes.push(4);
            encode_eightbyte_class(bytes, first);
            encode_eightbyte_class(bytes, second);
        }
    }
    crate::codec_bytes::push_encoded(bytes, shape.byte_size.to_le_bytes());
    crate::codec_bytes::push_encoded(bytes, shape.alignment.to_le_bytes());
}

pub fn encode_eightbyte_class(bytes: &mut Vec<u8>, class: SystemVEightbyteClass) {
    bytes.push(match class {
        SystemVEightbyteClass::Integer => 1,
        SystemVEightbyteClass::Sse => 2,
    });
}

pub(super) fn encode_suspension_site(
    bytes: &mut Vec<u8>,
    site: Option<semantic_vocabulary::SuspensionCrossingId>,
) {
    // Zero is not a suspension identity.
    bytes.extend_from_slice(&site.map_or(0, |crossing| crossing.get()).to_le_bytes());
}

pub fn encode_call(bytes: &mut Vec<u8>, call: &LegalizedScalarCall) {
    encode_suspension_site(bytes, call.suspension_crossing);
    encode_access_call_bindings(bytes, &call.access_bindings);
    encode_option(bytes, call.structural_result.as_ref(), |bytes, result| {
        super::structural::encode_operation_result(bytes, result)
    });
    encode_len(bytes, call.descriptor_origins.len());
    for origin in &call.descriptor_origins {
        match origin {
            crate::LegalizedDescriptorOrigin::Opaque => bytes.push(3),
            crate::LegalizedDescriptorOrigin::Empty => bytes.push(2),
            crate::LegalizedDescriptorOrigin::Argument {
                source,
                exact,
                indirect,
            } => {
                bytes.push(0);
                encode_structural_argument(bytes, source);
                bytes.push(u8::from(*exact));
                bytes.push(u8::from(*indirect));
            }
            crate::LegalizedDescriptorOrigin::Literal { machine, place } => {
                bytes.push(1);
                crate::codec_bytes::push_encoded(bytes, machine.get().to_le_bytes());
                crate::codec_bytes::push_encoded(bytes, place.get().to_le_bytes());
            }
        }
    }
    encode_call_source(bytes, &call.source);
    bytes.extend_from_slice(&call.target.canonical_bytes());
    encode_call_plan(bytes, &call.call_plan);
    encode_len(bytes, call.arguments.len());
    for argument in &call.arguments {
        match argument {
            LegalizedScalarArgument::Scalar { source, placement } => {
                bytes.push(0);
                crate::codec_bytes::push_encoded(bytes, source.value.get().to_le_bytes());
                encode_scalar_type(bytes, source.scalar_type);
                encode_placement(bytes, placement);
            }
            LegalizedScalarArgument::Structural {
                semantic,
                target,
                indices,
            } => {
                bytes.push(1);
                encode_structural_argument(bytes, semantic);
                encode_target_structural_argument(bytes, target);
                super::encode_runtime_indices(bytes, indices);
            }
        }
    }
    bytes.push(2); // The result placement is followed by the counted claim-transfer roster.
    encode_option(bytes, call.result_placement.as_ref(), encode_placement);
    encode_claim_transfers(bytes, &call.claim_transfers);
    encode_ids(
        bytes,
        call.requirement_obligations.iter().map(|value| value.get()),
    );
    let crashes = psi_declaration_encoding::crash_routes::encode_crash_route_buckets(
        &call.crash_continuations,
    )
    .expect("canonical call crash continuations");
    encode_len(bytes, crashes.len());
    bytes.extend_from_slice(&crashes);
}

impl LegalizedStructuralContract {
    pub fn canonical_bytes(&self) -> Vec<u8> {
        let mut bytes = Vec::new();
        super::encode_structural_contract(&mut bytes, self, &mut None);
        bytes
    }
}

impl LegalizedScalarCall {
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

    pub fn canonical_bytes(&self) -> Vec<u8> {
        let mut bytes = Vec::new();
        encode_call(&mut bytes, self);
        bytes
    }
}

impl LegalizedBoundarySettlement {
    pub fn canonical_bytes(&self) -> Vec<u8> {
        let mut bytes = Vec::new();
        super::structural::encode_boundary_settlement(&mut bytes, self);
        bytes
    }
}

// @Volatile: discriminant tags are hashed into unit identities; keep existing tag numbers fixed.
pub fn encode_boundary_execution_identity(
    bytes: &mut Vec<u8>,
    execution: BoundaryExecutionBinding,
) {
    match execution {
        BoundaryExecutionBinding::CompilerBuiltin(CompilerBuiltinExecution::FixedActivation(
            binding,
        )) => {
            bytes.push(12);
            binding.encode(bytes);
        }
        BoundaryExecutionBinding::CompilerBuiltin(CompilerBuiltinExecution::EmptyRunRelease) => {
            bytes.push(9)
        }
        BoundaryExecutionBinding::CompilerBuiltin(CompilerBuiltinExecution::RunPartition(
            operation,
        )) => {
            bytes.push(13);
            bytes.push(match operation {
                language_core::sealed_intrinsics::RunPartitionOperation::Split => 0,
                language_core::sealed_intrinsics::RunPartitionOperation::Merge => 1,
            });
        }
        BoundaryExecutionBinding::CompilerBuiltin(CompilerBuiltinExecution::RunSlice(
            operation,
        )) => {
            bytes.push(14);
            bytes.push(match operation {
                language_core::sealed_intrinsics::RunSliceOperation::Shared => 0,
                language_core::sealed_intrinsics::RunSliceOperation::Mutable => 1,
            });
        }
        BoundaryExecutionBinding::CompilerBuiltin(CompilerBuiltinExecution::ByteRun(operation)) => {
            bytes.push(15);
            bytes.push(match operation {
                language_core::sealed_intrinsics::ByteRunOperation::InitializeZeroedBytes => 0,
                language_core::sealed_intrinsics::ByteRunOperation::RetireByteRun => 1,
                language_core::sealed_intrinsics::ByteRunOperation::RetirePlainRun => 2,
            });
        }
        BoundaryExecutionBinding::CompilerBuiltin(CompilerBuiltinExecution::ZeroedRun) => {
            bytes.push(16);
        }
        BoundaryExecutionBinding::CompilerBuiltin(CompilerBuiltinExecution::CoreResident(
            operation,
        )) => {
            bytes.push(19);
            bytes.push(operation as u8);
        }
        BoundaryExecutionBinding::CompilerBuiltin(
            CompilerBuiltinExecution::CoreResidentPinnedFieldMut,
        ) => {
            bytes.push(20);
        }
        BoundaryExecutionBinding::CompilerBuiltin(CompilerBuiltinExecution::CoreEach(
            operation,
        )) => {
            bytes.push(21);
            bytes.push(operation as u8);
        }
        BoundaryExecutionBinding::CompilerBuiltin(CompilerBuiltinExecution::StaticInterrupt {
            boundary,
            operation,
        }) => {
            bytes.push(10);
            bytes.extend_from_slice(&boundary.get().to_le_bytes());
            bytes.push(operation.code());
        }
        BoundaryExecutionBinding::CompilerBuiltin(CompilerBuiltinExecution::AccessLifecycle {
            boundary,
            operation,
        }) => {
            bytes.push(8);
            bytes.extend_from_slice(&boundary.get().to_le_bytes());
            bytes.push(match operation {
                terminal_psi::TerminalAccessLifecycleOperation::Initialize => 0,
                terminal_psi::TerminalAccessLifecycleOperation::MoveOut => 1,
                terminal_psi::TerminalAccessLifecycleOperation::View => 2,
                terminal_psi::TerminalAccessLifecycleOperation::Relocate => 3,
            });
        }
        BoundaryExecutionBinding::CompilerBuiltin(
            CompilerBuiltinExecution::ProgramStorageEntry,
        ) => bytes.push(7),
        BoundaryExecutionBinding::CompilerBuiltin(
            CompilerBuiltinExecution::ProgramImageRetainedSuffixStart,
        ) => bytes.push(6),
        BoundaryExecutionBinding::CompilerBuiltin(
            CompilerBuiltinExecution::AccessorScalarAccess {
                contract,
                placement_commitment,
                access_slot,
                operation,
            },
        ) => {
            bytes.push(5);
            bytes.extend_from_slice(&contract);
            bytes.extend_from_slice(&placement_commitment);
            bytes.extend_from_slice(&access_slot.to_le_bytes());
            bytes.push(operation as u8);
        }
        BoundaryExecutionBinding::AdmittedProvider(provider) => {
            bytes.push(0);
            super::structural::encode_provider_execution(bytes, provider);
        }
        BoundaryExecutionBinding::NativeBinding(native) => {
            bytes.push(11);
            super::structural::encode_external_execution(
                bytes,
                crate::ExternalExecutionBinding::NativeBinding(native),
            );
        }
        BoundaryExecutionBinding::CompilerBuiltin(
            CompilerBuiltinExecution::HostedExitProcessI32,
        ) => bytes.push(1),
        BoundaryExecutionBinding::CompilerBuiltin(CompilerBuiltinExecution::HostedWriteByteI32) => {
            bytes.push(3)
        }
        BoundaryExecutionBinding::CompilerBuiltin(CompilerBuiltinExecution::WasmMemoryGrow) => {
            bytes.push(13)
        }
        BoundaryExecutionBinding::CompilerBuiltin(CompilerBuiltinExecution::WasmAtomicWait32) => {
            bytes.push(14)
        }
        BoundaryExecutionBinding::CompilerBuiltin(CompilerBuiltinExecution::WasmAtomicWait64) => {
            bytes.push(15)
        }
        BoundaryExecutionBinding::CompilerBuiltin(CompilerBuiltinExecution::WasmAtomicNotify) => {
            bytes.push(16)
        }
        BoundaryExecutionBinding::CompilerBuiltin(
            CompilerBuiltinExecution::AlphaConsoleReadByte,
        ) => bytes.push(17),
        BoundaryExecutionBinding::CompilerBuiltin(
            CompilerBuiltinExecution::AlphaConsoleWriteByte,
        ) => bytes.push(18),
        BoundaryExecutionBinding::CompilerBuiltin(
            CompilerBuiltinExecution::NearestIeeeFloatArithmetic { operation, format },
        ) => {
            bytes.push(4);
            bytes.push(operation.ordinal());
            encode_scalar_type(bytes, semantic_vocabulary::ScalarType::IeeeFloat(format));
        }
    }
}

pub fn encode_binding(bytes: &mut Vec<u8>, binding: &BoundarySettlementBinding) {
    crate::codec_bytes::push_encoded(bytes, binding.boundary.get().to_le_bytes());
    encode_boundary_execution_identity(bytes, binding.execution);
    match &binding.realization {
        BoundarySettlementRealization::NormalizedForeignCall(call) => {
            bytes.push(8);
            super::normalized_foreign::encode_call_binding(bytes, call);
        }
        BoundarySettlementRealization::Builtin(realization) => match realization {
            BoundaryRealization::EmptyRunRelease => bytes.push(12),
            BoundaryRealization::RunPartition(operation) => {
                bytes.push(14);
                bytes.push(match operation {
                    language_core::sealed_intrinsics::RunPartitionOperation::Split => 0,
                    language_core::sealed_intrinsics::RunPartitionOperation::Merge => 1,
                });
            }
            BoundaryRealization::RunSlice(operation) => {
                bytes.push(15);
                bytes.push(match operation {
                    language_core::sealed_intrinsics::RunSliceOperation::Shared => 0,
                    language_core::sealed_intrinsics::RunSliceOperation::Mutable => 1,
                });
            }
            BoundaryRealization::ByteRun(operation) => {
                bytes.push(16);
                bytes.push(match operation {
                    language_core::sealed_intrinsics::ByteRunOperation::InitializeZeroedBytes => 0,
                    language_core::sealed_intrinsics::ByteRunOperation::RetireByteRun => 1,
                    language_core::sealed_intrinsics::ByteRunOperation::RetirePlainRun => 2,
                });
            }
            BoundaryRealization::ZeroedRun { element } => {
                bytes.push(17);
                bytes.extend_from_slice(&element.get().to_le_bytes());
            }
            BoundaryRealization::CoreResident(operation) => {
                bytes.push(20);
                bytes.push(*operation as u8);
            }
            BoundaryRealization::CoreResidentPinnedFieldMut { owner, field } => {
                bytes.push(21);
                bytes.extend_from_slice(&owner.get().to_le_bytes());
                bytes.extend_from_slice(&field.get().to_le_bytes());
            }
            BoundaryRealization::CoreEach(operation) => {
                bytes.push(22);
                bytes.push(*operation as u8);
            }
            BoundaryRealization::StaticInterrupt {
                boundary,
                operation,
            } => {
                bytes.push(13);
                bytes.extend_from_slice(&boundary.get().to_le_bytes());
                bytes.push(operation.code());
            }
            BoundaryRealization::AccessLifecycle { boundary } => {
                bytes.push(11);
                bytes.extend_from_slice(&boundary.get().to_le_bytes());
            }
            BoundaryRealization::ProgramImageRetainedSuffixStart => bytes.push(10),
            BoundaryRealization::WasmIntrinsic => bytes.push(17),
            BoundaryRealization::AlphaConsoleReadByte => bytes.push(18),
            BoundaryRealization::AlphaConsoleWriteByte => bytes.push(19),
            BoundaryRealization::AccessorScalarAccess(access) => {
                bytes.push(9);
                bytes.extend_from_slice(&access.contract);
                encode_accessor_scalar_demand(bytes, access.demand);
            }
            BoundaryRealization::MetadataOnlyPort(port) => {
                bytes.push(0);
                crate::codec_bytes::push_encoded(bytes, port.effect_operation.get().to_le_bytes());
                crate::codec_bytes::push_encoded(bytes, port.service.get().to_le_bytes());
                crate::codec_bytes::push_encoded(bytes, port.port.to_le_bytes());
                bytes.push(port.value);
            }
            BoundaryRealization::DirectPortReadU8(port) => {
                bytes.push(1);
                crate::codec_bytes::push_encoded(bytes, port.service.get().to_le_bytes());
                crate::codec_bytes::push_encoded(bytes, port.port.to_le_bytes());
            }
            BoundaryRealization::LinuxWriteLine(_) => bytes.push(2),
            BoundaryRealization::HostedExitProcessI32(_) => bytes.push(3),
            BoundaryRealization::HostedWriteByteI32(_) => bytes.push(5),
            BoundaryRealization::ClaimCompletionOnly(_) => bytes.push(6),
            BoundaryRealization::NearestIeeeFloatArithmetic(float) => {
                bytes.push(7);
                bytes.push(float.operation.ordinal());
                encode_scalar_type(
                    bytes,
                    semantic_vocabulary::ScalarType::IeeeFloat(float.format),
                );
            }
        },
    }
}

pub fn encode_accessor_scalar_demand(
    bytes: &mut Vec<u8>,
    demand: terminal_psi::AccessorScalarBoundaryDemand,
) {
    for identity in [
        demand.boundary.get(),
        demand.carrier.get(),
        demand.schema.get(),
        demand.accessor.get(),
    ] {
        bytes.extend_from_slice(&identity.to_le_bytes());
    }
    bytes.extend_from_slice(&demand.view_field.0.to_le_bytes());
    bytes.extend_from_slice(&demand.access_slot.to_le_bytes());
    bytes.extend_from_slice(&demand.placement_commitment);
    bytes.push(demand.operation as u8);
    bytes.push(demand.access as u8);
    match demand.value {
        terminal_psi::AccessorValue::Scalar(scalar) => {
            encode_scalar_type(bytes, scalar);
        }
        terminal_psi::AccessorValue::Structural(structural) => {
            bytes.push(0xff);
            bytes.extend_from_slice(&structural.get().to_le_bytes());
        }
    }
    bytes.extend_from_slice(&demand.byte_offset.to_le_bytes());
    bytes.extend_from_slice(&demand.transfer_width_bits.to_le_bytes());
    bytes.extend_from_slice(&demand.placement_byte_extent.to_le_bytes());
    bytes.push(demand.observation as u8);
}

#[cfg(test)]
mod tests;
