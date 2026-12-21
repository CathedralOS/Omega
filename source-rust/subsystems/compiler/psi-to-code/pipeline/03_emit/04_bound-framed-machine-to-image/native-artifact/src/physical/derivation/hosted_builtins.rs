// Derives physical evidence children for closed hosted-builtin settlements, verifying declared scalar argument/result custody and unchanged instruction bytes across machine, object, and image.

use crate::BoundaryTraitSettlementRole;
use crate::CompilerBuiltinResult;
use crate::CompilerBuiltinScalarArgument;
use crate::NativeCompilerBuiltinCatalogIdentity;
use crate::NativePhysicalChild;
use crate::NativePhysicalOccurrence;
use crate::NativeSelectedProviderPlanDigest;
use crate::OptimizedBoundaryOccurrence;
use crate::PhysicalChildParent;
use crate::PhysicalRelocationDisposition;
use crate::physical::derivation::evidence::PhysicalChildPlacement;
use crate::physical::derivation::evidence::span;
use crate::physical::derivation::evidence::text_relocation_overlaps;
use crate::physical::derivation::settlement_identity::hosted_builtin_settlement_identity;
use crate::physical::native_byte_span;
use machine_code::BoundaryExecutionRecord;
use machine_code::InternalUnitScalarArgumentSourceRecord;
use semantic_vocabulary::IntegerSign;
use semantic_vocabulary::IntegerType;
use semantic_vocabulary::IntegerValue;
use semantic_vocabulary::ScalarType;
use target::Architecture;
use target::NativeTarget;
use target_vocabulary::BoundaryRealization;
use target_vocabulary::CompilerBuiltinExecution;
use target_vocabulary::HostedExitProcessI32Realization;
use target_vocabulary::HostedWriteByteI32Realization;
use target_vocabulary::MachineRegister;

enum HostedScalarArgumentForm {
    Immediate {
        scalar: fn() -> ScalarType,
        destination: fn(Architecture) -> Option<MachineRegister>,
    },
    RuntimeScalar {
        source: Option<fn(&InternalUnitScalarArgumentSourceRecord) -> bool>,
    },
}

pub(crate) struct HostedBuiltinSettlement {
    execution: CompilerBuiltinExecution,
    realization: BoundaryRealization,
    supports_target: fn(NativeTarget) -> bool,
    scalar_forms: &'static [HostedScalarArgumentForm], // Admitted scalar argument shapes tried in order; first match wins.
    identity_tags: [u8; 2], // Domain-unique `[execution_tag, realization_tag]` pair hashed into `hosted_builtin_settlement_identity`.
}

const HOSTED_BUILTIN_SETTLEMENTS: &[HostedBuiltinSettlement] = &[
    HostedBuiltinSettlement {
        execution: CompilerBuiltinExecution::HostedExitProcessI32,
        realization: BoundaryRealization::HostedExitProcessI32(HostedExitProcessI32Realization),
        supports_target: HostedExitProcessI32Realization::supports_target,
        scalar_forms: &[
            HostedScalarArgumentForm::Immediate {
                scalar: i32_scalar,
                destination: process_exit_argument_destination,
            },
            HostedScalarArgumentForm::RuntimeScalar {
                source: Some(selected_process_exit_i32_source),
            },
        ],
        identity_tags: [1, 1],
    },
    HostedBuiltinSettlement {
        execution: CompilerBuiltinExecution::HostedWriteByteI32,
        realization: BoundaryRealization::HostedWriteByteI32(HostedWriteByteI32Realization),
        supports_target: HostedWriteByteI32Realization::supports_target,
        scalar_forms: &[HostedScalarArgumentForm::RuntimeScalar { source: None }],
        identity_tags: [2, 2],
    },
];

pub(crate) fn hosted_builtin_settlement(
    settlement: &machine_code::BoundarySettlementRecord,
) -> Option<&'static HostedBuiltinSettlement> {
    let BoundaryExecutionRecord::CompilerBuiltin(execution) = settlement.execution else {
        return None;
    };
    let builtin = match execution {
        CompilerBuiltinExecution::HostedExitProcessI32 => &HOSTED_BUILTIN_SETTLEMENTS[0],
        CompilerBuiltinExecution::HostedWriteByteI32 => &HOSTED_BUILTIN_SETTLEMENTS[1],
        CompilerBuiltinExecution::FixedActivation(_)
        | CompilerBuiltinExecution::EmptyRunRelease
        | CompilerBuiltinExecution::RunPartition(_)
        | CompilerBuiltinExecution::RunSlice(_)
        | CompilerBuiltinExecution::ByteRun(_)
        | CompilerBuiltinExecution::ZeroedRun
        | CompilerBuiltinExecution::CoreResident(_)
        | CompilerBuiltinExecution::CoreResidentPinnedFieldMut
        | CompilerBuiltinExecution::CoreEach(_)
        | CompilerBuiltinExecution::StaticInterrupt { .. }
        | CompilerBuiltinExecution::AccessLifecycle { .. }
        | CompilerBuiltinExecution::AccessorScalarAccess { .. }
        | CompilerBuiltinExecution::ProgramImageRetainedSuffixStart
        | CompilerBuiltinExecution::ProgramStorageEntry
        | CompilerBuiltinExecution::WasmMemoryGrow
        | CompilerBuiltinExecution::WasmAtomicWait32
        | CompilerBuiltinExecution::WasmAtomicWait64
        | CompilerBuiltinExecution::WasmAtomicNotify
        | CompilerBuiltinExecution::AlphaConsoleReadByte
        | CompilerBuiltinExecution::AlphaConsoleWriteByte
        | CompilerBuiltinExecution::NearestIeeeFloatArithmetic { .. } => return None,
    };
    (builtin.realization == settlement.realization).then_some(builtin)
}

fn i32_scalar() -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 32).expect("i32 is valid"))
}

fn process_exit_argument_destination(architecture: Architecture) -> Option<MachineRegister> {
    match architecture {
        Architecture::X86_64 => Some(MachineRegister::X86Rdi),
        Architecture::Aarch64 => Some(MachineRegister::Aarch64X(0)),
        Architecture::Riscv64
        | Architecture::Alpha
        | Architecture::Wasm32
        | Architecture::Wasm64 => None,
    }
}

fn selected_process_exit_i32_source(source: &InternalUnitScalarArgumentSourceRecord) -> bool {
    matches!(
        source,
        InternalUnitScalarArgumentSourceRecord::SelectedProcessExit {
            scalar_type,
            ..
        } if *scalar_type == i32_scalar()
    )
}

fn signed_immediate_fits_declared(immediate: IntegerValue, scalar_type: ScalarType) -> bool {
    let (ScalarType::Integer(integer), IntegerValue::Signed(value)) = (scalar_type, immediate)
    else {
        return false;
    };
    match integer.bits() {
        Some(8) => i8::try_from(value).is_ok(),
        Some(16) => i16::try_from(value).is_ok(),
        Some(32) => i32::try_from(value).is_ok(),
        Some(64) => i64::try_from(value).is_ok(),
        Some(128) => true,
        _ => false,
    }
}

fn bind_scalar_form(
    form: &HostedScalarArgumentForm,
    settlement: &machine_code::BoundarySettlementRecord,
    architecture: Architecture,
) -> Option<CompilerBuiltinScalarArgument> {
    match form {
        HostedScalarArgumentForm::Immediate {
            scalar,
            destination,
        } => match (
            settlement.scalar_arguments.as_slice(),
            settlement.runtime_scalar_arguments.as_slice(),
        ) {
            ([argument], [])
                if argument.scalar_type == scalar()
                    && signed_immediate_fits_declared(argument.immediate, argument.scalar_type)
                    && Some(argument.destination) == destination(architecture) =>
            {
                Some(CompilerBuiltinScalarArgument::Immediate(*argument))
            }
            _ => None,
        },
        HostedScalarArgumentForm::RuntimeScalar { source } => match (
            settlement.scalar_arguments.as_slice(),
            settlement.runtime_scalar_arguments.as_slice(),
        ) {
            ([], [argument]) if source.is_none_or(|source| source(&argument.source)) => Some(
                CompilerBuiltinScalarArgument::RuntimeScalar(argument.clone()),
            ),
            _ => None,
        },
    }
}

pub(super) fn derive_hosted_builtin_child(
    builtin: &HostedBuiltinSettlement,
    occurrence: &OptimizedBoundaryOccurrence,
    placement: PhysicalChildPlacement,
    requirement_identity: &str,
    selected_plan_digest: NativeSelectedProviderPlanDigest,
    target: NativeTarget,
    object: &image_emission::ObjectArtifact,
    image: &[u8],
    installed: &image_emission::ObjectBoundarySettlement,
) -> Result<NativePhysicalChild, &'static str> {
    let settlement = &installed.settlement;
    if !(builtin.supports_target)(target) {
        return Err("hosted builtin physical child requires a canonical supported target");
    }
    let Some(scalar_argument) = builtin
        .scalar_forms
        .iter()
        .find_map(|form| bind_scalar_form(form, settlement, target.architecture))
    else {
        return Err("hosted builtin physical child does not carry its declared scalar custody");
    };
    if !settlement.arguments.is_empty()
        || !settlement.byte_sequence_arguments.is_empty()
        || !settlement.completion_claim_sources.is_empty()
        || !settlement.completion_receipts.is_empty()
        || !settlement.completion_provider_custody.is_empty()
    {
        return Err("hosted builtin settlement custody is incomplete or substituted");
    }
    if !settlement.native_result.is_unit() {
        return Err("hosted builtin settlement changed its declared unit result");
    }
    let result = CompilerBuiltinResult::Unit;
    if settlement.byte_count == 0 {
        return Err("hosted builtin physical child requires a nonempty emitted span");
    }
    let function = object
        .function_on_machine(occurrence.machine())
        .ok_or("hosted builtin physical child names an absent object function")?;
    let expected_object_offset = function
        .text_offset
        .checked_add(settlement.code_offset)
        .ok_or("hosted builtin physical child object span overflow")?;
    if installed.text_offset != expected_object_offset {
        return Err("hosted builtin physical child object span is detached");
    }
    let machine_span = native_byte_span(settlement.code_offset, settlement.byte_count);
    let object_span = native_byte_span(installed.text_offset, settlement.byte_count);
    let machine_bytes = span(function.bytes(object), machine_span)?;
    let object_bytes = span(object.text_bytes(), object_span)?;
    let final_image_bytes = span(image, object_span)?;
    if machine_bytes != object_bytes || object_bytes != final_image_bytes {
        return Err("hosted builtin physical child bytes changed across physical custody");
    }
    let object_end = installed
        .text_offset
        .checked_add(settlement.byte_count)
        .ok_or("hosted builtin physical child relocation span overflow")?;
    if text_relocation_overlaps(object, (installed.text_offset, object_end)) {
        return Err("hosted builtin physical child unexpectedly contains a relocation");
    }

    let parent_identity = hosted_builtin_settlement_identity(
        occurrence,
        requirement_identity,
        selected_plan_digest,
        target,
        builtin.identity_tags,
        Some(&scalar_argument),
        &result,
    )?;
    let role = BoundaryTraitSettlementRole::CompilerBuiltin {
        catalog: NativeCompilerBuiltinCatalogIdentity::HostedV1,
        execution: builtin.execution,
        realization: builtin.realization,
        scalar_argument: Some(scalar_argument),
        result,
    };
    let parent =
        PhysicalChildParent::BoundaryTraitSettlement(crate::physical::BoundaryTraitSettlement {
            occurrence: *occurrence,
            requirement_identity: requirement_identity.to_owned(),
            selected_supply: selected_plan_digest.into(),
            target,
            role,
            identity: parent_identity,
        });
    placement.seal_boundary(
        parent,
        NativePhysicalOccurrence::Boundary(occurrence.identity()),
        machine_span,
        object_span,
        object_bytes,
        PhysicalRelocationDisposition::DirectInstructionBytes,
    )
}

#[cfg(test)]
mod width_tests;
