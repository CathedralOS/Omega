// Inversion-of-control host adapter for `{omega}/language/core/types/provider.omg`
// `ProviderLoader<R>::load_provider(image: @[u8], description: @[u8]) -> Provider<R>`
// and its live runtime callable dispatcher.
//
// Scope boundary: `terminal-runtime` MUST NOT depend on the compiler facade or
// `provider-admission` (Rule 22). This module defines pure compiler-independent
// DTOs and the `ProviderLoaderHost` trait; concrete toolchain implementations
// live in `omega` (`source-rust/application/`) and are injected via explicit
// `TerminalProviderLoaderDelegation::Granted(Rc<dyn ProviderLoaderHost>)`.
// When `Unprovided` (the default), every `ProviderLoader::load_provider`
// boundary fails closed before any guest effect executes.

#![deny(clippy::wildcard_enum_match_arm)]

use std::cell::RefCell;
use std::rc::Rc;
use std::sync::Arc;

use native_provider_runtime::StagedPlacementAccounting;
use semantic_vocabulary::{
    BooleanWidth, BoundaryMachineId, CallableContractId, CanonicalStructuralPathSegment as Path,
    IeeeFloatFormat, IeeeFloatValue, IntegerSign, IntegerType, IntegerValue, MachineDescriptorId,
    ScalarType,
};
use target::TargetProfile;
pub use terminal_interpreter::RuntimeCallableByteSliceArgument;
use terminal_interpreter::{
    TerminalAggregateValue, TerminalBoundaryStorageValue, TerminalEffect, TerminalEffectHandler,
    TerminalEffectMemory, TerminalEffectRejection, TerminalEffectResult, TerminalExecutionResult,
    TerminalExecutionStatus, TerminalImportAdapter, TerminalImportSignature, TerminalInstantiation,
    TerminalObservationRoot, TerminalProgram, TerminalRuntimeCallableDispatcher,
    TerminalRuntimeSupplyRequest, TerminalScalarValue, TerminalStorageContents,
    TerminalStorageObservationValue, TerminalStructuralContents, TerminalStructuralInputs,
    TerminalStructuralValue, runtime_provider_descriptor_id,
};
use terminal_psi::{
    BoundaryMachineDeclaration, CrashCause, StructuralAccess, TargetMachineCallable,
};
use terminal_semantics::{HostedProviderLoaderShape, ProviderOperationsShape};

use super::TerminalRuntimeError;

/// Computes the canonical domain-separated realization identity binding a
/// target profile and self-contained native or WebAssembly provider image
/// bytes for `OMGCMPD\0` (`realization_identity`).
pub fn native_provider_realization_identity(
    target_profile: TargetProfile,
    image_bytes: &[u8],
) -> [u8; 32] {
    let mut encoder =
        wire::digest_encoder::DomainDigestEncoder::new(b"omega.component-shared-image.v1");
    encoder.bytes(target_profile.target_name().as_bytes());
    encoder.bytes(image_bytes);
    encoder.finish()
}

/// Executes a single pure scalar exported machine inside an already-verified
/// and host-authorized `AuthorizedTerminalArtifact`.
pub fn invoke_verified_psi_scalar_export(
    artifact: &psi_authorization::AuthorizedTerminalArtifact,
    machine_id: semantic_vocabulary::MachineId,
    arguments: &[u64],
) -> Result<u64, ProviderInvokeError> {
    invoke_verified_psi_export(artifact, machine_id, arguments, &mut [])
}

/// Executes a single exported machine inside an already-verified and
/// host-authorized `AuthorizedTerminalArtifact`, marshaling scalar arguments
/// and borrowed `@[u8]` / `@mutable [u8]` byte-slice arguments (with writeback
/// for mutable slices on normal return).
pub fn invoke_verified_psi_export(
    artifact: &psi_authorization::AuthorizedTerminalArtifact,
    machine_id: semantic_vocabulary::MachineId,
    arguments: &[u64],
    byte_slices: &mut [RuntimeCallableByteSliceArgument],
) -> Result<u64, ProviderInvokeError> {
    let module = artifact.artifact().semantic_module();
    let machine = module
        .machine(machine_id)
        .ok_or_else(|| ProviderInvokeError::ExecutionFailed("exported machine missing".into()))?;
    if arguments.len() != machine.parameters.len() {
        return Err(ProviderInvokeError::ArgumentCountMismatch {
            expected: machine.parameters.len(),
            actual: arguments.len(),
        });
    }
    if byte_slices.len() != machine.structural_parameters.len() {
        return Err(ProviderInvokeError::ArgumentCountMismatch {
            expected: machine.structural_parameters.len(),
            actual: byte_slices.len(),
        });
    }

    let mut scalar_arguments = Vec::with_capacity(arguments.len());
    for (&raw_arg, param) in arguments.iter().zip(&machine.parameters) {
        let value = unmarshal_u64_to_scalar(raw_arg, param.scalar_type)
            .map_err(|err| ProviderInvokeError::ExecutionFailed(err.reason.as_ref().into()))?;
        scalar_arguments.push(value);
    }

    let mut structural_values = Vec::with_capacity(byte_slices.len());
    let mut structural_contents = Vec::with_capacity(byte_slices.len());
    for (slice_index, (param, slice_arg)) in machine
        .structural_parameters
        .iter()
        .zip(byte_slices.iter())
        .enumerate()
    {
        let Ok(decl_index) = module
            .types
            .structural_types
            .binary_search_by_key(&param.structural_type, |row| row.id)
        else {
            return Err(ProviderInvokeError::ExecutionFailed(
                "portable Psi provider export references unknown structural type".into(),
            ));
        };
        let declaration = &module.types.structural_types[decl_index];
        if !declaration.shape.is_borrowed_byte_carrier() {
            return Err(ProviderInvokeError::ExecutionFailed(
                "portable Psi provider export structural parameter is not a borrowed byte slice"
                    .into(),
            ));
        }
        let expected_mutable = match param.access {
            StructuralAccess::SharedBorrow => false,
            StructuralAccess::MutableBorrow => true,
            StructuralAccess::Owned | StructuralAccess::WriteOnlyBorrow => {
                return Err(ProviderInvokeError::ExecutionFailed(
                    "portable Psi provider export requires shared or mutable borrowed byte slices"
                        .into(),
                ));
            }
        };
        if slice_arg.mutable != expected_mutable {
            return Err(ProviderInvokeError::ExecutionFailed(
                "portable Psi provider byte-slice mutability disagrees with export contract".into(),
            ));
        }
        let argument_index = u32::try_from(slice_index).map_err(|_| {
            ProviderInvokeError::ExecutionFailed("structural argument index overflow".into())
        })?;
        structural_values.push(TerminalStructuralValue {
            opaque_identity: u64::from(argument_index) + 1,
            structural_type: param.structural_type,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
            path: Vec::new(),
        });
        structural_contents.push(TerminalStructuralContents {
            argument_index,
            values: vec![TerminalBoundaryStorageValue {
                path: Vec::new(),
                contents: TerminalStorageContents::Bytes(Arc::from(slice_arg.bytes.as_slice())),
            }],
        });
    }

    let program = TerminalProgram::retain_authorized(artifact);
    let supplies = program
        .admit_runtime_supplies(TerminalRuntimeSupplyRequest {
            native_code_layouts: None,
            x86_flags: None,
            memory_ordering: None,
            entry: Some(TargetMachineCallable::Machine(machine_id)),
            installation: None,
            host_imports: &[],
            external_completions: &[],
            target_machines: None,
            target_layouts: None,
        })
        .map_err(|err| ProviderInvokeError::ExecutionFailed(format!("{err:?}").into()))?;
    let requirements = program
        .execution_requirements(
            terminal_interpreter::TerminalExecutionRequirementsRequest::installed(&supplies),
        )
        .map_err(|err| ProviderInvokeError::ExecutionFailed(format!("{err:?}").into()))?;
    if !(requirements.imports.is_empty()
        && requirements.missing_providers.is_empty()
        && requirements.external_completions.is_empty())
    {
        return Err(ProviderInvokeError::ExecutionFailed(
            "portable Psi provider export has unmet execution requirements".into(),
        ));
    }
    let mut instance = program
        .instantiate(TerminalInstantiation {
            scalar_arguments: &scalar_arguments,
            structural_inputs: TerminalStructuralInputs {
                arguments: &structural_values,
                contents: &structural_contents,
                ..TerminalStructuralInputs::default()
            },
            installation: Some(&supplies),
            ..TerminalInstantiation::default()
        })
        .map_err(|err| ProviderInvokeError::ExecutionFailed(format!("{err:?}").into()))?;
    let mut work = terminal_work::WorkMeter::with_budget(10_000_000);
    let status = instance
        .invoke(&mut work)
        .map_err(|err| ProviderInvokeError::ExecutionFailed(format!("{err:?}").into()))?;

    let result_u64 = match status {
        TerminalExecutionStatus::Complete(TerminalExecutionResult::Unit) => 0u64,
        TerminalExecutionStatus::Complete(TerminalExecutionResult::Scalar(value)) => {
            let expected = match &machine.result {
                terminal_psi::TerminalMachineResult::Scalar(decl) => decl.scalar_type,
                terminal_psi::TerminalMachineResult::Unit
                | terminal_psi::TerminalMachineResult::Structural(_) => {
                    return Err(ProviderInvokeError::ExecutionFailed(
                        "portable Psi provider returned unexpected scalar".into(),
                    ));
                }
            };
            marshal_scalar_to_u64(&value, expected)
                .map_err(|err| ProviderInvokeError::ExecutionFailed(err.reason.as_ref().into()))?
        }
        TerminalExecutionStatus::Crashed(_) => return Err(ProviderInvokeError::Trapped),
        TerminalExecutionStatus::Complete(_)
        | TerminalExecutionStatus::SponsorExhausted(_)
        | TerminalExecutionStatus::AwaitingEffect(_)
        | TerminalExecutionStatus::HostComputationPending(_)
        | TerminalExecutionStatus::ExternalCompletion(_) => {
            return Err(ProviderInvokeError::ExecutionFailed(
                "portable Psi provider did not complete cleanly".into(),
            ));
        }
    };

    for (slice_index, slice_arg) in byte_slices.iter_mut().enumerate() {
        if !slice_arg.mutable {
            continue;
        }
        let argument_index = u32::try_from(slice_index).map_err(|_| {
            ProviderInvokeError::ExecutionFailed("structural argument index overflow".into())
        })?;
        let observed = instance
            .observe_storage(
                TerminalObservationRoot::ReturnedArgument(argument_index),
                &[],
            )
            .map_err(|err| {
                ProviderInvokeError::ExecutionFailed(
                    format!("failed to observe mutated provider byte slice: {err:?}").into(),
                )
            })?;
        match observed {
            TerminalStorageObservationValue::Bytes(read) => {
                if read.len() != slice_arg.bytes.len() {
                    return Err(ProviderInvokeError::ExecutionFailed(
                        "mutated provider byte slice length changed across execution".into(),
                    ));
                }
                read.copy_to(slice_arg.bytes.as_mut_slice())
                    .map_err(|err| {
                        ProviderInvokeError::ExecutionFailed(
                            format!("failed to copy mutated provider byte slice: {err:?}").into(),
                        )
                    })?;
            }
            TerminalStorageObservationValue::Storage(TerminalStorageContents::Bytes(bytes)) => {
                if bytes.len() != slice_arg.bytes.len() {
                    return Err(ProviderInvokeError::ExecutionFailed(
                        "mutated provider byte slice length changed across execution".into(),
                    ));
                }
                slice_arg.bytes.copy_from_slice(&bytes);
            }
            TerminalStorageObservationValue::Storage(
                TerminalStorageContents::Scalar { .. }
                | TerminalStorageContents::Case(_)
                | TerminalStorageContents::Elements { .. },
            )
            | TerminalStorageObservationValue::Opaque(_) => {
                return Err(ProviderInvokeError::ExecutionFailed(
                    "mutated provider byte slice observation returned non-byte storage".into(),
                ));
            }
        }
    }

    Ok(result_u64)
}

/// Structural parameter kind admitted across a runtime `Provider<R>` boundary.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProviderStructuralParameter {
    ByteSlice { mutable: bool },
}

/// Pure compiler-independent description of one operation slot expected in a
/// closed trait operation record `R` loaded by `ProviderLoader<R>::load_provider`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProviderOperationContract {
    pub field_name: Box<str>,
    pub parameter_types: Box<[ScalarType]>,
    pub structural_parameters: Box<[ProviderStructuralParameter]>,
    pub result_type: Option<ScalarType>,
}

/// Pure compiler-independent request delivered to `ProviderLoaderHost`.
pub struct ProviderLoadHostRequest<'request> {
    pub target_profile: TargetProfile,
    pub image_bytes: &'request [u8],
    pub description_bytes: &'request [u8],
    pub expected_operations: &'request [ProviderOperationContract],
}

/// Receipt returned by `ProviderLoaderHost::load_native_or_psi_provider` on
/// verified installation.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LoadedHostProvider {
    pub era_pin: u64,
    pub operation_count: usize,
    pub legacy_exported_machine_id: u64,
}

/// Exhaustive fail-closed errors returned when loading a runtime provider.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProviderLoadHostError {
    EmptyInput,
    UnverifiedComponent(Box<str>),
    DigestMismatch(Box<str>),
    TargetMismatch(Box<str>),
    RequirementMismatch(Box<str>),
    UnauthorizedNativeImage(Box<str>),
    PlacementFailed(Box<str>),
    UnsupportedFormat(Box<str>),
}

impl std::fmt::Display for ProviderLoadHostError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::EmptyInput => formatter.write_str("provider image or description is empty"),
            Self::UnverifiedComponent(detail) => {
                write!(formatter, "component verification failed: {detail}")
            }
            Self::DigestMismatch(detail) => {
                write!(formatter, "provider image digest mismatch: {detail}")
            }
            Self::TargetMismatch(detail) => {
                write!(formatter, "provider target mismatch: {detail}")
            }
            Self::RequirementMismatch(detail) => {
                write!(
                    formatter,
                    "provider requirement contract mismatch: {detail}"
                )
            }
            Self::UnauthorizedNativeImage(detail) => {
                write!(formatter, "unauthorized native provider image: {detail}")
            }
            Self::PlacementFailed(detail) => {
                write!(formatter, "W^X code placement failed: {detail}")
            }
            Self::UnsupportedFormat(detail) => {
                write!(formatter, "unsupported provider image format: {detail}")
            }
        }
    }
}

impl std::error::Error for ProviderLoadHostError {}

/// Exhaustive fail-closed errors returned when invoking or retiring an
/// installed runtime provider era.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProviderInvokeError {
    UnknownEra(u64),
    RetiredEra(u64),
    UnknownOperation {
        era_pin: u64,
        operation_index: usize,
    },
    ArgumentCountMismatch {
        expected: usize,
        actual: usize,
    },
    ExecutionFailed(Box<str>),
    Trapped,
}

impl std::fmt::Display for ProviderInvokeError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::UnknownEra(era_pin) => write!(formatter, "unknown provider era {era_pin}"),
            Self::RetiredEra(era_pin) => write!(formatter, "retired provider era {era_pin}"),
            Self::UnknownOperation {
                era_pin,
                operation_index,
            } => write!(
                formatter,
                "unknown provider operation {operation_index} on era {era_pin}"
            ),
            Self::ArgumentCountMismatch { expected, actual } => write!(
                formatter,
                "provider operation expected {expected} arguments, got {actual}"
            ),
            Self::ExecutionFailed(detail) => {
                write!(formatter, "provider operation execution failed: {detail}")
            }
            Self::Trapped => formatter.write_str("provider operation trapped"),
        }
    }
}

impl std::error::Error for ProviderInvokeError {}

/// Deterministic outcome reported when retiring a provider era.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ProviderRetirementReport {
    pub era_pin: u64,
    pub quarantined: bool,
}

/// Inversion-of-control host callback backing
/// `{omega}/language/core/types/provider.omg::ProviderLoader<R>::load_provider`.
pub trait ProviderLoaderHost {
    fn load_native_or_psi_provider(
        &self,
        request: ProviderLoadHostRequest<'_>,
    ) -> Result<LoadedHostProvider, ProviderLoadHostError>;

    fn invoke_provider_operation(
        &self,
        era_pin: u64,
        operation_index: usize,
        arguments: &[u64],
        byte_slices: &mut [RuntimeCallableByteSliceArgument],
    ) -> Result<u64, ProviderInvokeError>;

    fn retire_provider(
        &self,
        era_pin: u64,
    ) -> Result<ProviderRetirementReport, ProviderInvokeError>;

    fn accounting(&self) -> StagedPlacementAccounting;
}

/// Explicit delegation for `{omega}/language/core/types/provider.omg::ProviderLoader`.
/// Defaults to `Unprovided` (zero ambient provider-loading authority).
#[derive(Clone, Default)]
pub enum TerminalProviderLoaderDelegation {
    #[default]
    Unprovided,
    Granted(Rc<dyn ProviderLoaderHost>),
}

impl TerminalProviderLoaderDelegation {
    pub fn is_granted(&self) -> bool {
        matches!(self, Self::Granted(_))
    }
}

struct RegisteredRuntimeCallable {
    descriptor: MachineDescriptorId,
    contract: CallableContractId,
    era_pin: u64,
    operation_index: usize,
    parameter_types: Box<[ScalarType]>,
    structural_parameters: Box<[ProviderStructuralParameter]>,
    result_type: Option<ScalarType>,
    retired: bool,
}

struct LiveProviderCallableState {
    host: Rc<dyn ProviderLoaderHost>,
    entries: Vec<RegisteredRuntimeCallable>,
    next_slot: u64,
}

#[derive(Clone)]
pub(super) struct LiveProviderCallableTable {
    state: Rc<RefCell<LiveProviderCallableState>>,
}

impl LiveProviderCallableTable {
    pub(super) fn new(host: Rc<dyn ProviderLoaderHost>) -> Self {
        Self {
            state: Rc::new(RefCell::new(LiveProviderCallableState {
                host,
                entries: Vec::new(),
                next_slot: 1,
            })),
        }
    }

    fn host(&self) -> Rc<dyn ProviderLoaderHost> {
        Rc::clone(&self.state.borrow().host)
    }

    fn register_operation(
        &self,
        era_pin: u64,
        operation_index: usize,
        contract: CallableContractId,
        expected: &ProviderOperationContract,
    ) -> Result<MachineDescriptorId, TerminalEffectRejection> {
        let mut state = self.state.borrow_mut();
        let slot = state.next_slot;
        let descriptor = runtime_provider_descriptor_id(slot).ok_or_else(|| {
            TerminalEffectRejection::new("runtime provider callable descriptor space exhausted")
        })?;
        state.next_slot = slot.checked_add(1).ok_or_else(|| {
            TerminalEffectRejection::new("runtime provider callable slot counter overflowed")
        })?;
        state.entries.push(RegisteredRuntimeCallable {
            descriptor,
            contract,
            era_pin,
            operation_index,
            parameter_types: expected.parameter_types.clone(),
            structural_parameters: expected.structural_parameters.clone(),
            result_type: expected.result_type,
            retired: false,
        });
        Ok(descriptor)
    }

    #[allow(dead_code)]
    pub(super) fn retire_era(
        &self,
        era_pin: u64,
    ) -> Result<ProviderRetirementReport, ProviderInvokeError> {
        let host = {
            let mut state = self.state.borrow_mut();
            for entry in &mut state.entries {
                if entry.era_pin == era_pin {
                    entry.retired = true;
                }
            }
            Rc::clone(&state.host)
        };
        host.retire_provider(era_pin)
    }
}

pub(in crate::execution) struct LiveProviderCallableDispatcher {
    table: LiveProviderCallableTable,
}

impl LiveProviderCallableDispatcher {
    pub(super) fn new(table: LiveProviderCallableTable) -> Self {
        Self { table }
    }
}

impl TerminalRuntimeCallableDispatcher for LiveProviderCallableDispatcher {
    fn admits_runtime_callable(
        &self,
        contract: CallableContractId,
        descriptor: MachineDescriptorId,
    ) -> bool {
        let state = self.table.state.borrow();
        state.entries.iter().any(|entry| {
            entry.descriptor == descriptor && entry.contract == contract && !entry.retired
        })
    }

    fn invoke_runtime_callable(
        &self,
        contract: CallableContractId,
        descriptor: MachineDescriptorId,
        arguments: &[TerminalScalarValue],
        byte_slices: &mut [RuntimeCallableByteSliceArgument],
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        let (host, era_pin, operation_index, parameter_types, structural_parameters, result_type) = {
            let state = self.table.state.borrow();
            let Some(entry) = state
                .entries
                .iter()
                .find(|entry| entry.descriptor == descriptor && entry.contract == contract)
            else {
                return Err(TerminalEffectRejection::new(
                    "runtime provider callable descriptor is not registered for this contract",
                ));
            };
            if entry.retired {
                return Ok(TerminalEffectResult::Crash(CrashCause::Trap));
            }
            (
                Rc::clone(&state.host),
                entry.era_pin,
                entry.operation_index,
                entry.parameter_types.clone(),
                entry.structural_parameters.clone(),
                entry.result_type,
            )
        };
        if arguments.len() != parameter_types.len() {
            return Err(TerminalEffectRejection::new(
                "runtime provider callable argument count disagrees with its contract",
            ));
        }
        if byte_slices.len() != structural_parameters.len() {
            return Err(TerminalEffectRejection::new(
                "runtime provider callable byte-slice argument count disagrees with its contract",
            ));
        }
        for (slice_argument, &expected_structural) in
            byte_slices.iter().zip(structural_parameters.iter())
        {
            match expected_structural {
                ProviderStructuralParameter::ByteSlice { mutable } => {
                    if slice_argument.mutable != mutable {
                        return Err(TerminalEffectRejection::new(
                            "runtime provider callable byte-slice mutability disagrees with its contract",
                        ));
                    }
                }
            }
        }
        let mut raw_arguments = Vec::with_capacity(arguments.len());
        for (argument, &expected_type) in arguments.iter().zip(parameter_types.iter()) {
            raw_arguments.push(marshal_scalar_to_u64(argument, expected_type)?);
        }
        match host.invoke_provider_operation(era_pin, operation_index, &raw_arguments, byte_slices)
        {
            Ok(raw_result) => {
                if let Some(expected_result) = result_type {
                    Ok(TerminalEffectResult::Scalar(unmarshal_u64_to_scalar(
                        raw_result,
                        expected_result,
                    )?))
                } else {
                    Ok(TerminalEffectResult::Unit)
                }
            }
            Err(ProviderInvokeError::Trapped | ProviderInvokeError::RetiredEra(_)) => {
                Ok(TerminalEffectResult::Crash(CrashCause::Trap))
            }
            Err(other) => Err(TerminalEffectRejection::new(other.to_string())),
        }
    }
}

fn marshal_scalar_to_u64(
    value: &TerminalScalarValue,
    expected: ScalarType,
) -> Result<u64, TerminalEffectRejection> {
    if value.scalar_type() != expected {
        return Err(TerminalEffectRejection::new(
            "runtime provider argument scalar type differs from its contract",
        ));
    }
    match value {
        TerminalScalarValue::BooleanBits(flag, width) if *width == BooleanWidth::BYTE => {
            Ok(u64::from(*flag))
        }
        TerminalScalarValue::Integer { scalar_type, value } => {
            let Some(bits) = scalar_type.bits() else {
                return Err(TerminalEffectRejection::new(
                    "unbounded integers cannot cross native provider ABI",
                ));
            };
            if bits > 64 {
                return Err(TerminalEffectRejection::new(
                    "integers wider than 64 bits cannot cross scalar provider ABI",
                ));
            }
            match (*value, scalar_type.sign()) {
                (IntegerValue::Unsigned(raw), IntegerSign::Unsigned) => u64::try_from(raw)
                    .map_err(|_| TerminalEffectRejection::new("unsigned integer overflows u64")),
                (IntegerValue::Signed(raw), IntegerSign::Signed) => {
                    let signed = i64::try_from(raw).map_err(|_| {
                        TerminalEffectRejection::new("signed integer overflows i64")
                    })?;
                    Ok(signed as u64)
                }
                (IntegerValue::Unsigned(_), IntegerSign::Signed)
                | (IntegerValue::Signed(_), IntegerSign::Unsigned) => Err(
                    TerminalEffectRejection::new("integer sign disagrees with scalar carrier"),
                ),
            }
        }
        TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary32(bits)) => Ok(u64::from(*bits)),
        TerminalScalarValue::IeeeFloat(IeeeFloatValue::Binary64(bits)) => Ok(*bits),
        TerminalScalarValue::UnsizedBoolean(_)
        | TerminalScalarValue::BooleanBits(_, _)
        | TerminalScalarValue::WideInteger { .. }
        | TerminalScalarValue::Callable { .. }
        | TerminalScalarValue::HostAddress { .. }
        | TerminalScalarValue::UndeterminedNaN(_) => Err(TerminalEffectRejection::new(
            "scalar value kind is not supported across runtime provider ABI",
        )),
    }
}

fn unmarshal_u64_to_scalar(
    raw: u64,
    expected: ScalarType,
) -> Result<TerminalScalarValue, TerminalEffectRejection> {
    match expected {
        ScalarType::BooleanBits(width) if width == BooleanWidth::BYTE => {
            Ok(TerminalScalarValue::BooleanBits((raw & 1) != 0, width))
        }
        ScalarType::Integer(integer_type) => {
            let Some(bits) = integer_type.bits() else {
                return Err(TerminalEffectRejection::new(
                    "unbounded integer return cannot cross native provider ABI",
                ));
            };
            if bits > 64 {
                return Err(TerminalEffectRejection::new(
                    "integer return wider than 64 bits cannot cross scalar provider ABI",
                ));
            }
            let value = match integer_type.sign() {
                IntegerSign::Unsigned => {
                    let masked = if bits == 64 {
                        raw
                    } else {
                        raw & ((1u64 << bits) - 1)
                    };
                    IntegerValue::Unsigned(u128::from(masked))
                }
                IntegerSign::Signed => {
                    let shifted = if bits == 64 {
                        raw as i64
                    } else {
                        let shift = 64 - bits;
                        ((raw << shift) as i64) >> shift
                    };
                    IntegerValue::Signed(i128::from(shifted))
                }
            };
            Ok(TerminalScalarValue::Integer {
                scalar_type: integer_type,
                value,
            })
        }
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary32) => Ok(TerminalScalarValue::IeeeFloat(
            IeeeFloatValue::Binary32(raw as u32),
        )),
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary64) => Ok(TerminalScalarValue::IeeeFloat(
            IeeeFloatValue::Binary64(raw),
        )),
        ScalarType::UnsizedBoolean | ScalarType::BooleanBits(_) | ScalarType::Callable(_) => {
            Err(TerminalEffectRejection::new(
                "return scalar type is not supported across runtime provider ABI",
            ))
        }
    }
}

fn u64_scalar(value: u64) -> TerminalScalarValue {
    let scalar_type = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 integer type");
    TerminalScalarValue::Integer {
        scalar_type,
        value: IntegerValue::Unsigned(u128::from(value)),
    }
}

fn extract_expected_operations(
    program: &TerminalProgram,
    shape: &HostedProviderLoaderShape,
) -> Result<Box<[ProviderOperationContract]>, TerminalRuntimeError> {
    let ProviderOperationsShape::CallableRecord { operations, .. } = &shape.operations else {
        return Ok(Box::new([]));
    };
    let module = program.module();
    let callables = &module.execution.callables;
    let mut contracts = Vec::with_capacity(operations.len());
    for op in operations.iter() {
        let Some(contract) = callables.contract(op.contract_id) else {
            return Err(TerminalRuntimeError::InvalidProvision(
                "ProviderLoader operation references missing callable contract",
            ));
        };
        let mut structural_parameters = Vec::with_capacity(contract.structural_parameters.len());
        for structural_param in &contract.structural_parameters {
            let Ok(decl_index) = module
                .types
                .structural_types
                .binary_search_by_key(&structural_param.structural_type, |row| row.id)
            else {
                return Err(TerminalRuntimeError::InvalidProvision(
                    "ProviderLoader operation references unknown structural parameter type",
                ));
            };
            if !module.types.structural_types[decl_index]
                .shape
                .is_borrowed_byte_carrier()
            {
                return Err(TerminalRuntimeError::InvalidProvision(
                    "ProviderLoader runtime dispatch only admits borrowed byte-slice structural parameters",
                ));
            }
            let mutable = match structural_param.access {
                StructuralAccess::SharedBorrow => false,
                StructuralAccess::MutableBorrow => true,
                StructuralAccess::Owned | StructuralAccess::WriteOnlyBorrow => {
                    return Err(TerminalRuntimeError::InvalidProvision(
                        "ProviderLoader runtime dispatch requires shared or mutable borrowed byte slices",
                    ));
                }
            };
            structural_parameters.push(ProviderStructuralParameter::ByteSlice { mutable });
        }
        let total_parameters = contract
            .scalar_parameters
            .len()
            .saturating_add(structural_parameters.len());
        if total_parameters > 6 {
            return Err(TerminalRuntimeError::InvalidProvision(
                "ProviderLoader runtime dispatch supports at most 6 total operation parameters",
            ));
        }
        let result_type = match &contract.result {
            terminal_psi::BoundaryMachineResult::Unit => None,
            terminal_psi::BoundaryMachineResult::Scalar(scalar) => Some(scalar.scalar_type),
            terminal_psi::BoundaryMachineResult::Structural(_) => {
                return Err(TerminalRuntimeError::InvalidProvision(
                    "ProviderLoader runtime dispatch does not admit structural operation results",
                ));
            }
        };
        contracts.push(ProviderOperationContract {
            field_name: op.field_name.clone(),
            parameter_types: contract
                .scalar_parameters
                .iter()
                .map(|decl| decl.scalar_type)
                .collect::<Vec<_>>()
                .into_boxed_slice(),
            structural_parameters: structural_parameters.into_boxed_slice(),
            result_type,
        });
    }
    Ok(contracts.into_boxed_slice())
}

pub(super) struct LiveProviderLoaderImport {
    boundary: BoundaryMachineId,
    signature: TerminalImportSignature,
    shape: HostedProviderLoaderShape,
    target_profile: TargetProfile,
    expected_operations: Box<[ProviderOperationContract]>,
    table: LiveProviderCallableTable,
}

impl LiveProviderLoaderImport {
    pub(super) fn admit(
        program: &TerminalProgram,
        declaration: &BoundaryMachineDeclaration,
        target_profile: Option<TargetProfile>,
        delegation: &TerminalProviderLoaderDelegation,
        table: Option<&LiveProviderCallableTable>,
    ) -> Result<Option<Self>, TerminalRuntimeError> {
        let Some(shape) = terminal_semantics::hosted_provider_loader(program.module(), declaration)
        else {
            return Ok(None);
        };
        if !delegation.is_granted() {
            return Err(TerminalRuntimeError::missing(
                "runtime-provider-loader",
                "program reaches `ProviderLoader::load_provider`, which is unavailable in contained execution",
            ));
        }
        let Some(table) = table else {
            return Err(TerminalRuntimeError::InvalidProvision(
                "ProviderLoader runtime callable table missing for granted delegation",
            ));
        };
        let target_profile = target_profile.ok_or(TerminalRuntimeError::InvalidProvision(
            "ProviderLoader requires an admitted deployment target profile",
        ))?;
        let expected_operations = extract_expected_operations(program, &shape)?;
        Ok(Some(Self {
            boundary: declaration.id,
            signature: TerminalImportSignature::from(declaration),
            shape,
            target_profile,
            expected_operations,
            table: table.clone(),
        }))
    }
}

impl TerminalImportAdapter for LiveProviderLoaderImport {
    fn implemented_signature(&self) -> TerminalImportSignature {
        self.signature.clone()
    }

    fn serves_contained_execution(&self) -> bool {
        false
    }
}

impl TerminalEffectHandler for LiveProviderLoaderImport {
    fn handle_effect(
        &mut self,
        effect: &TerminalEffect,
        memory: TerminalEffectMemory<'_>,
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        memory.require_empty()?;
        let invalid =
            super::refusal("ProviderLoader::load_provider arguments do not match its signature");
        let call = super::call_operands(effect, invalid)?;
        if *call.boundary != self.boundary
            || *call.result != self.signature.result
            || !call.arguments.is_empty()
            || call.structural_arguments.len() != 2
            || call.byte_sequence_arguments.len() != 2
        {
            return Err(invalid());
        }
        let (Some(image_bytes), Some(description_bytes)) = (
            call.byte_sequence_arguments[0].as_deref(),
            call.byte_sequence_arguments[1].as_deref(),
        ) else {
            return Ok(TerminalEffectResult::Crash(CrashCause::Trap));
        };
        let host = self.table.host();
        let loaded = match host.load_native_or_psi_provider(ProviderLoadHostRequest {
            target_profile: self.target_profile,
            image_bytes,
            description_bytes,
            expected_operations: &self.expected_operations,
        }) {
            Ok(loaded) => loaded,
            Err(_error) => return Ok(TerminalEffectResult::Crash(CrashCause::Trap)),
        };

        let mut fields = Vec::new();
        match &self.shape.operations {
            ProviderOperationsShape::CallableRecord { operations, .. } => {
                if loaded.operation_count != operations.len() {
                    let _ = host.retire_provider(loaded.era_pin);
                    return Ok(TerminalEffectResult::Crash(CrashCause::Trap));
                }
                for (op_index, (op_shape, op_contract)) in operations
                    .iter()
                    .zip(self.expected_operations.iter())
                    .enumerate()
                {
                    let descriptor = self.table.register_operation(
                        loaded.era_pin,
                        op_index,
                        op_shape.contract_id,
                        op_contract,
                    )?;
                    fields.push((
                        vec![
                            Path::Field(self.shape.storage_field),
                            Path::Field(self.shape.operations_field),
                            Path::Field(op_shape.field_id),
                        ],
                        TerminalScalarValue::Callable {
                            contract: op_shape.contract_id,
                            descriptor,
                        },
                    ));
                }
            }
            ProviderOperationsShape::LegacyU64 => {
                fields.push((
                    vec![
                        Path::Field(self.shape.storage_field),
                        Path::Field(self.shape.operations_field),
                    ],
                    u64_scalar(loaded.legacy_exported_machine_id),
                ));
            }
        }
        fields.push((
            vec![
                Path::Field(self.shape.storage_field),
                Path::Field(self.shape.installation_field),
                Path::Field(self.shape.handle_field),
            ],
            u64_scalar(loaded.era_pin),
        ));
        Ok(TerminalEffectResult::Aggregate(
            TerminalAggregateValue::from_scalars(self.shape.provider_type, None, fields),
        ))
    }
}
