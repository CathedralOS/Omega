// Selected compiler-builtin admission for native bodies.
//
// `reached_builtins` filters a request's `SelectedCompilerBuiltin` proposals to
// the boundaries actually present in the lowered plan, checking that every
// proposal belongs to the same Psi artifact and selected provider plan set.
// `settle_compiler_builtins` then resolves each proposal through the sealed
// `catalog::SettledCompilerBuiltin` mapping, verifies target compatibility
// (Wasm vs non-Wasm, x86 AVX+FMA3 feature admission), rejoins the boundary's
// schema contract and completion kind, classifies the mechanism under the
// receiver's `TerminalAuthorityPolicy`, and emits `AdmittedBoundarySettlement`
// plus `AdmittedTerminalMechanism` rows.
//
// For placed scalar/aggregate accesses (`AccessorScalarAccess`), we also verify
// that the selected schema matches the Terminal signature and that every
// entry-relative call site originates from captured RAM or a checked resident
// formation (`require_access_backing_origins`) with a complete container
// (`validate_accessor_container_completeness`).

// Scope boundary: private access lifecycles, fixed activations, and static
// interrupt operations cannot be settled through ordinary provider proposals —
// `ResolvedBuiltin::for_provider` and `settle_compiler_builtins` both refuse
// them so they can only enter through their dedicated sealed admission owners.

mod catalog;

pub use catalog::SettledCompilerBuiltin;
pub use numeric_intrinsic_admission::signature::numeric_boundary_execution;
use numeric_intrinsic_admission::signature::{
    boundary_contract_matches_selected_schema, float_arithmetic_signature,
};
pub use numeric_intrinsic_admission::{
    AdmittedTerminalIntrinsics, admit_terminal_intrinsics,
    selection::validate_external_provider_owners,
};
pub use provider_correspondence::CompilerIntrinsicPlanProvenance;
use target_bound_program::builtins::SelectedCompilerBuiltin;

use crate::AdmittedTerminalMechanism;
use crate::{AdmissionSource, ProviderAdmissionRequest};
use crate::{AdmittedBoundaryExecution, AdmittedBoundarySettlement};
use build_providers::plans::{ProviderPlan, ServiceSchema};
use diagnostics::Diagnostic;
use native_intrinsics::CompilerAccessorScalarOperation;
use semantic_vocabulary::{
    BoundaryCompletion, ClosedScalarType, ExternalCompletionKind, IeeeFloatFormat, IntegerSign,
};
use target_vocabulary::{
    BoundarySettlementRealization, CompilerBuiltinExecution, HostedExitProcessI32Realization,
    HostedWriteByteI32Realization, NearestIeeeFloatArithmeticRealization,
};
use terminal_psi::{BoundaryMachineDeclaration, StructuralAccess, TerminalAccessorKind};
use terminal_semantics::AccessorScalarBoundaryDemand;

/// Boundary numbers are local to the issuing artifact. Check that identity
/// before using a number to narrow the root's selection to a private body.
pub(crate) fn reached_builtins<'request>(
    input: &AdmissionSource,
    artifact: &terminal_codec::CanonicalTerminalArtifact,
    request: &ProviderAdmissionRequest<'request, '_>,
) -> Result<Vec<&'request SelectedCompilerBuiltin>, Vec<Diagnostic>> {
    if request.compiler_builtins.is_empty() {
        return Ok(Vec::new());
    }
    let subject = artifact.view().identity();
    if subject != input.plan().psi || subject != input.closed_module().identity() {
        return Err(vec![
            Diagnostic::error(
                "compiler builtin admission requires the same Psi artifact and lowered plan",
            )
            .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid),
        ]);
    }
    let mut boundaries: Vec<_> = input
        .plan()
        .boundary_machines
        .iter()
        .map(|declaration| declaration.id)
        .collect();
    boundaries.sort_unstable();
    let mut reached = Vec::new();
    for builtin in request.compiler_builtins {
        if builtin.artifact() != subject {
            return Err(vec![
                Diagnostic::error(format!(
                    "compiler builtin `{}` belongs to a different Psi artifact",
                    builtin.requirement()
                ))
                .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid),
            ]);
        }
        if !builtin.belongs_to(request.selected_provider_plans) {
            return Err(vec![
                Diagnostic::error(format!(
                    "compiler builtin `{}` belongs to a different provider selection",
                    builtin.requirement()
                ))
                .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid),
            ]);
        }
        if boundaries.binary_search(&builtin.boundary()).is_ok() {
            reached.push(builtin);
        }
    }
    Ok(reached)
}

pub(crate) fn settle_compiler_builtins<'request>(
    input: &AdmissionSource,
    request: &ProviderAdmissionRequest<'_, 'request>,
    compiler_builtins: &[&SelectedCompilerBuiltin],
    selected_provider_calls: &[(
        semantic_vocabulary::BoundaryMachineId,
        semantic_vocabulary::MachineId,
    )],
) -> Result<
    (
        Vec<AdmittedBoundarySettlement<'request>>,
        Vec<AdmittedTerminalMechanism>,
    ),
    Vec<Diagnostic>,
> {
    let mut resolved = Vec::with_capacity(compiler_builtins.len());
    let mut refusals = Vec::new();
    for &provider in compiler_builtins {
        match ResolvedBuiltin::for_provider(provider) {
            Ok(builtin) => {
                if request.profile.is_wasm()
                    && matches!(
                        builtin.mechanism,
                        native_intrinsics::CompilerIntrinsicExecutionIdentity::StaticInterrupt(_)
                            | native_intrinsics::CompilerIntrinsicExecutionIdentity::TaskRegisterActivate
                            | native_intrinsics::CompilerIntrinsicExecutionIdentity::TaskRegisterRead
                            | native_intrinsics::CompilerIntrinsicExecutionIdentity::SegmentReload(_)
                            | native_intrinsics::CompilerIntrinsicExecutionIdentity::SegmentRead(_)
                            | native_intrinsics::CompilerIntrinsicExecutionIdentity::ProgramImageRetainedSuffixStart
                    )
                {
                    refusals.push(
                        Diagnostic::error(format!(
                            "compiler intrinsic `{}` is not supported on WebAssembly target `{}`",
                            provider.requirement(),
                            request.profile.target_name(),
                        ))
                        .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid),
                    );
                } else if !request.profile.is_wasm()
                    && matches!(
                        builtin.mechanism,
                        native_intrinsics::CompilerIntrinsicExecutionIdentity::WasmMemoryGrow
                            | native_intrinsics::CompilerIntrinsicExecutionIdentity::WasmAtomicWait32
                            | native_intrinsics::CompilerIntrinsicExecutionIdentity::WasmAtomicWait64
                            | native_intrinsics::CompilerIntrinsicExecutionIdentity::WasmAtomicNotify
                    )
                {
                    refusals.push(
                        Diagnostic::error(format!(
                            "WebAssembly intrinsic `{}` is not supported on non-Wasm target `{}`",
                            provider.requirement(),
                            request.profile.target_name(),
                        ))
                        .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid),
                    );
                } else {
                    resolved.push(builtin);
                }
            }
            Err(reason) => refusals.push(reason),
        }
    }
    if !refusals.is_empty() {
        return Err(refusals);
    }
    admit_x86_fma_features(request, &resolved)?;
    // Every placed scalar access reads the same access-origin rows of the
    // whole module, so they are built on the first such access only.
    let access_origin_rows = std::cell::OnceCell::new();
    let mut admitted = Vec::with_capacity(resolved.len());
    let mut mechanisms = Vec::with_capacity(resolved.len());
    for ResolvedBuiltin {
        provider,
        mechanism,
        settled,
    } in resolved
    {
        let requirement = provider.requirement();
        let execution = settled.execution();
        let boundary = input
            .plan()
            .boundary_machine(provider.boundary())
            .ok_or_else(|| {
                vec![Diagnostic::error(format!(
                "compiler-builtin proposal for `{requirement}` names an absent Terminal boundary"
            )).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid)]
            })?;
        if !boundary_contract_matches_selected_schema(
            input.module(),
            boundary,
            provider.plan(),
            requirement,
        ) {
            return Err(vec![Diagnostic::error(format!(
                "compiler-builtin boundary {:?} for `{requirement}` disagrees with its exact selected requirement contract (completion {:?}, unconditional termination {})",
                boundary.id, boundary.completion, boundary.unconditional_termination,
            )).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid)]);
        }
        let completion = compiler_builtin_completion(execution);
        if boundary.completion != completion {
            return Err(vec![Diagnostic::error(format!(
                "compiler-builtin boundary {:?} for `{requirement}` declares completion {:?}, but its exact native mechanism requires {:?}",
                boundary.id, boundary.completion, completion,
            )).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid)]);
        }
        let disposition = request
            .terminal_authority_policy
            .classify(mechanism)
            .map_err(|unclassified| {
                vec![Diagnostic::error(format!(
                    "receiving terminal-authority policy version {} does not classify compiler intrinsic {:?} required by `{requirement}`",
                    request.terminal_authority_policy.identity().version(),
                    unclassified.mechanism(),
                )).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid)]
            })?;
        mechanisms.push(AdmittedTerminalMechanism {
            boundary: boundary.id,
            mechanism: mechanism.into(),
        });
        if execution == CompilerBuiltinExecution::HostedExitProcessI32
            && let Some(import) = target_vocabulary::CompilerImport::process_exit(request.profile)
        {
            if terminal_semantics::closed_conformances::hosted_primitive_requirement(
                input.module(),
                boundary,
            )
            .map_err(|reason| {
                vec![
                    Diagnostic::error(reason).with_refusal_kind(
                        diagnostics::NativeRefusalKind::ProviderAdmissionInvalid,
                    ),
                ]
            })?
            .is_none()
            {
                return Err(vec![
                    Diagnostic::error(
                        "Windows process exit requires the exact checked core primitive",
                    )
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid),
                ]);
            }
            let physical =
                crate::normalized_foreign_terminal_mechanism(
                    import.locator(),
                    import.entry_plan(),
                    None,
                )
                .map_err(|reason| {
                    vec![Diagnostic::error(reason).with_refusal_kind(
                        diagnostics::NativeRefusalKind::ProviderAdmissionInvalid,
                    )]
                })?;
            if crate::terminal_authority_policy::reviewed_host_operation(physical)
                .as_ref()
                .map(|row| row.disposition())
                != Some(&disposition)
            {
                return Err(vec![
                    Diagnostic::error(
                        "Windows process exit import and primitive require different authority",
                    )
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid),
                ]);
            }
            admitted.push(AdmittedBoundarySettlement {
                boundary: boundary.id,
                execution: AdmittedBoundaryExecution::CompilerBuiltin(settled),
                realization: BoundarySettlementRealization::NormalizedForeignCall(import.binding(
                    requirement.to_owned(),
                    *provider.plan().identity_digest().as_bytes(),
                )),
            });
            continue;
        }
        let realization = match execution {
            CompilerBuiltinExecution::FixedActivation(_) => {
                return Err(
                    vec![Diagnostic::error(
                    "fixed activation execution must be derived from its sealed source boundary",
                ).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid)],
                );
            }
            CompilerBuiltinExecution::StaticInterrupt { .. } => {
                return Err(vec![Diagnostic::error(
                    "static interrupt execution requires its exact installed occurrence; ordinary provider proposals cannot supply it",
                ).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid)]);
            }
            CompilerBuiltinExecution::AccessLifecycle { .. }
            | CompilerBuiltinExecution::EmptyRunRelease
            | CompilerBuiltinExecution::RunPartition(_)
            | CompilerBuiltinExecution::RunSlice(_)
            | CompilerBuiltinExecution::ByteRun(_)
            | CompilerBuiltinExecution::ZeroedRun
            | CompilerBuiltinExecution::CoreResident(_)
            | CompilerBuiltinExecution::CoreResidentPinnedFieldMut
            | CompilerBuiltinExecution::CoreEach(_)
            | CompilerBuiltinExecution::AlphaConsoleReadByte
            | CompilerBuiltinExecution::AlphaConsoleWriteByte => {
                return Err(vec![
                    Diagnostic::error(
                        "private access lifecycle cannot be selected through a provider proposal",
                    )
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid),
                ]);
            }
            CompilerBuiltinExecution::ProgramStorageEntry => {
                let binding = input
                    .selected_program_entry_call()
                    .filter(|binding| {
                        binding.boundary() == boundary.id
                            && binding.provider_plan() == provider.plan().identity_digest()
                    })
                    .ok_or_else(|| {
                        vec![Diagnostic::error(
                            "semantic-entry transport has no exact Build-selected continuation binding",
                        ).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid)]
                    })?;
                if input.plan().function(binding.entry()).is_none() {
                    return Err(vec![
                        Diagnostic::error(
                            "semantic-entry continuation left its executable closure",
                        )
                        .with_refusal_kind(
                            diagnostics::NativeRefusalKind::ProviderAdmissionInvalid,
                        ),
                    ]);
                }
                continue;
            }
            CompilerBuiltinExecution::ProgramImageRetainedSuffixStart => {
                let scalar = semantic_vocabulary::IntegerType::address(64)
                    .map(semantic_vocabulary::ScalarType::Integer)
                    .map_err(|_| {
                        vec![
                            Diagnostic::error("invalid target address carrier").with_refusal_kind(
                                diagnostics::NativeRefusalKind::ProviderAdmissionInvalid,
                            ),
                        ]
                    })?;
                if request.profile != target::TargetProfile::UefiX64
                    || !boundary.scalar_parameters.is_empty()
                    || !boundary.structural_parameters.is_empty()
                    || boundary.result != terminal_psi::BoundaryMachineResult::Scalar(scalar.into())
                {
                    return Err(
                        vec![Diagnostic::error(
                        "program image observation requires the exact UEFI address-result boundary",
                    ).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid)],
                    );
                }
                target_vocabulary::BoundaryRealization::ProgramImageRetainedSuffixStart
            }
            CompilerBuiltinExecution::WasmMemoryGrow
            | CompilerBuiltinExecution::WasmAtomicWait32
            | CompilerBuiltinExecution::WasmAtomicWait64
            | CompilerBuiltinExecution::WasmAtomicNotify => {
                if !request.profile.is_wasm() {
                    return Err(vec![
                        Diagnostic::error(
                            "WebAssembly compiler intrinsic requires a WebAssembly target",
                        )
                        .with_refusal_kind(
                            diagnostics::NativeRefusalKind::ProviderAdmissionInvalid,
                        ),
                    ]);
                }
                target_vocabulary::BoundaryRealization::WasmIntrinsic
            }
            CompilerBuiltinExecution::AccessorScalarAccess {
                contract,
                placement_commitment,
                access_slot,
                operation,
            } => {
                let module = input.module();
                let demand = terminal_semantics::accessor_scalar_boundary_demand(
                    &module.types.structural_types,
                    &module.identities,
                    &module.access.access_view_plans,
                    &module.interfaces.boundary_machines,
                    boundary.id,
                )
                .map_err(|reason| {
                    vec![Diagnostic::error(reason).with_refusal_kind(
                        diagnostics::NativeRefusalKind::ProviderAdmissionInvalid,
                    )]
                })?;
                validate_access_schema(
                    input.closed_module(),
                    boundary,
                    provider.plan(),
                    provider.semantic_schema(),
                    &demand,
                )
                .map_err(|reason| {
                    vec![Diagnostic::error(reason).with_refusal_kind(
                        diagnostics::NativeRefusalKind::ProviderAdmissionInvalid,
                    )]
                })?;
                require_access_backing_origins(
                    input,
                    &access_origin_rows,
                    selected_provider_calls,
                    boundary.id,
                )
                .map_err(|reason| {
                    vec![Diagnostic::error(reason).with_refusal_kind(
                        diagnostics::NativeRefusalKind::ProviderAdmissionInvalid,
                    )]
                })?;
                let compiler_operation = access_operation(operation);
                if demand.placement_commitment != placement_commitment
                    || demand.access_slot != access_slot
                    || demand.operation != operation
                    || (matches!(
                        operation,
                        TerminalAccessorKind::Take | TerminalAccessorKind::Swap
                    ) && !demand.uses_stable_observation())
                    || native_intrinsics::compiler_accessor_scalar_contract_identity(
                        provider.semantic_schema().identity_digest(),
                        placement_commitment,
                        access_slot,
                        compiler_operation,
                    ) != contract
                {
                    return Err(vec![Diagnostic::error(
                        "placed access substituted its sealed operation or requested a custody transfer on non-stable storage",
                    ).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid)]);
                }
                target_vocabulary::AccessorScalarAccessRealization { contract, demand }.into()
            }
            CompilerBuiltinExecution::HostedExitProcessI32
                if HostedExitProcessI32Realization::supports_target(request.target()) =>
            {
                HostedExitProcessI32Realization.into()
            }
            CompilerBuiltinExecution::HostedExitProcessI32 => {
                return Err(vec![Diagnostic::error(format!(
                    "local target catalog cannot realize hosted process exit for `{requirement}` on {:?}",
                    request.target()
                )).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid)]);
            }
            CompilerBuiltinExecution::HostedWriteByteI32
                if HostedWriteByteI32Realization::supports_target(request.target()) =>
            {
                HostedWriteByteI32Realization.into()
            }
            CompilerBuiltinExecution::HostedWriteByteI32 => {
                return Err(vec![Diagnostic::error(format!(
                    "local target catalog cannot realize hosted write-byte for `{requirement}` on {:?}",
                    request.target()
                )).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid)]);
            }
            CompilerBuiltinExecution::NearestIeeeFloatArithmetic { operation, format } => {
                let x86_scalar_fma = request.x86_scalar_fma_provider.filter(|_| {
                    operation == target_vocabulary::IeeeFloatArithmeticOperation::FusedMultiplyAdd
                        && request.target().architecture == target::Architecture::X86_64
                });
                float_arithmetic_realization(
                    NearestIeeeFloatArithmeticRealization {
                        operation,
                        format,
                        x86_scalar_fma,
                    },
                    request.target(),
                    boundary,
                    input.module(),
                )
                .map_err(|reason| {
                    vec![
                        Diagnostic::error(format!(
                            "compiler float arithmetic for `{requirement}` {reason}"
                        ))
                        .with_refusal_kind(
                            diagnostics::NativeRefusalKind::ProviderAdmissionInvalid,
                        ),
                    ]
                })?
                .into()
            }
        };
        admitted.push(AdmittedBoundarySettlement {
            boundary: boundary.id,
            execution: AdmittedBoundaryExecution::CompilerBuiltin(settled),
            realization: BoundarySettlementRealization::Builtin(realization),
        });
    }
    Ok((admitted, mechanisms))
}

struct ResolvedBuiltin<'a> {
    provider: &'a SelectedCompilerBuiltin,
    mechanism: native_intrinsics::CompilerIntrinsicExecutionIdentity, // Canonical authority-policy key for this builtin.
    settled: SettledCompilerBuiltin, // Sealed catalog entry; guarantees no private lifecycle or non-catalog intrinsic slipped in.
}

impl<'a> ResolvedBuiltin<'a> {
    fn for_provider(provider: &'a SelectedCompilerBuiltin) -> Result<Self, Diagnostic> {
        use native_intrinsics::CompilerIntrinsicExecutionIdentity as Intrinsic;
        let refuse = |reason: &str| {
            Diagnostic::error(format!(
                "selected compiler intrinsic `{}` for Terminal boundary `{}` has {reason}",
                provider.plan().name,
                provider.requirement()
            ))
            .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid)
        };
        let mechanism = provider
            .identity()
            .ok_or_else(|| refuse("no closed native catalog identity"))?;
        let settled = match mechanism {
            // These mechanisms require private lifecycle or installation evidence.
            Intrinsic::AccessLifecycle(_)
            | Intrinsic::FixedActivation(_)
            | Intrinsic::EmptyRunRelease
            | Intrinsic::RunPartition(_)
            | Intrinsic::RunSlice(_)
            | Intrinsic::ByteRun(_)
            | Intrinsic::CoreResident(_)
            | Intrinsic::CoreResidentPinnedFieldMut
            | Intrinsic::CoreEach(_)
            | Intrinsic::StaticInterrupt(_)
            | Intrinsic::AlphaConsoleReadByte
            | Intrinsic::AlphaConsoleWriteByte => None,
            Intrinsic::HostedExitProcessI32
            | Intrinsic::TaskRegisterActivate
            | Intrinsic::TaskRegisterRead
            | Intrinsic::SegmentReload(_)
            | Intrinsic::SegmentRead(_)
            | Intrinsic::HostedWriteByteI32
            | Intrinsic::ProgramImageRetainedSuffixStart
            | Intrinsic::WasmMemoryGrow
            | Intrinsic::WasmAtomicWait32
            | Intrinsic::WasmAtomicWait64
            | Intrinsic::WasmAtomicNotify
            | Intrinsic::ProgramStorageEntry
            | Intrinsic::ZeroedRun
            | Intrinsic::AccessorScalarAccess { .. }
            | Intrinsic::BuiltinFunction(_)
            | Intrinsic::PrimitiveFloatBinary { .. }
            | Intrinsic::PrimitiveIntegerComparison { .. }
            | Intrinsic::NamedFloatNegation(_)
            | Intrinsic::NamedFloatConversion { .. } => SettledCompilerBuiltin::from_identity(
                mechanism,
                provider.boundary(),
                provider.format(),
            ),
        }
        .ok_or_else(|| refuse("no native boundary realization"))?;
        Ok(Self {
            provider,
            mechanism,
            settled,
        })
    }
}

fn admit_x86_fma_features(
    request: &ProviderAdmissionRequest<'_, '_>,
    builtins: &[ResolvedBuiltin<'_>],
) -> Result<(), Vec<Diagnostic>> {
    let Some(requirement) = target::X86FeatureRequirement::scalar_fma(request.profile) else {
        return Ok(());
    };
    let mut diagnostics = Vec::new();
    for builtin in builtins {
        let CompilerBuiltinExecution::NearestIeeeFloatArithmetic {
            operation: target_vocabulary::IeeeFloatArithmeticOperation::FusedMultiplyAdd,
            format,
        } = builtin.settled.execution()
        else {
            continue;
        };
        let slot = match format {
            semantic_vocabulary::IeeeFloatFormat::Binary32 => target::X86ScalarFmaSlot::Binary32,
            semantic_vocabulary::IeeeFloatFormat::Binary64 => target::X86ScalarFmaSlot::Binary64,
        };
        let Some(provider) = request.x86_scalar_fma_provider else {
            diagnostics.push(Diagnostic::error(format!(
                "selected x86 scalar FMA ProviderPlan `{}` requires explicit AVX+FMA3 admission for slot `{}`",
                builtin.provider.plan().name,
                slot.requirement_identity(),
            )).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid));
            continue;
        };
        if provider.profile() != request.profile || !provider.admits(requirement, slot) {
            diagnostics.push(Diagnostic::error(format!(
                "x86 scalar FMA admission does not match exact selected profile `{}` for slot `{}`",
                request.profile.target_name(),
                slot.requirement_identity(),
            )).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid));
        }
    }
    if diagnostics.is_empty() {
        Ok(())
    } else {
        Err(diagnostics)
    }
}

fn compiler_builtin_completion(execution: CompilerBuiltinExecution) -> BoundaryCompletion {
    match execution {
        CompilerBuiltinExecution::HostedExitProcessI32 => {
            BoundaryCompletion::External(ExternalCompletionKind::ProcessExit)
        }
        CompilerBuiltinExecution::HostedWriteByteI32
        | CompilerBuiltinExecution::ProgramImageRetainedSuffixStart
        | CompilerBuiltinExecution::ProgramStorageEntry
        | CompilerBuiltinExecution::StaticInterrupt { .. }
        | CompilerBuiltinExecution::AccessLifecycle { .. }
        | CompilerBuiltinExecution::FixedActivation(_)
        | CompilerBuiltinExecution::EmptyRunRelease
        | CompilerBuiltinExecution::RunPartition(_)
        | CompilerBuiltinExecution::RunSlice(_)
        | CompilerBuiltinExecution::ByteRun(_)
        | CompilerBuiltinExecution::ZeroedRun
        | CompilerBuiltinExecution::CoreResident(_)
        | CompilerBuiltinExecution::CoreResidentPinnedFieldMut
        | CompilerBuiltinExecution::CoreEach(_)
        | CompilerBuiltinExecution::NearestIeeeFloatArithmetic { .. }
        | CompilerBuiltinExecution::AccessorScalarAccess { .. }
        | CompilerBuiltinExecution::WasmMemoryGrow
        | CompilerBuiltinExecution::WasmAtomicWait32
        | CompilerBuiltinExecution::WasmAtomicWait64
        | CompilerBuiltinExecution::WasmAtomicNotify
        | CompilerBuiltinExecution::AlphaConsoleReadByte
        | CompilerBuiltinExecution::AlphaConsoleWriteByte => BoundaryCompletion::NormalReturn,
    }
}

fn float_arithmetic_realization(
    realization: NearestIeeeFloatArithmeticRealization,
    target: target::NativeTarget,
    boundary: &terminal_psi::BoundaryMachineDeclaration,
    module: &terminal_psi::TerminalModule,
) -> Result<NearestIeeeFloatArithmeticRealization, String> {
    if !realization.supports_target(target) {
        return Err(format!(
            "has no local target catalog realization on {target:?}"
        ));
    }
    float_arithmetic_signature(realization, boundary, module)
}

pub(crate) fn access_operation(operation: TerminalAccessorKind) -> CompilerAccessorScalarOperation {
    match operation {
        TerminalAccessorKind::Read => CompilerAccessorScalarOperation::Read,
        TerminalAccessorKind::Take => CompilerAccessorScalarOperation::Take,
        TerminalAccessorKind::Write => CompilerAccessorScalarOperation::Write,
        TerminalAccessorKind::Swap => CompilerAccessorScalarOperation::Swap,
    }
}

pub(crate) fn validate_accessor_container_completeness(
    closed: &terminal_codec::ClosedTerminalModule,
    demand: &AccessorScalarBoundaryDemand,
) -> Result<(), String> {
    let module = closed.module();
    let placement = module
        .access
        .access_view_plans
        .iter()
        .find(|placement| placement.carrier == demand.carrier)
        .ok_or_else(|| "placed scalar access carrier has no access view plan".to_owned())?;
    let entry = placement
        .placement
        .access()
        .plan()
        .entries()
        .get(demand.access_slot as usize)
        .ok_or_else(|| "placed scalar access slot is absent from its access plan".to_owned())?;
    if let terminal_psi::AccessorValue::Structural(ty) = demand.value {
        let extent =
            terminal_semantics::reference_storage_layout(module.types.structural_types.iter(), ty);
        let field_extent = placement
            .fields
            .iter()
            .find(|field| field.access_slot == demand.access_slot)
            .and_then(|field| {
                let terminal_psi::StructuralTypeShape::Record { fields, .. } =
                    &module.structural_type(placement.schema)?.shape
                else {
                    return None;
                };
                let source_field = fields
                    .iter()
                    .find(|candidate| candidate.identity == field.schema_field)?;
                let source_ty = source_field.field_type.as_structural()?;
                terminal_semantics::reference_storage_layout(
                    module.types.structural_types.iter(),
                    source_ty,
                )
            });
        let region = placement.placement.access().field_region(entry.key());
        if demand.uses_stable_observation()
            && let (Some((bytes, alignment)), Some((field_bytes, field_alignment)), Some(region)) =
                (extent, field_extent, region)
            && field_bytes == region.byte_length()
            && field_bytes.is_multiple_of(bytes)
            && region.byte_alignment() >= alignment.max(field_alignment)
            && region.transfer_width_bits() == demand.transfer_width_bits
        {
            return Ok(());
        }
        return Err("placed aggregate access requires a complete stable field region with the value's storage extent and alignment".to_owned());
    }
    let terminal_psi::AccessorValue::Scalar(scalar) = demand.value else {
        return Err("placed scalar access requires a scalar field".to_owned());
    };
    let closed_scalar = closed
        .closed_types()
        .scalar(scalar)
        .map_err(|cause| format!("placed scalar descriptor is not retained: {cause}"))?;
    let (_, logical_bits) = primitive_access_carrier(closed_scalar)?;
    let descriptor = placement.placement.access().field_descriptor(entry.key());
    let complete = if let Some(descriptor) = descriptor {
        matches!(descriptor.logical_extent().fragments(), [fragment]
        if fragment.source_bit_offset() == 0
            && fragment.layout_bit_offset() == descriptor.container_byte_offset() * 8
            && fragment.width_bits() == u64::from(descriptor.transfer_width_bits())
            && fragment.width_bits() == logical_bits)
    } else {
        placement
            .placement
            .access()
            .field_region(entry.key())
            .is_some()
            && u64::from(demand.transfer_width_bits) == logical_bits
    };
    if !complete {
        return Err("native placed scalar access requires a complete scalar container; fragmented or narrowed codecs require an explicit native realization".to_owned());
    }
    Ok(())
}

fn validate_access_schema(
    closed: &terminal_codec::ClosedTerminalModule,
    boundary: &BoundaryMachineDeclaration,
    plan: &ProviderPlan,
    schema: &ServiceSchema,
    demand: &AccessorScalarBoundaryDemand,
) -> Result<(), String> {
    let invalid = || {
        "placed scalar selected schema does not match its Terminal signature and effects".to_owned()
    };
    let module = closed.module();
    let [method] = schema.declaration.methods.as_slice() else {
        return Err(invalid());
    };
    let requirement = module
        .identities
        .text(boundary.identity)
        .ok_or_else(invalid)?;
    let accessor = module
        .structural_type(demand.accessor)
        .and_then(|declaration| module.identities.text(declaration.identity))
        .filter(|identity| !identity.is_empty())
        .ok_or_else(invalid)?;
    let borrow = match demand.access {
        StructuralAccess::SharedBorrow => "ref",
        StructuralAccess::MutableBorrow => "ref-mut",
        StructuralAccess::Owned | StructuralAccess::WriteOnlyBorrow => return Err(invalid()),
    };
    let value = match demand.value {
        terminal_psi::AccessorValue::Structural(ty) => module
            .structural_type(ty)
            .and_then(|declaration| module.identities.text(declaration.identity))
            .filter(|identity| !identity.is_empty())
            .ok_or_else(invalid)?
            .to_owned(),
        terminal_psi::AccessorValue::Scalar(ty) => {
            let scalar = closed
                .closed_types()
                .scalar(ty)
                .map_err(|cause| format!("placed scalar descriptor is not retained: {cause}"))?;
            primitive_access_carrier(scalar)?.0
        }
    };
    let mut parameters = vec![format!("{borrow}({accessor})")];
    let name = match demand.operation {
        TerminalAccessorKind::Read => "read",
        TerminalAccessorKind::Take => "take",
        TerminalAccessorKind::Write => {
            parameters.push(value.clone());
            "write"
        }
        TerminalAccessorKind::Swap => {
            parameters.push(value.clone());
            "swap"
        }
    };
    let has_result = demand.operation != TerminalAccessorKind::Write;
    if schema
        .declaration
        .identities
        .text(method.requirement_identity)
        != requirement
        || method.name != name
        || schema
            .declaration
            .identities
            .text(schema.declaration.trait_name)
            != format!("{}::{name}", method.requirement_owner)
        || schema.declaration.trait_package_identity != plan.origin_package_identity
        || method.requirement_owner_package_identity != schema.declaration.trait_package_identity
        || !schema.declaration.receiver_applications.is_empty()
        || method.parameter_count != parameters.len()
        || method.parameter_type_identities.len() != parameters.len()
        || !method
            .parameter_type_identities
            .iter()
            .zip(&parameters)
            .all(|(actual, expected)| schema.declaration.identities.text(*actual) == expected)
        || method.has_result != has_result
        || if has_result {
            schema
                .declaration
                .identities
                .text(method.result_type_identity)
                != value
        } else {
            method.result_type_identity != Default::default()
        }
        || method.completion != boundary.completion
        || method.terminates_guarantee != boundary.unconditional_termination
        || !method.termination_premises.is_empty()
        || !method.entry_claims.is_empty()
        || !method.result_claims.is_empty()
        || !method.domain_memberships.is_empty()
        || !method.service_reach.is_empty()
        || !method.synchronous_invocations.is_empty()
        || !boundary.requires.is_empty()
        || !boundary.scalar_requires.is_empty()
        || !boundary.scalar_ensures.is_empty()
        || !boundary.membership_requires.is_empty()
        || !boundary.membership_ensures.is_empty()
        || !boundary.normal_qualifications.is_empty()
        || !boundary.program_local_root_introductions.is_empty()
        || !boundary.content_guarantees.is_empty()
        || !boundary.crash_routes.is_empty()
        || !boundary.fixed_service_reach.is_empty()
        || !boundary.published_service_ceiling.is_empty()
        || boundary.owning_service.is_some()
        || method.may_suspend
        || method.may_block
        || !schema
            .calling_for_requirement(method.requirement_identity)
            .is_empty()
    {
        return Err(invalid());
    }
    validate_accessor_container_completeness(closed, demand)
}

fn primitive_access_carrier(scalar: ClosedScalarType) -> Result<(String, u64), String> {
    let (name, bits) = match scalar {
        ClosedScalarType::Boolean => ("bool".to_owned(), 8),
        ClosedScalarType::BooleanBits(width) => {
            (format!("bool{}", width.bits()), width.bits().into())
        }
        ClosedScalarType::Integer(integer) if integer.is_address() => {
            ("address".to_owned(), u64::from(integer.bits()))
        }
        ClosedScalarType::Integer(integer) => (
            format!(
                "{}{}",
                if integer.sign() == IntegerSign::Signed {
                    "i"
                } else {
                    "u"
                },
                integer.bits()
            ),
            u64::from(integer.bits()),
        ),
        ClosedScalarType::IeeeFloat(IeeeFloatFormat::Binary32) => ("f32".to_owned(), 32),
        ClosedScalarType::IeeeFloat(IeeeFloatFormat::Binary64) => ("f64".to_owned(), 64),
        ClosedScalarType::Callable(_) => {
            return Err(
                "native placed scalar access cannot carry local callable descriptors".to_owned(),
            );
        }
    };
    Ok((format!("named(name({name}))"), bits))
}

/// `access_origin_rows` holds the module's access-origin rows once a
/// placed access has built them, or `None` when any row failed.
pub(crate) fn require_access_backing_origins(
    input: &AdmissionSource,
    access_origin_rows: &std::cell::OnceCell<
        Option<Vec<terminal_semantics::descriptor_results::DescriptorMachine>>,
    >,
    selected_provider_calls: &[(
        semantic_vocabulary::BoundaryMachineId,
        semantic_vocabulary::MachineId,
    )],
    boundary: semantic_vocabulary::BoundaryMachineId,
) -> Result<(), String> {
    let module = input.module();
    let mut reachable = terminal_semantics::MachineReachability::new(module);
    for function in &input.plan().functions {
        // Only functions backed by a machine in this module can supply a caller.
        let _ = reachable.visit(function.machine);
    }
    let graph = access_origin_rows
        .get_or_init(|| {
            terminal_semantics::descriptor_results::terminal_access_origin_graph(
                module,
                selected_provider_calls,
            )
        })
        .as_deref()
        .ok_or_else(|| "placed RAM origin graph is incomplete".to_owned())?;
    let mut origins =
        terminal_semantics::AccessRamOriginAnalysis::new(&reachable, graph, input.plan().entry)
            .with_private_entry_roots(
                input
                    .private_entry_ram()
                    .iter()
                    .map(|recipe| recipe.input().clone()),
            );
    let mut occurrences = 0;
    for machine in reachable.machines() {
        for block in &machine.blocks {
            for (position, operation) in block.operations.iter().enumerate() {
                let terminal_psi::OperationKind::BoundaryCall {
                    boundary: actual,
                    structural_arguments,
                    ..
                } = &operation.kind
                else {
                    continue;
                };
                if *actual != boundary {
                    continue;
                }
                occurrences += 1;
                let position = u32::try_from(position)
                    .map_err(|_| "placed RAM occurrence exceeds representation".to_owned())?;
                if origins
                    .boundary_formations(
                        machine.id,
                        (block.id, position),
                        boundary,
                        structural_arguments,
                    )
                    .is_none()
                {
                    return Err(format!(
                        "placed scalar native access requires captured RAM or a checked resident formation on every entry-relative origin; a formal or host pointer is not backing authority (machine {:?}, operation {:?}, boundary {:?}, arguments {:?})",
                        machine.id, operation.id, boundary, structural_arguments
                    ));
                }
            }
        }
    }
    if occurrences == 0 {
        return Err("placed scalar native admission has no actual boundary occurrence".to_owned());
    }
    Ok(())
}

#[cfg(test)]
mod selected_completion_contract_tests;

#[cfg(test)]
mod closed_width_tests;
