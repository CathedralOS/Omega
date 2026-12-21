// Native access lifecycle, run-custody, and placed scalar accessor settlement.
//
// `settle_native_lifecycles` validates every reached compiler-primitive
// `TerminalAccessLifecyclePlan`: `require_image_contract` checks the whole-value
// native codec contract (no erased or zero-sized non-runtime fields, acyclic
// inline storage), and `bind_profile` traces each profile borrow back to its
// unique selected provider call and verifies that the profile call and
// lifecycle observe the same unchanged storage extent.
//
// `settle_empty_releases` settles source-authenticated run-custody operations
// (`EmptyRunRelease`, `RunPartition`, `RunSlice`, `ByteRun`, `ZeroedRun`), and
// `settle_native_accessors` settles reached placed scalar accessors after
// checking container completeness and backing-origin custody.

// Scope boundary: a profile's shape and bytes never establish its provenance on
// their own. Every settled operation must trace back to an admitted checked
// provider installation (or proved run-custody contract) and receive a valid
// classification from `TerminalAuthorityPolicy`.

use crate::AdmittedProviderInstallation;
use crate::{
    AdmissionSource, AdmittedBoundaryExecution, AdmittedBoundarySettlement,
    AdmittedTerminalMechanism, SettledCompilerBuiltin, TerminalAuthorityPolicy,
};
use diagnostics::Diagnostic;
use native_intrinsics::CompilerIntrinsicExecutionIdentity;
use operation_evidence::provider_calls::InstalledProviderCallEvidence;
use semantic_vocabulary::{InvocationSite, MachineId, OperationId, PlaceId, StructuralTypeId};
use terminal_psi::{
    CheckedBoundaryExecution, OperationKind, StructuralAccess, StructuralArgument,
    StructuralFieldDeclaration, StructuralTypeShape, TerminalAccessLifecycleExecution,
    TerminalAccessLifecycleOperation, TerminalAccessLifecyclePlan, TerminalModule,
};
use terminal_semantics::descriptor_lifetimes::DescriptorPosition;
use terminal_semantics::descriptor_results::{
    self, DescriptorAnalysis, DescriptorMachine, DescriptorPayloadTarget,
};

const PLAN_FLAG_IMAGE_VERIFIED: u8 = 1;
const PLAN_FLAG_SETTLED: u8 = 2;

pub(crate) fn settle_native_lifecycles<'execution>(
    input: &AdmissionSource,
    reached: &crate::admission_source::ReachedOperations<'_>,
    installation: Option<&AdmittedProviderInstallation>,
    policy: &TerminalAuthorityPolicy,
) -> Result<
    (
        Vec<AdmittedBoundarySettlement<'execution>>,
        Vec<AdmittedTerminalMechanism>,
    ),
    Vec<Diagnostic>,
> {
    let module = input.module();
    let mut primitive_plans: Vec<(
        semantic_vocabulary::BoundaryMachineId,
        &TerminalAccessLifecyclePlan,
    )> = input
        .plan()
        .structural_types
        .access_lifecycles()
        .iter()
        .filter(|plan| {
            matches!(
                plan.execution,
                TerminalAccessLifecycleExecution::CompilerPrimitive { .. }
            )
        })
        .map(|plan| (plan.boundary, plan))
        .collect();
    if primitive_plans.len() > 1 {
        if !primitive_plans.is_sorted_by_key(|(boundary, _)| *boundary) {
            primitive_plans.sort_by_key(|(boundary, _)| *boundary);
        }
        let mut write = 0;
        for read in 0..primitive_plans.len() {
            if write > 0 && primitive_plans[write - 1].0 == primitive_plans[read].0 {
                primitive_plans[write - 1] = primitive_plans[read];
            } else {
                primitive_plans[write] = primitive_plans[read];
                write += 1;
            }
        }
        primitive_plans.truncate(write);
    }
    if primitive_plans.is_empty() {
        return Ok((Vec::new(), Vec::new()));
    }
    let reached = reached.sites();
    let graph_cell = std::cell::OnceCell::new();
    let mut descriptor_analysis: Option<DescriptorAnalysis<'_>> = None;
    let mut plan_flags = vec![0u8; primitive_plans.len()];
    let mut active_types: Vec<StructuralTypeId> = Vec::new();
    let mut verified_types: arena::IdSet<StructuralTypeId> = arena::IdSet::new();
    let mut settlements = Vec::new();
    let mut mechanisms = Vec::new();
    for machine in &module.machines {
        let first = reached.partition_point(|(id, _)| *id < machine.id);
        let count = reached[first..].partition_point(|(id, _)| *id == machine.id);
        let operations = &reached[first..first + count];
        if operations.is_empty() {
            continue;
        }
        for block in &machine.blocks {
            for (ordinal, operation) in block.operations.iter().enumerate() {
                let OperationKind::BoundaryCall {
                    boundary,
                    structural_arguments,
                    ..
                } = &operation.kind
                else {
                    continue;
                };
                let Ok(plan_index) = primitive_plans.binary_search_by_key(boundary, |(id, _)| *id)
                else {
                    continue;
                };
                let plan = primitive_plans[plan_index].1;
                if operations
                    .binary_search_by_key(&operation.id, |(_, id)| *id)
                    .is_err()
                {
                    continue;
                }
                let fail = |reason| {
                    vec![
                        Diagnostic::error(format!(
                            "native access lifecycle at machine {:?}, operation {:?}: {reason}",
                            machine.id, operation.id,
                        ))
                        .with_refusal_kind(
                            diagnostics::NativeRefusalKind::ProviderAdmissionInvalid,
                        ),
                    ]
                };
                if plan_flags[plan_index] & PLAN_FLAG_IMAGE_VERIFIED == 0 {
                    require_image_contract(module, plan, &mut active_types, &mut verified_types)
                        .map_err(fail)?;
                    plan_flags[plan_index] |= PLAN_FLAG_IMAGE_VERIFIED;
                }
                {
                    let graph = graph_cell
                        .get_or_init(|| descriptor_results::terminal_reference_graph(module));
                    let analysis = descriptor_analysis.get_or_insert_with(|| {
                        DescriptorAnalysis::with_reference_slots(
                            &module.types.structural_types,
                            graph,
                        )
                    });
                    let position = (
                        block.id,
                        u32::try_from(ordinal)
                            .map_err(|_| fail("operation position exceeds the descriptor graph"))?,
                    );
                    let installation = installation.ok_or_else(|| {
                        fail("profile supply has no admitted checked-provider installation")
                    })?;
                    bind_profile(
                        module,
                        machine,
                        graph,
                        analysis,
                        installation,
                        position,
                        plan,
                        structural_arguments,
                    )
                    .map_err(fail)?;
                }
                if plan_flags[plan_index] & PLAN_FLAG_SETTLED != 0 {
                    continue;
                }
                let mechanism =
                    native_intrinsics::CompilerIntrinsicExecutionIdentity::AccessLifecycle(
                        plan.operation,
                    );
                policy.classify(mechanism).map_err(|error| vec![Diagnostic::error(format!(
                    "native lifecycle at machine {:?}, operation {:?} has no receiving classification for {:?}",
                    machine.id, operation.id, error.mechanism(),
                )).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid)])?;
                let settled = SettledCompilerBuiltin::from_identity(mechanism, plan.boundary, None)
                    .ok_or_else(|| {
                        vec![Diagnostic::error(format!(
                            "native lifecycle at machine {:?}, operation {:?} has no catalog entry",
                            machine.id, operation.id,
                        )).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid)]
                    })?;
                plan_flags[plan_index] |= PLAN_FLAG_SETTLED;
                settlements.push(AdmittedBoundarySettlement {
                    boundary: plan.boundary,
                    execution: AdmittedBoundaryExecution::CompilerBuiltin(settled),
                    realization: target_vocabulary::BoundarySettlementRealization::Builtin(
                        target_vocabulary::BoundaryRealization::AccessLifecycle {
                            boundary: plan.boundary,
                        },
                    ),
                });
                mechanisms.push(AdmittedTerminalMechanism {
                    boundary: plan.boundary,
                    mechanism: mechanism.into(),
                });
            }
        }
    }
    Ok((settlements, mechanisms))
}

pub(crate) fn settle_empty_releases<'execution>(
    input: &AdmissionSource,
    profile: target::TargetProfile,
    policy: &TerminalAuthorityPolicy,
) -> Result<
    (
        Vec<AdmittedBoundarySettlement<'execution>>,
        Vec<AdmittedTerminalMechanism>,
    ),
    Vec<Diagnostic>,
> {
    let module = input.module();
    let mut settlements = Vec::new();
    let mut mechanisms = Vec::new();
    let mut seen_boundaries = arena::IdSet::new();
    let mut reached = Vec::new();
    for operation in input.plan().operations() {
        if let abstract_operations::AbstractOperation::BoundaryCall { boundary, .. } = operation
            && seen_boundaries.insert(*boundary)
        {
            reached.push(*boundary);
        }
    }
    if reached.len() > 1 && !reached.is_sorted() {
        reached.sort_unstable();
    }
    for boundary_id in reached {
        let Some(boundary) = module.boundary_machine(boundary_id) else {
            return Err(vec![
                Diagnostic::error("reached boundary has no Terminal declaration")
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid),
            ]);
        };
        let refusal = |operation: &str, reason: &str| {
            vec![
                Diagnostic::error(format!("{operation} {:?}: {reason}", boundary.id))
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid),
            ]
        };
        let (mechanism, realization) = match boundary.declaration.as_ref().map(|row| row.execution)
        {
            Some(CheckedBoundaryExecution::EmptyRunRelease) => {
                let fail = |reason: &str| refusal("empty-run release", reason);
                terminal_semantics::empty_run_release_contract(
                    &module.types.structural_types,
                    boundary,
                )
                .map_err(fail)?;
                (
                    CompilerIntrinsicExecutionIdentity::EmptyRunRelease,
                    target_vocabulary::BoundaryRealization::EmptyRunRelease,
                )
            }
            Some(CheckedBoundaryExecution::RunPartition(operation)) => {
                let fail = |reason: &str| refusal("run partition", reason);
                match operation {
                    language_core::sealed_intrinsics::RunPartitionOperation::Split => {
                        terminal_semantics::run_split_contract(
                            &module.types.structural_types,
                            boundary,
                        )
                        .map_err(fail)?;
                    }
                    language_core::sealed_intrinsics::RunPartitionOperation::Merge => {
                        terminal_semantics::run_merge_contract(
                            &module.types.structural_types,
                            boundary,
                        )
                        .map_err(fail)?;
                    }
                }
                (
                    CompilerIntrinsicExecutionIdentity::RunPartition(operation),
                    target_vocabulary::BoundaryRealization::RunPartition(operation),
                )
            }
            Some(CheckedBoundaryExecution::RunSlice(operation)) => {
                let fail = |reason: &str| refusal("run slice", reason);
                terminal_semantics::run_slice_contract(&module.types.structural_types, boundary)
                    .map_err(fail)?;
                (
                    CompilerIntrinsicExecutionIdentity::RunSlice(operation),
                    target_vocabulary::BoundaryRealization::RunSlice(operation),
                )
            }
            Some(CheckedBoundaryExecution::ByteRun(operation)) => {
                let fail = |reason: &str| refusal("byte run", reason);
                match operation {
                    language_core::sealed_intrinsics::ByteRunOperation::InitializeZeroedBytes => {
                        terminal_semantics::byte_run_initialize_contract(
                            &module.types.structural_types,
                            boundary,
                        )
                        .map_err(fail)?;
                    }
                    language_core::sealed_intrinsics::ByteRunOperation::RetireByteRun
                    | language_core::sealed_intrinsics::ByteRunOperation::RetirePlainRun => {
                        terminal_semantics::byte_run_retire_contract(
                            &module.types.structural_types,
                            boundary,
                        )
                        .map_err(fail)?;
                    }
                }
                (
                    CompilerIntrinsicExecutionIdentity::ByteRun(operation),
                    target_vocabulary::BoundaryRealization::ByteRun(operation),
                )
            }
            Some(CheckedBoundaryExecution::ZeroedRun { element }) => {
                let fail = |reason: &str| refusal("zeroed run", reason);
                terminal_semantics::zeroed_run_initialize_contract(
                    &module.types.structural_types,
                    boundary,
                )
                .map_err(fail)?;
                (
                    CompilerIntrinsicExecutionIdentity::ZeroedRun,
                    target_vocabulary::BoundaryRealization::ZeroedRun { element },
                )
            }
            Some(CheckedBoundaryExecution::CoreResident(operation)) => (
                CompilerIntrinsicExecutionIdentity::CoreResident(operation),
                target_vocabulary::BoundaryRealization::CoreResident(operation),
            ),
            Some(CheckedBoundaryExecution::CoreResidentPinnedFieldMut { owner, field }) => (
                CompilerIntrinsicExecutionIdentity::CoreResidentPinnedFieldMut,
                target_vocabulary::BoundaryRealization::CoreResidentPinnedFieldMut { owner, field },
            ),
            Some(CheckedBoundaryExecution::CoreEach(operation)) => (
                CompilerIntrinsicExecutionIdentity::CoreEach(operation),
                target_vocabulary::BoundaryRealization::CoreEach(operation),
            ),
            Some(CheckedBoundaryExecution::AlphaConsoleReadByte) => {
                if profile != target::TargetProfile::AlphaBootstrap {
                    return Err(vec![
                        Diagnostic::error(
                            "Alpha console read primitive requires target `alpha_bootstrap`",
                        )
                        .with_refusal_kind(
                            diagnostics::NativeRefusalKind::ProviderAdmissionInvalid,
                        ),
                    ]);
                }
                let valid_result = matches!(
                    &boundary.result,
                    terminal_psi::BoundaryMachineResult::Scalar(scalar)
                        if matches!(
                            scalar.scalar_type,
                            semantic_vocabulary::ScalarType::Integer(integer)
                                if integer.bits() == Some(32)
                                    && integer.sign() == semantic_vocabulary::IntegerSign::Signed
                        )
                );
                if !boundary.scalar_parameters.is_empty()
                    || !boundary.structural_parameters.is_empty()
                    || !valid_result
                {
                    return Err(vec![
                        Diagnostic::error("Alpha console read primitive requires `() -> i32`")
                            .with_refusal_kind(
                                diagnostics::NativeRefusalKind::ProviderAdmissionInvalid,
                            ),
                    ]);
                }
                (
                    CompilerIntrinsicExecutionIdentity::AlphaConsoleReadByte,
                    target_vocabulary::BoundaryRealization::AlphaConsoleReadByte,
                )
            }
            Some(CheckedBoundaryExecution::AlphaConsoleWriteByte) => {
                if profile != target::TargetProfile::AlphaBootstrap {
                    return Err(vec![
                        Diagnostic::error(
                            "Alpha console write primitive requires target `alpha_bootstrap`",
                        )
                        .with_refusal_kind(
                            diagnostics::NativeRefusalKind::ProviderAdmissionInvalid,
                        ),
                    ]);
                }
                let valid_param = matches!(
                    boundary.scalar_parameters.as_slice(),
                    [semantic_vocabulary::ScalarType::Integer(integer)]
                        if integer.bits() == Some(8)
                            && integer.sign() == semantic_vocabulary::IntegerSign::Unsigned
                );
                if !valid_param
                    || !boundary.structural_parameters.is_empty()
                    || !matches!(boundary.result, terminal_psi::BoundaryMachineResult::Unit)
                {
                    return Err(vec![
                        Diagnostic::error("Alpha console write primitive requires `(u8) -> Unit`")
                            .with_refusal_kind(
                                diagnostics::NativeRefusalKind::ProviderAdmissionInvalid,
                            ),
                    ]);
                }
                (
                    CompilerIntrinsicExecutionIdentity::AlphaConsoleWriteByte,
                    target_vocabulary::BoundaryRealization::AlphaConsoleWriteByte,
                )
            }
            None
            | Some(
                CheckedBoundaryExecution::Provider
                | CheckedBoundaryExecution::NumericPrimitive
                | CheckedBoundaryExecution::LayoutTargetFacts
                | CheckedBoundaryExecution::OwnedActivation(_)
                | CheckedBoundaryExecution::HostedPrimitive { .. }
                | CheckedBoundaryExecution::AccessInitialize
                | CheckedBoundaryExecution::AccessMoveOut
                | CheckedBoundaryExecution::AccessRelocate
                | CheckedBoundaryExecution::AccessView
                | CheckedBoundaryExecution::StaticInterruptInstall
                | CheckedBoundaryExecution::StaticInterruptContext
                | CheckedBoundaryExecution::StaticInterruptBeginCompletion
                | CheckedBoundaryExecution::StaticInterruptFinishCompletion
                | CheckedBoundaryExecution::StaticInterruptArrivalFrame,
            ) => continue,
        };
        let fail = |reason: &str| refusal("run custody", reason);
        policy.classify(mechanism).map_err(|error| {
            fail(&format!(
                "missing execution classification for {:?}",
                error.mechanism(),
            ))
        })?;
        let settled = SettledCompilerBuiltin::from_identity(mechanism, boundary.id, None)
            .ok_or_else(|| fail("missing compiler execution catalog entry"))?;
        settlements.push(AdmittedBoundarySettlement {
            boundary: boundary.id,
            execution: AdmittedBoundaryExecution::CompilerBuiltin(settled),
            realization: target_vocabulary::BoundarySettlementRealization::Builtin(realization),
        });
        mechanisms.push(AdmittedTerminalMechanism {
            boundary: boundary.id,
            mechanism: mechanism.into(),
        });
    }
    Ok((settlements, mechanisms))
}

pub(crate) fn is_generated_accessor_boundary(
    module: &TerminalModule,
    boundary: semantic_vocabulary::BoundaryMachineId,
) -> bool {
    module.access.access_view_plans.iter().any(|plan| {
        plan.fields.iter().any(|field| {
            field
                .operations
                .iter()
                .any(|operation| operation.boundary == boundary)
        })
    })
}

pub(crate) fn generated_accessor_intrinsic(
    module: &TerminalModule,
    boundary: semantic_vocabulary::BoundaryMachineId,
    demand: &terminal_semantics::AccessorScalarBoundaryDemand,
) -> ([u8; 32], CompilerIntrinsicExecutionIdentity) {
    let mut encoder =
        crate::digest_encoder::DomainDigestEncoder::new(b"omega.generated-accessor-boundary.v1\0");
    let identity = module
        .boundary_machine(boundary)
        .and_then(|declaration| module.identities.text(declaration.identity))
        .unwrap_or_default();
    encoder.raw(&(identity.len() as u32).to_be_bytes());
    encoder.raw(identity.as_bytes());
    encoder.raw(&demand.placement_commitment);
    encoder.raw(&demand.access_slot.to_be_bytes());
    let compiler_operation = crate::compiler_builtins::access_operation(demand.operation);
    let schema =
        semantic_vocabulary::provider_identity::ServiceSchemaDigest::from_digest(encoder.finish());
    let contract = native_intrinsics::compiler_accessor_scalar_contract_identity(
        schema,
        demand.placement_commitment,
        demand.access_slot,
        compiler_operation,
    );
    let mechanism = CompilerIntrinsicExecutionIdentity::AccessorScalarAccess {
        contract,
        placement_commitment: demand.placement_commitment,
        access_slot: demand.access_slot,
        operation: compiler_operation,
    };
    (contract, mechanism)
}

const ALREADY_SETTLED_SET_THRESHOLD: usize = 8;

struct SeenSlotSet {
    inline_mask: u64,    // Bitset used when slot count <= 64 to stay off the heap.
    overflow: Vec<bool>, // Non-empty only when slot count > 64; takes over from `inline_mask`.
    count: usize,        // Total distinct slots inserted so far.
}

impl SeenSlotSet {
    fn new(len: usize) -> Self {
        Self {
            inline_mask: 0,
            overflow: if len > 64 {
                vec![false; len]
            } else {
                Vec::new()
            },
            count: 0,
        }
    }

    fn contains(&self, idx: usize) -> bool {
        if self.overflow.is_empty() {
            idx < 64 && (self.inline_mask & (1u64 << idx)) != 0
        } else {
            self.overflow.get(idx).copied().unwrap_or(false)
        }
    }

    fn insert(&mut self, idx: usize) -> bool {
        if self.overflow.is_empty() {
            let bit = 1u64 << idx;
            if self.inline_mask & bit != 0 {
                return false;
            }
            self.inline_mask |= bit;
            self.count += 1;
            true
        } else {
            if self.overflow[idx] {
                return false;
            }
            self.overflow[idx] = true;
            self.count += 1;
            true
        }
    }
}

pub(crate) fn settle_native_accessors<'execution>(
    input: &AdmissionSource,
    reached: &crate::admission_source::ReachedOperations<'_>,
    already_settled: &[AdmittedBoundarySettlement<'execution>],
    selected_provider_calls: &[(semantic_vocabulary::BoundaryMachineId, MachineId)],
    policy: &TerminalAuthorityPolicy,
) -> Result<
    (
        Vec<AdmittedBoundarySettlement<'execution>>,
        Vec<AdmittedTerminalMechanism>,
    ),
    Vec<Diagnostic>,
> {
    let module = input.module();
    if module.access.access_view_plans.is_empty() {
        return Ok((Vec::new(), Vec::new()));
    }
    let already_settled_set = (already_settled.len() > ALREADY_SETTLED_SET_THRESHOLD).then(|| {
        let mut set = arena::IdSet::new();
        for row in already_settled {
            set.insert(row.boundary);
        }
        set
    });
    let mut unsettled_accessor_boundaries: Vec<semantic_vocabulary::BoundaryMachineId> = module
        .access
        .access_view_plans
        .iter()
        .flat_map(|plan| {
            plan.fields
                .iter()
                .flat_map(|field| field.operations.iter().map(|operation| operation.boundary))
        })
        .filter(|boundary| match &already_settled_set {
            Some(set) => !set.contains(*boundary),
            None => !already_settled.iter().any(|row| row.boundary == *boundary),
        })
        .collect();
    if unsettled_accessor_boundaries.is_empty() {
        return Ok((Vec::new(), Vec::new()));
    }
    if unsettled_accessor_boundaries.len() > 1 {
        if !unsettled_accessor_boundaries.is_sorted() {
            unsettled_accessor_boundaries.sort_unstable();
        }
        unsettled_accessor_boundaries.dedup();
    }
    let reached = reached.sites();
    let mut seen_candidates = SeenSlotSet::new(unsettled_accessor_boundaries.len());
    'scan_machines: for machine in &module.machines {
        let first = reached.partition_point(|(id, _)| *id < machine.id);
        let count = reached[first..].partition_point(|(id, _)| *id == machine.id);
        let operations = &reached[first..first + count];
        if operations.is_empty() {
            continue;
        }
        for block in &machine.blocks {
            for operation in &block.operations {
                let OperationKind::BoundaryCall { boundary, .. } = &operation.kind else {
                    continue;
                };
                let Ok(slot) = unsettled_accessor_boundaries.binary_search(boundary) else {
                    continue;
                };
                if seen_candidates.contains(slot) {
                    continue;
                }
                if operations
                    .binary_search_by_key(&operation.id, |(_, id)| *id)
                    .is_err()
                {
                    continue;
                }
                seen_candidates.insert(slot);
                if seen_candidates.count == unsettled_accessor_boundaries.len() {
                    break 'scan_machines;
                }
            }
        }
    }
    if seen_candidates.count == 0 {
        return Ok((Vec::new(), Vec::new()));
    }
    let access_origin_rows = std::cell::OnceCell::new();
    let mut settlements = Vec::with_capacity(seen_candidates.count);
    let mut mechanisms = Vec::with_capacity(seen_candidates.count);
    for (slot, &boundary) in unsettled_accessor_boundaries.iter().enumerate() {
        if !seen_candidates.contains(slot) {
            continue;
        }
        let demand = terminal_semantics::accessor_scalar_boundary_demand(
            &module.types.structural_types,
            &module.identities,
            &module.access.access_view_plans,
            &module.interfaces.boundary_machines,
            boundary,
        )
        .map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid),
            ]
        })?;
        if matches!(
            demand.operation,
            terminal_psi::TerminalAccessorKind::Take | terminal_psi::TerminalAccessorKind::Swap
        ) && !demand.uses_stable_observation()
        {
            return Err(vec![
                Diagnostic::error("native accessor custody transfer requires stable storage")
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid),
            ]);
        }
        crate::compiler_builtins::validate_accessor_container_completeness(
            input.closed_module(),
            &demand,
        )
        .map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid),
            ]
        })?;
        crate::compiler_builtins::require_access_backing_origins(
            input,
            &access_origin_rows,
            selected_provider_calls,
            boundary,
        )
        .map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid),
            ]
        })?;
        let (contract, mechanism) = generated_accessor_intrinsic(module, boundary, &demand);
        policy.classify(mechanism).map_err(|error| {
            vec![
                Diagnostic::error(format!(
                    "placed scalar accessor {boundary:?} has no receiving classification for {:?}",
                    error.mechanism(),
                ))
                .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid),
            ]
        })?;
        let settled =
            SettledCompilerBuiltin::from_identity(mechanism, boundary, None).ok_or_else(|| {
                vec![
                    Diagnostic::error(format!(
                        "placed scalar accessor {boundary:?} has no catalog entry",
                    ))
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid),
                ]
            })?;
        settlements.push(AdmittedBoundarySettlement {
            boundary,
            execution: AdmittedBoundaryExecution::CompilerBuiltin(settled),
            realization: target_vocabulary::BoundarySettlementRealization::Builtin(
                target_vocabulary::AccessorScalarAccessRealization { contract, demand }.into(),
            ),
        });
        mechanisms.push(AdmittedTerminalMechanism {
            boundary,
            mechanism: mechanism.into(),
        });
    }
    Ok((settlements, mechanisms))
}

fn require_image_contract(
    module: &TerminalModule,
    plan: &TerminalAccessLifecyclePlan,
    active: &mut Vec<StructuralTypeId>,
    verified_types: &mut arena::IdSet<StructuralTypeId>,
) -> Result<(), &'static str> {
    if plan.operation == terminal_psi::TerminalAccessLifecycleOperation::View {
        return terminal_semantics::validate_access_view_content(module, plan);
    }
    let declaration = module
        .structural_type(plan.schema)
        .ok_or("native lifecycle schema is absent")?;
    let StructuralTypeShape::Record { fields, .. } = &declaration.shape else {
        return Err("native lifecycle has no complete record image");
    };
    if plan.operation == terminal_psi::TerminalAccessLifecycleOperation::Initialize
        && plan
            .image_fields
            .iter()
            .any(|id| !fields.iter().any(|field| field.id == *id))
    {
        return Err("native lifecycle image field is absent");
    }
    active.clear();
    require_runtime_value(module, plan.schema, active, verified_types)
}

fn require_runtime_value(
    module: &TerminalModule,
    root: StructuralTypeId,
    active: &mut Vec<StructuralTypeId>,
    verified_types: &mut arena::IdSet<StructuralTypeId>,
) -> Result<(), &'static str> {
    if active.contains(&root) {
        return Err("native lifecycle value has cyclic inline storage");
    }
    if verified_types.contains(root) {
        return Ok(());
    }
    active.push(root);
    let declaration = module
        .structural_type(root)
        .ok_or("native lifecycle value declaration is absent")?;
    match &declaration.shape {
        StructuralTypeShape::Record { fields, .. } => {
            require_fields(module, fields, active, verified_types)?
        }
        StructuralTypeShape::Sum { cases } => {
            for case in cases {
                require_fields(module, &case.fields, active, verified_types)?;
            }
        }
        StructuralTypeShape::Mixed { fields, cases }
        | StructuralTypeShape::TargetSum { fields, cases, .. } => {
            require_fields(module, fields, active, verified_types)?;
            for case in cases {
                require_fields(module, &case.fields, active, verified_types)?;
            }
        }
        StructuralTypeShape::FixedArray { element, length } => {
            if length.literal() != Some(0) {
                require_runtime_value(module, *element, active, verified_types)?;
            }
        }
        StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::PrimitiveScalar(_)
        | StructuralTypeShape::ByteSequence(_)
        | StructuralTypeShape::ElementView { .. }
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::TypeParameter => {}
    }
    active.pop();
    verified_types.insert(root);
    Ok(())
}

fn require_fields(
    module: &TerminalModule,
    fields: &[StructuralFieldDeclaration],
    active: &mut Vec<StructuralTypeId>,
    verified_types: &mut arena::IdSet<StructuralTypeId>,
) -> Result<(), &'static str> {
    for field in fields {
        if field.relevance.is_erased() {
            return Err(
                "native lifecycle non-runtime fields require an authored custody agreement",
            );
        }
        if let Some(child) = field.field_type.as_structural() {
            if terminal_semantics::reference_storage_size(
                module.types.structural_types.iter(),
                child,
            ) == Some(0)
            {
                return Err(
                    "native lifecycle non-runtime fields require an authored custody agreement",
                );
            }
            require_runtime_value(module, child, active, verified_types)?;
        }
    }
    Ok(())
}

// Probes direct block-ID indexing first, then binary search, then linear scan
// so canonical dense block tables resolve in O(1) while unsorted fixtures still work.
fn find_block_operation(
    machine: &terminal_psi::TerminalMachine,
    position: DescriptorPosition,
) -> Option<&terminal_psi::Operation> {
    let blocks = machine.blocks.as_slice();
    let block = blocks
        .get(position.0.get() as usize)
        .filter(|block| block.id == position.0)
        .or_else(|| {
            let slot = blocks.partition_point(|block| block.id < position.0);
            blocks.get(slot).filter(|block| block.id == position.0)
        })
        .or_else(|| blocks.iter().find(|block| block.id == position.0))?;
    block.operations.get(position.1 as usize)
}

fn find_descriptor_machine(
    graph: &[DescriptorMachine],
    caller: MachineId,
) -> Option<&DescriptorMachine> {
    let probe = caller.get().saturating_sub(1) as usize;
    if let Some(entry) = graph.get(probe)
        && entry.id == caller
    {
        return Some(entry);
    }
    let slot = graph.partition_point(|entry| entry.id < caller);
    if let Some(entry) = graph.get(slot)
        && entry.id == caller
    {
        return Some(entry);
    }
    graph.iter().find(|entry| entry.id == caller)
}

fn bind_profile(
    module: &TerminalModule,
    machine: &terminal_psi::TerminalMachine,
    graph: &[DescriptorMachine],
    analysis: &mut DescriptorAnalysis<'_>,
    installation: &AdmittedProviderInstallation,
    position: DescriptorPosition,
    plan: &TerminalAccessLifecyclePlan,
    arguments: &[StructuralArgument],
) -> Result<(), &'static str> {
    let TerminalAccessLifecycleExecution::CompilerPrimitive {
        profile_type: Some(profile_type),
        profile_requirements,
    } = &plan.execution
    else {
        return Err("lifecycle lost its exact core profile requirement");
    };
    let operands = plan.operation.profile_operands();
    if profile_requirements.len() != operands.len() {
        return Err("lifecycle lost its complete supply-role roster");
    }
    let caller = machine.id;
    let graph_machine =
        find_descriptor_machine(graph, caller).ok_or("produced payload machine is absent")?;
    let storage_access = if plan.operation == TerminalAccessLifecycleOperation::View {
        module
            .boundary_machine(plan.boundary)
            .and_then(|boundary| boundary.structural_parameters.first())
            .filter(|parameter| {
                matches!(
                    parameter.access,
                    terminal_psi::reading_borrow_pair_pattern!()
                )
            })
            .ok_or("borrowed placement lost its declared storage loan")?
            .access
    } else {
        StructuralAccess::Owned
    };
    for (operand, requirement) in operands.iter().zip(profile_requirements) {
        let storage = arguments
            .get(operand.storage)
            .ok_or("lifecycle lost its storage input")?;
        let profile = arguments
            .get(operand.profile)
            .ok_or("lifecycle lost its profile input")?;
        if storage.access != storage_access || profile.access != StructuralAccess::SharedBorrow {
            return Err("placement operation lost its storage access or original profile borrow");
        }
        let query = argument_query(module, graph_machine, profile)?;
        let original = resolve_unchanged_profile_producer(
            module,
            machine,
            graph,
            graph_machine,
            analysis,
            position,
            query,
        )?;
        let producer = find_block_operation(machine, original.producer)
            .ok_or("profile producer operation is absent")?;
        let call = selected_profile_call(
            &installation.installed_calls,
            caller,
            producer.id,
            requirement.boundary,
        )?;
        if call.result != producer.result
            || call.result.as_structural().is_none_or(|result| {
                result.place != original.payload.root || result.structural_type != *profile_type
            })
        {
            return Err("profile is not the complete original selected-call result");
        }
        let [borrowed_storage] = call.structural_arguments.as_slice() else {
            return Err("profile call has no exact borrowed extent input");
        };
        if borrowed_storage.access != StructuralAccess::SharedBorrow
            || !call.scalar_arguments.is_empty()
        {
            return Err("profile call differs from its shared extent contract");
        }
        let supplied = argument_storage(
            module,
            graph_machine,
            analysis,
            caller,
            original.producer,
            borrowed_storage,
        )?;
        let mut backing = storage.clone();
        if operand.occupied {
            backing.path.extend(
                plan.storage
                    .owner_storage_path(&module.types.structural_types)
                    .ok_or("lifecycle owner lost its exact backing projection")?,
            );
        }
        let (consumed, observed_position) = resolve_unchanged_consumed_storage(
            module,
            machine,
            graph,
            graph_machine,
            analysis,
            position,
            backing,
            &supplied,
        )?;
        if supplied != consumed {
            return Err("profile call and lifecycle refer to different extent occurrences");
        }
        descriptor_results::require_unchanged_observed_storage(
            &module.types.structural_types,
            graph,
            caller,
            original.producer,
            observed_position,
            &consumed,
        )?;
    }
    Ok(())
}

/// Trace a consumed extent argument back across owned `MoveStructuralValue` staging
/// operations to match the storage occurrence observed by the profile call.
///
/// Each stepped place must be produced by a unique owned `MoveStructuralValue` and
/// remain unchanged from that move to the observation site; the caller then verifies
/// the underlying storage remained unchanged from the profile call to the move.
fn resolve_unchanged_consumed_storage(
    module: &TerminalModule,
    machine: &terminal_psi::TerminalMachine,
    graph: &[DescriptorMachine],
    graph_machine: &DescriptorMachine,
    analysis: &mut DescriptorAnalysis<'_>,
    position: DescriptorPosition,
    mut current_backing: StructuralArgument,
    supplied: &DescriptorPayloadTarget,
) -> Result<(DescriptorPayloadTarget, DescriptorPosition), &'static str> {
    let caller = machine.id;
    let mut visited: arena::IdSet<PlaceId> = arena::IdSet::new();
    let mut current_position = position;
    loop {
        let consumed = argument_storage(
            module,
            graph_machine,
            analysis,
            caller,
            current_position,
            &current_backing,
        )?;
        if consumed == *supplied {
            return Ok((consumed, current_position));
        }
        let DescriptorPayloadTarget::Storage {
            location,
            completed: None,
        } = &consumed
        else {
            return Ok((consumed, current_position));
        };
        if location.root != current_backing.place {
            return Ok((consumed, current_position));
        }
        if !visited.insert(current_backing.place) {
            return Ok((consumed, current_position));
        }
        let mut producers = graph_machine
            .payload_producers
            .iter()
            .filter(|(_, root)| **root == current_backing.place);
        let Some((&move_pos, _)) = producers.next() else {
            return Ok((consumed, current_position));
        };
        if producers.next().is_some() {
            return Ok((consumed, current_position));
        }
        let Some(OperationKind::MoveStructuralValue { source }) =
            find_block_operation(machine, move_pos).map(|op| &op.kind)
        else {
            return Ok((consumed, current_position));
        };
        if source.access != StructuralAccess::Owned {
            return Ok((consumed, current_position));
        }
        descriptor_results::require_unchanged_observed_storage(
            &module.types.structural_types,
            graph,
            caller,
            move_pos,
            current_position,
            &consumed,
        )?;
        let mut next_backing = source.clone();
        next_backing
            .path
            .extend(current_backing.path.iter().cloned());
        current_backing = next_backing;
        current_position = move_pos;
    }
}

/// Resolve the original whole-value producer of a borrowed `ResourceProfile`.
///
/// A source binding such as `let profile = ResourceProfileSupply::<Role>::profile(...)`
/// lowers into `EstablishStructuralLocal` followed by a single whole-value
/// `StoreStructuralField { disposition: Vacant, path: [], field: None, value: Owned(src) }`.
/// Stepping across such a move preserves exact provenance only when the local slot
/// has a unique vacant whole-value initialization and remains unchanged from that
/// store to the observation site.
fn resolve_unchanged_profile_producer(
    module: &TerminalModule,
    machine: &terminal_psi::TerminalMachine,
    graph: &[DescriptorMachine],
    graph_machine: &DescriptorMachine,
    analysis: &mut DescriptorAnalysis<'_>,
    position: DescriptorPosition,
    mut current_query: descriptor_results::DescriptorContentsQuery,
) -> Result<descriptor_results::ProducedPayloadVersion, &'static str> {
    let caller = machine.id;
    let mut visited: arena::IdSet<PlaceId> = arena::IdSet::new();
    let mut current_position = position;
    loop {
        match descriptor_results::unchanged_payload_producer(
            &module.types.structural_types,
            graph,
            caller,
            current_position,
            &current_query,
        ) {
            Ok(original) => return Ok(original),
            Err(error) => {
                let Some(targets) =
                    analysis.payload_targets(caller, current_position, &current_query)
                else {
                    return Err(error);
                };
                let [
                    DescriptorPayloadTarget::Storage {
                        location,
                        completed: None,
                    },
                ] = targets.as_slice()
                else {
                    return Err(error);
                };
                if !location.path.is_empty() {
                    return Err(error);
                }
                if !visited.insert(location.root) {
                    return Err(error);
                }
                let mut producers = graph_machine
                    .payload_producers
                    .iter()
                    .filter(|(_, root)| **root == location.root);
                let Some((&local_producer, _)) = producers.next() else {
                    return Err(error);
                };
                if producers.next().is_some() {
                    return Err(error);
                }
                let is_structural_local = find_block_operation(machine, local_producer)
                    .is_some_and(|op| {
                        matches!(op.kind, OperationKind::EstablishStructuralLocal {})
                    });
                if !is_structural_local {
                    return Err(error);
                }
                let mut initializers = machine.blocks.iter().flat_map(|block| {
                    block
                        .operations
                        .iter()
                        .enumerate()
                        .filter_map(move |(ordinal, op)| {
                            let OperationKind::StoreStructuralField {
                                disposition: terminal_psi::StructuralStoreDisposition::Vacant,
                                destination,
                                path,
                                field: None,
                                value,
                                ..
                            } = &op.kind
                            else {
                                return None;
                            };
                            if *destination != location.root
                                || !path.is_empty()
                                || value.access != StructuralAccess::Owned
                                || !value.path.is_empty()
                            {
                                return None;
                            }
                            let ordinal = u32::try_from(ordinal).ok()?;
                            Some(((block.id, ordinal), value))
                        })
                });
                let Some((store_pos, value)) = initializers.next() else {
                    return Err(error);
                };
                if initializers.next().is_some() {
                    return Err(error);
                }
                descriptor_results::require_unchanged_observed_storage(
                    &module.types.structural_types,
                    graph,
                    caller,
                    store_pos,
                    current_position,
                    &DescriptorPayloadTarget::current(location.clone()),
                )?;
                current_position = store_pos;
                current_query = argument_query(module, graph_machine, value)?;
            }
        }
    }
}

fn selected_profile_call(
    calls: &[InstalledProviderCallEvidence],
    caller: MachineId,
    producer: OperationId,
    requirement: semantic_vocabulary::BoundaryMachineId,
) -> Result<&InstalledProviderCallEvidence, &'static str> {
    let mut matching = calls.iter().filter(|call| {
        call.caller == caller && call.invocation_site == InvocationSite::Operation(producer)
    });
    let call = matching
        .next()
        .ok_or("profile was not produced by an installed selected-provider call")?;
    if matching.next().is_some() || call.boundary != requirement {
        return Err("profile producer does not name the exact selected supply requirement");
    }
    Ok(call)
}

fn argument_query(
    module: &TerminalModule,
    graph_machine: &DescriptorMachine,
    argument: &StructuralArgument,
) -> Result<descriptor_results::DescriptorContentsQuery, &'static str> {
    let root = graph_machine
        .place_types
        .get(&argument.place)
        .ok_or("profile/extent argument has no retained root type")?;
    descriptor_results::descriptor_contents_query(
        &module.types.structural_types,
        argument.place,
        *root,
        &argument.path,
        None,
    )
    .ok_or("profile/extent argument has no complete typed projection")
}

fn argument_storage(
    module: &TerminalModule,
    graph_machine: &DescriptorMachine,
    analysis: &mut DescriptorAnalysis<'_>,
    caller: MachineId,
    position: DescriptorPosition,
    argument: &StructuralArgument,
) -> Result<DescriptorPayloadTarget, &'static str> {
    let targets = analysis
        .payload_targets(
            caller,
            position,
            &argument_query(module, graph_machine, argument)?,
        )
        .ok_or("profile extent input has unresolved backing")?;
    let [storage] = targets.as_slice() else {
        return Err("profile extent input has ambiguous descriptor backing");
    };
    Ok(storage.clone())
}

#[cfg(test)]
mod seen_slot_set_tests {
    use super::*;

    #[test]
    fn seen_slot_set_tracks_inline_and_overflow_slots() {
        let mut small = SeenSlotSet::new(12);
        assert!(small.overflow.is_empty());
        assert!(small.insert(0));
        assert!(!small.insert(0));
        assert!(small.insert(11));
        assert_eq!(small.count, 2);
        assert!(small.contains(0));
        assert!(small.contains(11));
        assert!(!small.contains(5));

        let mut large = SeenSlotSet::new(80);
        assert_eq!(large.overflow.len(), 80);
        assert!(large.insert(0));
        assert!(large.insert(79));
        assert!(!large.insert(79));
        assert_eq!(large.count, 2);
        assert!(large.contains(0));
        assert!(large.contains(79));
        assert!(!large.contains(64));
    }
}

#[cfg(test)]
mod tests;
