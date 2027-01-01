// Projects target-applicable `TerminalModule::interfaces::external_providers`
// (`ExternalProviderConformance`) into canonical v82 review records:
// - Unowned toolchain sealed/numeric intrinsics (`realization_package == None`)
//   project into `selected_providers.plans` (`realizing_package: None`,
//   `PackagePolicyProviderBinding::CompilerIntrinsic`) after verifying their
//   target-family execution identity.
// - Package-owned external providers (`realization_package == Some(package)`)
//   project into both `PackagePolicyBaseline::external_supplies` and the 1:1
//   matching `PackagePolicyCallable` with `ExternalRealization` required by
//   `PackagePolicyBaseline::validate_canonical_structure()`.
// - Dependency-owned external providers (`realization_package == Some(other)`)
//   are validated for declaration and target/binding consistency without being
//   claimed as this package's own supplies.
//
// Any target-applicable row with a missing declaration, retired/mismatched
// execution meaning, mismatched locator/binding, or unsupported requirement
// role fails closed.

use super::{
    native_bindings::ProjectedNativeBindings,
    providers::{
        ProviderReviewContext, parse_exact_nominal_identity, project_compiler_intrinsic_execution,
    },
};
use build_providers::plans::EvaluatedNativeBinding;
use diagnostics::Diagnostic;
use native_intrinsics::CompilerIntrinsicExecutionIdentity;
use review_evidence::record::*;
use semantic_vocabulary::{
    BoundaryMachineId, BoundaryRequirementKind, ExternalBindingIdentity, PackageKeyIdentity,
};
use syntax_trees::item::{ConformanceMember, Item};
use target::TargetProfile;
use terminal_psi::{
    BoundaryMachineDeclaration, ExternalProviderConformance, TerminalModule,
    TerminalSealedNativeIntrinsic,
};

pub(in crate::planning::package_review) struct ProjectedExternalSupplies {
    pub supplies: Vec<PackagePolicyExternalExecutableSupply>,
    pub callables: Vec<PackagePolicyCallable>,
    pub extra_plans: Vec<PackagePolicyProviderPlan>,
    pub covered_boundaries: Vec<BoundaryMachineId>,
    pub accounted_count: usize,
}

/// Returns whether an `ExternalProviderConformance` row applies to `target`.
///
/// Target-family sealed intrinsics (`Wasm` and `FixedImage`) are published for
/// targets outside the reviewed target; skip them here just like native
/// admission (`plan_realization.rs`), while staying fail-closed on their own
/// target families and on every `Hosted` or unsealed external provider row.
pub(in crate::planning::package_review) fn external_provider_applies_to_target(
    row: &ExternalProviderConformance,
    target: &str,
) -> bool {
    if row
        .target
        .as_deref()
        .is_some_and(|declared| declared != target)
    {
        return false;
    }
    let Some(intrinsic) = row.sealed_intrinsic else {
        return true;
    };
    match intrinsic {
        TerminalSealedNativeIntrinsic::Wasm(_) => {
            language_core::sealed_intrinsics::WasmOperation::is_wasm_target(target)
        }
        TerminalSealedNativeIntrinsic::FixedImage(_) => {
            target == language_core::sealed_intrinsics::FixedImageOperation::TARGET
        }
        TerminalSealedNativeIntrinsic::Hosted(_) => true,
    }
}

/// Project every target-applicable `module.interfaces.external_providers` row.
pub(in crate::planning::package_review) fn project(
    context: ProviderReviewContext<'_>,
    providers: &compiler::ReviewedPackageProviders,
    projected_native: &ProjectedNativeBindings,
    selected_plans: &[PackagePolicyProviderPlan],
    build_callable_identity: &str,
) -> Result<ProjectedExternalSupplies, Vec<Diagnostic>> {
    let module = context.module;
    let target_name = context.target.target_name();
    let mut supplies = Vec::new();
    let mut callables = Vec::new();
    let mut extra_plans = Vec::new();
    let mut covered_boundaries = Vec::new();
    let mut accounted_count = 0usize;
    let realization = providers.providers.realization();
    let evaluated_native_bindings = realization.evaluated_native_bindings();
    let evaluated_binding_identities = realization.evaluated_binding_identities();

    for row in &module.interfaces.external_providers {
        if !external_provider_applies_to_target(row, target_name) {
            continue;
        }
        row.validate(&module.identities)
            .map_err(super::super::declarations::unavailable)?;
        match row.realization_package {
            None => {
                project_toolchain_external_provider(
                    context,
                    row,
                    selected_plans,
                    &mut extra_plans,
                    &mut covered_boundaries,
                )?;
            }
            Some(owner) if owner != context.package => {
                validate_dependency_external_provider(context.target, row)?;
            }
            Some(owner) => {
                debug_assert_eq!(owner, context.package);
                let (supply, callable, covered) = project_package_owned_external_provider(
                    context,
                    evaluated_native_bindings,
                    evaluated_binding_identities,
                    projected_native,
                    row,
                    build_callable_identity,
                )?;
                supplies.push(supply);
                callables.push(callable);
                covered_boundaries.extend(covered);
            }
        }
        accounted_count += 1;
    }

    supplies.sort();
    if supplies
        .windows(2)
        .any(|pair| pair[0].callable() == pair[1].callable())
    {
        return Err(super::super::declarations::unavailable(
            "unique external executable supplies per callable identity",
        ));
    }
    callables.sort_by(|left, right| left.identity.cmp(&right.identity));
    if callables
        .windows(2)
        .any(|pair| pair[0].identity == pair[1].identity)
    {
        return Err(super::super::declarations::unavailable(
            "unique external realization callables",
        ));
    }
    extra_plans.sort_by(PackagePolicyProviderPlan::compare_canonical);
    extra_plans.dedup();
    covered_boundaries.sort_unstable();
    covered_boundaries.dedup();

    Ok(ProjectedExternalSupplies {
        supplies,
        callables,
        extra_plans,
        covered_boundaries,
        accounted_count,
    })
}

fn canonical_external_execution_for_target(
    row: &ExternalProviderConformance,
    target: TargetProfile,
) -> Result<Option<PackageReviewCompilerIntrinsicExecution>, Vec<Diagnostic>> {
    use language_core::sealed_intrinsics::{FixedImageOperation, HostedOperation, WasmOperation};
    let target_name = target.target_name();
    let fail = |reason: &str| super::super::declarations::unavailable(reason);
    if row
        .target
        .as_deref()
        .is_some_and(|declared| declared != target_name)
    {
        return Err(fail("an external provider matching the reviewed target"));
    }
    if (row.sealed_intrinsic.is_some() || row.numeric_intrinsic.is_some())
        && row.binding != ExternalBindingIdentity::CompilerIntrinsic
    {
        return Err(fail(
            "a compiler-intrinsic binding for a canonical intrinsic",
        ));
    }
    if row.sealed_intrinsic.is_some() && row.numeric_intrinsic.is_some() {
        return Err(fail(
            "one canonical execution meaning on an external provider",
        ));
    }
    if let Some(numeric) = row.numeric_intrinsic {
        let execution = CompilerIntrinsicExecutionIdentity::from(numeric);
        return project_compiler_intrinsic_execution(execution);
    }
    let Some(sealed) = row.sealed_intrinsic else {
        return Ok(None);
    };
    let execution = match sealed {
        TerminalSealedNativeIntrinsic::Hosted(operation) => {
            if target::HostedIntrinsicBundle::from_target_name(target_name).is_none() {
                return Err(fail("a hosted target for a hosted sealed intrinsic"));
            }
            match operation {
                HostedOperation::ProcessExit => {
                    CompilerIntrinsicExecutionIdentity::HostedExitProcessI32
                }
                HostedOperation::ConsoleWriteByte => {
                    CompilerIntrinsicExecutionIdentity::HostedWriteByteI32
                }
                HostedOperation::ConsoleReadByte => {
                    return Err(fail("a supported hosted sealed intrinsic"));
                }
            }
        }
        TerminalSealedNativeIntrinsic::FixedImage(operation) => {
            if target_name != FixedImageOperation::TARGET {
                return Err(fail("the fixed-image target for a fixed-image intrinsic"));
            }
            match operation {
                FixedImageOperation::ProgramImageRetainedSuffixStart => {
                    CompilerIntrinsicExecutionIdentity::ProgramImageRetainedSuffixStart
                }
            }
        }
        TerminalSealedNativeIntrinsic::Wasm(operation) => {
            if !WasmOperation::is_wasm_target(target_name) {
                return Err(fail("a WebAssembly target for a WebAssembly intrinsic"));
            }
            match operation {
                WasmOperation::MemoryGrow => CompilerIntrinsicExecutionIdentity::WasmMemoryGrow,
                WasmOperation::AtomicWait32 => CompilerIntrinsicExecutionIdentity::WasmAtomicWait32,
                WasmOperation::AtomicWait64 | WasmOperation::AtomicCellWait64 => {
                    CompilerIntrinsicExecutionIdentity::WasmAtomicWait64
                }
                WasmOperation::AtomicNotify | WasmOperation::AtomicCellNotify => {
                    CompilerIntrinsicExecutionIdentity::WasmAtomicNotify
                }
            }
        }
    };
    project_compiler_intrinsic_execution(execution)
}

fn is_unowned_toolchain_sealed_intrinsic(row: &ExternalProviderConformance) -> bool {
    row.sealed_intrinsic.is_some()
        && row.binding == ExternalBindingIdentity::CompilerIntrinsic
        && row.requirement_package.is_none()
        && row.realization_package.is_none()
        && row
            .provider
            .as_ref()
            .is_some_and(|owner| owner.package.is_none())
}

fn is_unowned_toolchain_numeric_intrinsic(row: &ExternalProviderConformance) -> bool {
    row.numeric_intrinsic.is_some()
        && row.binding == ExternalBindingIdentity::CompilerIntrinsic
        && row.requirement_package.is_none()
        && row.realization_package.is_none()
        && !row
            .provider
            .as_ref()
            .is_some_and(|owner| owner.package.is_some())
}

fn project_toolchain_external_provider(
    context: ProviderReviewContext<'_>,
    row: &ExternalProviderConformance,
    selected_plans: &[PackagePolicyProviderPlan],
    extra_plans: &mut Vec<PackagePolicyProviderPlan>,
    covered_boundaries: &mut Vec<BoundaryMachineId>,
) -> Result<(), Vec<Diagnostic>> {
    let incomplete = || {
        super::super::declarations::unavailable(
            "the complete toolchain external provider conformance",
        )
    };
    if !is_unowned_toolchain_sealed_intrinsic(row) && !is_unowned_toolchain_numeric_intrinsic(row) {
        return Err(incomplete());
    }
    let expected_execution = canonical_external_execution_for_target(row, context.target)?;
    let module = context.module;
    let callable_text = module
        .identities
        .text(row.realization.callable)
        .filter(|text| !text.is_empty())
        .ok_or_else(incomplete)?;
    let required_boundary = find_unique_required_boundary(module, row)?;
    covered_boundaries.push(required_boundary.id);
    if let Some(native_boundary) = find_optional_realization_boundary(module, row)? {
        covered_boundaries.push(native_boundary.id);
    }

    let already_covered = selected_plans.iter().chain(extra_plans.iter()).any(|plan| {
        plan.realizing_package.is_none()
            && plan.target == context.target.target_name()
            && plan.rows.iter().any(|plan_row| {
                matches!(
                    &plan_row.binding,
                    PackagePolicyProviderBinding::CompilerIntrinsic { machine }
                        if machine == callable_text
                ) && plan_row.compiler_intrinsic_execution == expected_execution
            })
    });
    if already_covered {
        return Ok(());
    }

    let plan = synthesize_toolchain_external_plan(
        context,
        row,
        required_boundary,
        callable_text,
        expected_execution,
    )?;
    extra_plans.push(plan);
    Ok(())
}

fn synthesize_toolchain_external_plan(
    context: ProviderReviewContext<'_>,
    row: &ExternalProviderConformance,
    required_boundary: &BoundaryMachineDeclaration,
    callable_text: &str,
    expected_execution: Option<PackageReviewCompilerIntrinsicExecution>,
) -> Result<PackagePolicyProviderPlan, Vec<Diagnostic>> {
    let incomplete = || {
        super::super::declarations::unavailable(format!(
            "the toolchain external provider plan for `{callable_text}`"
        ))
    };
    let module = context.module;
    let target_name = context.target.target_name();
    let (schema_declaration, schema_application) =
        resolve_requirement_trait_identity(context, row, required_boundary)?;
    let method_name =
        resolve_external_method_name(module, row, required_boundary, &schema_declaration)
            .ok_or_else(incomplete)?;
    let mut requirement = schema_declaration.clone();
    requirement.path.push_str("::");
    requirement.path.push_str(&method_name);

    let (parameters, parameter_type_identities, result, result_type_identity) =
        signature_from_checked_declaration(module, &row.realization)?;
    let (authority_reach, service_reach) = boundary_service_reach(context, required_boundary)?;
    let (authority_invocations, raw_invocations) =
        boundary_synchronous_invocations(context, required_boundary)?;

    let provider_type = row
        .provider
        .as_ref()
        .and_then(|owner| module.identities.text(owner.identity))
        .unwrap_or_default()
        .to_owned();
    let plan_name = format!("external-provider:{target_name}:{callable_text}");

    let service_method = PackagePolicyServiceMethod {
        completion: required_boundary.completion,
        name: method_name.clone(),
        requirement_owner: schema_declaration.clone(),
        requirement: requirement.clone(),
        signature: PackagePolicyServiceSignature {
            schema_arguments: Vec::new(),
            schema_lifetime_parameter_count: 0,
            schema_lifetime_arguments: Vec::new(),
            application_lifetime_parameter_count: 0,
            requirement_arguments: Vec::new(),
            requirement_lifetime_arguments: Vec::new(),
            requirement_lifetime_parameter_count: 0,
            static_parameters: Vec::new(),
            parameters,
            result,
        },
        authority: PackagePolicyServiceAuthority {
            service_reach: authority_reach,
            synchronous_invocations: authority_invocations,
            progress_premises: Vec::new(),
        },
        parameter_count: parameter_type_identities.len(),
        parameter_type_identities,
        entry_claims: Vec::new(),
        has_result: result_type_identity.is_some(),
        result_type_identity,
        domain_memberships: Vec::new(),
        result_claims: Vec::new(),
        service_reach,
        synchronous_invocations: raw_invocations,
        may_suspend: row.realization.published_may_suspend,
        may_block: row.realization.published_may_block,
        admitted_same_stack_bytes: 0,
        terminates_guarantee: required_boundary.unconditional_termination,
        termination_premises: Vec::new(),
        identities: Default::default(),
        calling: Vec::new(),
    };
    let provider_row = PackagePolicyProviderRow {
        method: method_name,
        requirement,
        requirement_application: None,
        realization: None,
        native_build: None,
        requirement_lifetime_partition: Vec::new(),
        admitted_same_stack_bytes: 0,
        binding: PackagePolicyProviderBinding::CompilerIntrinsic {
            machine: callable_text.to_owned(),
        },
        compiler_intrinsic_execution: expected_execution,
        installation_reach: None,
    };

    Ok(PackagePolicyProviderPlan {
        plan_name,
        realizing_package: None,
        schema_declaration,
        schema_application,
        provider_type,
        provider_type_declaration: None,
        provider_application: None,
        target: target_name.to_owned(),
        methods: vec![service_method],
        rows: vec![provider_row],
        grants: Vec::new(),
    })
}

fn validate_dependency_external_provider(
    target: TargetProfile,
    row: &ExternalProviderConformance,
) -> Result<(), Vec<Diagnostic>> {
    match &row.binding {
        ExternalBindingIdentity::CompilerIntrinsic => {
            if row.sealed_intrinsic.is_some() || row.numeric_intrinsic.is_some() {
                let _ = canonical_external_execution_for_target(row, target)?;
            }
            Ok(())
        }
        ExternalBindingIdentity::Syscall { number } => {
            if u32::try_from(*number).is_err() {
                return Err(super::super::declarations::unavailable(
                    "a valid syscall number on a dependency external provider",
                ));
            }
            Ok(())
        }
    }
}

fn project_package_owned_external_provider(
    context: ProviderReviewContext<'_>,
    evaluated_native_bindings: &[EvaluatedNativeBinding],
    evaluated_binding_identities: &terminal_psi::TerminalIdentityTable,
    projected_native: &ProjectedNativeBindings,
    row: &ExternalProviderConformance,
    build_callable_identity: &str,
) -> Result<
    (
        PackagePolicyExternalExecutableSupply,
        PackagePolicyCallable,
        Vec<BoundaryMachineId>,
    ),
    Vec<Diagnostic>,
> {
    let incomplete = || {
        super::super::declarations::unavailable(
            "the complete package-owned external provider supply",
        )
    };
    let module = context.module;
    let package = context.package;
    let (target_context, expected_target) = match row.target.as_deref() {
        None => (
            PackagePolicyTargetContext::TargetIndependent,
            context.target,
        ),
        Some(declared) => {
            let profile =
                TargetProfile::from_canonical_target_name(declared).map_err(|_| incomplete())?;
            (
                PackagePolicyTargetContext::TargetMember {
                    target: declared.to_owned(),
                },
                profile,
            )
        }
    };
    let required_boundary = find_unique_required_boundary(module, row)?;
    let native_boundary = find_optional_realization_boundary(module, row)?;
    let mut covered = vec![required_boundary.id];
    if let Some(boundary) = native_boundary {
        covered.push(boundary.id);
    }

    let raw_machine = module
        .identities
        .text(row.realization.machine.identity())
        .filter(|text| !text.is_empty())
        .ok_or_else(incomplete)?;
    let callable_identity = resolve_package_owned_identity(package, raw_machine)?;
    let role = resolve_external_callable_role(context, &callable_identity);

    let (callable_parameters, _param_type_ids, return_type, _result_type_id) =
        signature_from_checked_declaration(module, &row.realization)?;
    let external_parameters: Vec<PackageReviewExternalCallableParameter> = callable_parameters
        .iter()
        .map(|parameter| {
            PackageReviewExternalCallableParameter::new(
                parameter.type_identity.clone(),
                parameter.is_const,
                parameter.is_mutable,
            )
        })
        .collect();
    let external_signature = PackagePolicyExternalCallableSignature::new(
        0,
        Vec::new(),
        Vec::new(),
        external_parameters,
        return_type.clone(),
    );

    let (external_requirement, callable_conformances) = match required_boundary.kind {
        BoundaryRequirementKind::Trait => {
            let (trait_identity, _) =
                resolve_requirement_trait_identity(context, row, required_boundary)?;
            let method_name =
                resolve_external_method_name(module, row, required_boundary, &trait_identity)
                    .ok_or_else(incomplete)?;
            let mut requirement_identity = trait_identity.clone();
            requirement_identity.path.push_str("::");
            requirement_identity.path.push_str(&method_name);
            let alias = row
                .provider
                .as_ref()
                .and_then(|owner| module.identities.text(owner.identity))
                .filter(|text| !text.is_empty())
                .map(str::to_owned);
            let conformance = PackagePolicyCallableConformance::new(
                trait_identity,
                requirement_identity,
                Vec::new(),
                Vec::new(),
                alias,
            );
            (
                PackagePolicyExternalRequirement::Trait(conformance.clone()),
                vec![conformance],
            )
        }
        BoundaryRequirementKind::Machine => {
            let raw_requirement = module
                .identities
                .text(row.requirement.identity())
                .filter(|text| !text.is_empty())
                .ok_or_else(incomplete)?;
            let requirement_identity =
                resolve_nominal_with_optional_package(row.requirement_package, raw_requirement)?;
            (
                PackagePolicyExternalRequirement::TopLevelRequirement {
                    identity: requirement_identity,
                    signature: external_signature.clone(),
                    alias: None,
                },
                Vec::new(),
            )
        }
        BoundaryRequirementKind::Operator => {
            return Err(super::super::declarations::unavailable(
                "an operator external provider realization",
            ));
        }
    };

    let external_binding = project_package_external_binding(
        context,
        evaluated_native_bindings,
        evaluated_binding_identities,
        projected_native,
        row,
        expected_target,
        build_callable_identity,
    )?;

    let effect_boundary = native_boundary.unwrap_or(required_boundary);
    let (service_ceiling, _) = boundary_service_reach(context, effect_boundary)?;
    let (declared_invocations, _) = boundary_synchronous_invocations(context, effect_boundary)?;
    let termination = if effect_boundary.unconditional_termination {
        PackagePolicyTermination::Terminates {
            premises: Vec::new(),
        }
    } else {
        PackagePolicyTermination::NoGuarantee
    };
    let published_crash =
        super::super::callables::published_crash_routes(&effect_boundary.crash_routes)?;

    let supply = PackagePolicyExternalExecutableSupply::new(
        callable_identity.clone(),
        target_context.clone(),
        external_signature,
        external_requirement,
        external_binding,
    );
    let callable = PackagePolicyCallable {
        target_context,
        role,
        identity: callable_identity,
        supply: PackageReviewCallableSupply::ExternalRealization,
        spelling: None,
        lifetime_parameter_count: 0,
        type_parameters: Vec::new(),
        conformance_bounds: Vec::new(),
        parameters: callable_parameters,
        native_callback_parameters: Vec::new(),
        return_type,
        conformances: callable_conformances,
        operator_realizations: Vec::new(),
        requirement_realizations: Vec::new(),
        contracts: Vec::new(),
        declared_service_reach: PackagePolicyServiceReach::Declared(service_ceiling.clone()),
        service_reach_dependency: PackagePolicyServiceReachDependency {
            concrete: service_ceiling,
            parameters: Vec::new(),
            members: Vec::new(),
        },
        checked_service_reach: PackageReviewCheckedServiceReach::NoCheckedBody,
        unresolved_installation_reaches: Vec::new(),
        declared_synchronous_invocations: Some(declared_invocations),
        realized_synchronous_invocations: Vec::new(),
        capability_flows: Vec::new(),
        reachable_capability_flows: Vec::new(),
        checked_may_suspend: row.realization.published_may_suspend,
        checked_may_block: row.realization.published_may_block,
        declared_may_suspend: Some(row.realization.published_may_suspend),
        declared_may_block: Some(row.realization.published_may_block),
        declared_termination: Some(termination.clone()),
        checked_termination: termination,
        checked_crash: PackagePolicyCrash {
            interface: PackageReviewCrashInterface::PublishedCeiling,
            published: published_crash,
            structural_runtime_requirements: None,
            inferred: PackagePolicyInferredCrash::Unknown,
        },
        mutation: PackagePolicyMutation {
            completeness: PackageReviewWriteFrameCompleteness::Opaque,
            paths: Vec::new(),
        },
    };
    Ok((supply, callable, covered))
}

fn project_package_external_binding(
    context: ProviderReviewContext<'_>,
    evaluated_native_bindings: &[EvaluatedNativeBinding],
    evaluated_binding_identities: &terminal_psi::TerminalIdentityTable,
    projected_native: &ProjectedNativeBindings,
    row: &ExternalProviderConformance,
    expected_target: TargetProfile,
    build_callable_identity: &str,
) -> Result<PackagePolicyExternalBinding, Vec<Diagnostic>> {
    let module = context.module;
    let realization_callable = module
        .identities
        .text(row.realization.callable)
        .filter(|text| !text.is_empty())
        .ok_or_else(|| {
            super::super::declarations::unavailable("the external provider callable identity")
        })?;
    let requirement_callable = module
        .identities
        .text(row.requirement_identity)
        .filter(|text| !text.is_empty())
        .ok_or_else(|| {
            super::super::declarations::unavailable("the external provider requirement identity")
        })?;

    match &row.binding {
        ExternalBindingIdentity::CompilerIntrinsic => {
            if row.sealed_intrinsic.is_some() || row.numeric_intrinsic.is_some() {
                let _ = canonical_external_execution_for_target(row, expected_target)?;
            }
            Ok(PackagePolicyExternalBinding::CompilerIntrinsic)
        }
        ExternalBindingIdentity::Syscall { number } => {
            if u32::try_from(*number).is_err() {
                return Err(super::super::declarations::unavailable(
                    "a valid syscall number on an external provider",
                ));
            }
            let mut matched_syscall = None;
            for evaluated in evaluated_native_bindings {
                if evaluated.target() != expected_target {
                    continue;
                }
                let matches_req = evaluated.receipt().build_origin().is_some_and(|origin| {
                    matches!(
                        evaluated_binding_identities.text(origin.requirement_identity),
                        Some(text) if text == realization_callable || text == requirement_callable
                    )
                });
                if !matches_req {
                    continue;
                }
                match evaluated {
                    EvaluatedNativeBinding::Syscall(syscall) if syscall.number() == *number => {
                        if matched_syscall.replace(syscall).is_some() {
                            return Err(super::super::declarations::unavailable(
                                "one evaluated syscall binding for an external provider",
                            ));
                        }
                    }
                    EvaluatedNativeBinding::Syscall(_)
                    | EvaluatedNativeBinding::Import(_)
                    | EvaluatedNativeBinding::FunctionField(_) => {
                        return Err(super::super::declarations::unavailable(
                            "a matching evaluated syscall locator for an external provider",
                        ));
                    }
                }
            }
            if matched_syscall.is_some() {
                if expected_target.platform_family() != target::TargetPlatformFamily::Linux
                    || build_callable_identity.is_empty()
                    || context.build_identity.owner
                        != PackageReviewNominalOwner::Package(context.package)
                {
                    return Err(super::super::declarations::unavailable(
                        "the external syscall's evaluated Build producer",
                    ));
                }
                let producer = PackagePolicyEvaluatedBindingProducer {
                    declaration: context.build_identity.clone(),
                    package: Some(context.package),
                    callable_identity: build_callable_identity.to_owned(),
                };
                return Ok(PackagePolicyExternalBinding::NormalizedSyscall {
                    target: expected_target.identity().as_str().to_owned(),
                    number: *number,
                    producer,
                });
            }
            // Refuse if a projected native binding on the same requirement carries a conflicting mechanism.
            let conflicts_native = projected_native.bindings.iter().any(|binding| {
                binding.method.requirement.path == requirement_callable
                    && !matches!(
                        binding.binding,
                        PackagePolicyProviderBinding::Syscall { number: bound, .. } if bound == *number
                    )
            });
            if conflicts_native {
                return Err(super::super::declarations::unavailable(
                    "consistent native and external syscall bindings",
                ));
            }
            Ok(PackagePolicyExternalBinding::Syscall { number: *number })
        }
    }
}

fn find_unique_required_boundary<'a>(
    module: &'a TerminalModule,
    row: &ExternalProviderConformance,
) -> Result<&'a BoundaryMachineDeclaration, Vec<Diagnostic>> {
    let mut matches = module
        .interfaces
        .boundary_machines
        .iter()
        .filter(|boundary| {
            boundary.identity == row.requirement_identity
                && boundary
                    .declaration
                    .as_ref()
                    .is_some_and(|declaration| declaration.source.machine == row.requirement)
        });
    match (matches.next(), matches.next()) {
        (Some(boundary), None) => Ok(boundary),
        _ => Err(super::super::declarations::unavailable(
            "a unique required boundary declaration for an external provider",
        )),
    }
}

fn find_optional_realization_boundary<'a>(
    module: &'a TerminalModule,
    row: &ExternalProviderConformance,
) -> Result<Option<&'a BoundaryMachineDeclaration>, Vec<Diagnostic>> {
    let mut matches = module
        .interfaces
        .boundary_machines
        .iter()
        .filter(|boundary| {
            boundary
                .declaration
                .as_ref()
                .is_some_and(|declaration| declaration.source == row.realization)
        });
    match (matches.next(), matches.next()) {
        (Some(boundary), None) => Ok(Some(boundary)),
        (None, None) => Ok(None),
        _ => Err(super::super::declarations::unavailable(
            "at most one direct boundary declaration for an external provider",
        )),
    }
}

fn resolve_package_owned_identity(
    package: PackageKeyIdentity,
    raw: &str,
) -> Result<PackageReviewNominalIdentity, Vec<Diagnostic>> {
    let incomplete = || {
        super::super::declarations::unavailable(
            "a package-owned nominal identity for an external provider",
        )
    };
    if raw.is_empty() {
        return Err(incomplete());
    }
    if raw.starts_with("nominal(") {
        let parsed = parse_exact_nominal_identity(raw).ok_or_else(incomplete)?;
        if parsed.owner != PackageReviewNominalOwner::Package(package) {
            return Err(incomplete());
        }
        return Ok(parsed);
    }
    Ok(PackageReviewNominalIdentity {
        owner: PackageReviewNominalOwner::Package(package),
        path: raw.to_owned(),
    })
}

fn resolve_nominal_with_optional_package(
    package: Option<PackageKeyIdentity>,
    raw: &str,
) -> Result<PackageReviewNominalIdentity, Vec<Diagnostic>> {
    let incomplete = || {
        super::super::declarations::unavailable(
            "a resolved nominal identity for an external requirement",
        )
    };
    if raw.is_empty() {
        return Err(incomplete());
    }
    if raw.starts_with("nominal(") {
        let parsed = parse_exact_nominal_identity(raw).ok_or_else(incomplete)?;
        if let Some(expected_package) = package
            && parsed.owner != PackageReviewNominalOwner::Package(expected_package)
        {
            return Err(incomplete());
        }
        return Ok(parsed);
    }
    if let Some(owner_package) = package {
        return Ok(PackageReviewNominalIdentity {
            owner: PackageReviewNominalOwner::Package(owner_package),
            path: raw.to_owned(),
        });
    }
    Err(incomplete())
}

fn resolve_external_callable_role(
    context: ProviderReviewContext<'_>,
    identity: &PackageReviewNominalIdentity,
) -> PackagePolicyCallableRole {
    let ast = &context.declarations.syntax.ast;
    for &handle in ast.root_item_handles() {
        match ast.root_item(handle) {
            Item::Machine(machine) => {
                let Some(file) = super::super::declarations::selected_file_at(
                    context.files,
                    machine.name.source_span(),
                ) else {
                    continue;
                };
                if file.package_identity != Some(context.package) {
                    continue;
                }
                let Ok(logical) = file.logical_filename() else {
                    continue;
                };
                let candidate_path = format!("{logical}::{}", machine.name.as_str(ast));
                if candidate_path == identity.path {
                    return if machine.is_public {
                        PackagePolicyCallableRole::Public
                    } else {
                        PackagePolicyCallableRole::PrivateExternal
                    };
                }
            }
            Item::Conformance(conformance) => {
                let Some(alias) = conformance.alias.as_ref() else {
                    continue;
                };
                let Some(file) = super::super::declarations::selected_file_at(
                    context.files,
                    alias.source_span(),
                ) else {
                    continue;
                };
                if file.package_identity != Some(context.package) {
                    continue;
                }
                let Ok(logical) = file.logical_filename() else {
                    continue;
                };
                for member in ast.items.conformance_members(conformance.members) {
                    let ConformanceMember::Machine(machine) = member else {
                        continue;
                    };
                    let candidate_path = format!(
                        "{logical}::{}::{}",
                        alias.as_str(ast),
                        machine.name.as_str(ast)
                    );
                    if candidate_path == identity.path {
                        return if conformance.is_public && machine.is_public {
                            PackagePolicyCallableRole::Public
                        } else {
                            PackagePolicyCallableRole::PrivateExternal
                        };
                    }
                }
            }
            Item::Trait(_)
            | Item::Data(_)
            | Item::Domain(_)
            | Item::Const(_)
            | Item::TypeAlias(_)
            | Item::Measure(_)
            | Item::Package(_)
            | Item::Use(_) => {}
        }
    }
    PackagePolicyCallableRole::PrivateExternal
}

fn resolve_requirement_trait_identity(
    context: ProviderReviewContext<'_>,
    row: &ExternalProviderConformance,
    required_boundary: &BoundaryMachineDeclaration,
) -> Result<
    (
        PackageReviewNominalIdentity,
        Option<PackageReviewTypeIdentity>,
    ),
    Vec<Diagnostic>,
> {
    if let Some(service_id) = required_boundary.owning_service
        && let Some(reviewed) = context
            .reviewed_services
            .iter()
            .find(|service| service.id == service_id)
    {
        return Ok((
            reviewed.identity.declaration.clone(),
            reviewed.identity.application.clone(),
        ));
    }
    let module = context.module;
    let raw_requirement = module
        .identities
        .text(row.requirement.identity())
        .filter(|text| !text.is_empty())
        .ok_or_else(|| {
            super::super::declarations::unavailable("the external provider requirement trait")
        })?;
    let declaration =
        resolve_nominal_with_optional_package(row.requirement_package, raw_requirement)?;
    Ok((declaration, None))
}

fn resolve_external_method_name(
    module: &TerminalModule,
    row: &ExternalProviderConformance,
    required_boundary: &BoundaryMachineDeclaration,
    trait_identity: &PackageReviewNominalIdentity,
) -> Option<String> {
    if let Some(schema) = &row.requirement_schema
        && let Some(method) = module.identities.text(schema.method)
        && !method.is_empty()
    {
        return Some(method.to_owned());
    }
    if let Some(declaration) = &required_boundary.declaration
        && let Some(state_text) = module.identities.text(declaration.source.state.identity())
    {
        let raw_path = parse_exact_nominal_identity(state_text)
            .map(|parsed| parsed.path)
            .unwrap_or_else(|| state_text.to_owned());
        if let Some(tail) = raw_path.rsplit("::").next()
            && !tail.is_empty()
        {
            return Some(tail.to_owned());
        }
    }
    let req_text = module.identities.text(row.requirement_identity)?;
    let head = req_text.split(",parameters(").next().unwrap_or(req_text);
    let trimmed = head.split(['<', '#']).next().unwrap_or(head);
    let tail = trimmed
        .rsplit("::")
        .next()
        .unwrap_or(trimmed)
        .trim_end_matches([')', ',', '\\']);
    if !tail.is_empty() && tail != trait_identity.path {
        Some(tail.to_owned())
    } else {
        None
    }
}

fn signature_from_checked_declaration(
    module: &TerminalModule,
    declaration: &terminal_psi::CheckedMachineDeclaration,
) -> Result<
    (
        Vec<PackageReviewSignatureParameter>,
        Vec<String>,
        Option<PackageReviewTypeIdentity>,
        Option<String>,
    ),
    Vec<Diagnostic>,
> {
    let incomplete = || {
        super::super::declarations::unavailable("the complete signature of an external provider")
    };
    let mut parameters = Vec::with_capacity(declaration.parameter_types.len());
    let mut parameter_type_identities = Vec::with_capacity(declaration.parameter_types.len());
    for (parameter_index, &type_index) in declaration.parameter_types.iter().enumerate() {
        let canonical = module
            .identities
            .text(type_index)
            .filter(|text| !text.is_empty())
            .ok_or_else(incomplete)?;
        parameters.push(PackageReviewSignatureParameter {
            name: format!("parameter_{parameter_index}"),
            type_identity: PackageReviewTypeIdentity {
                canonical: canonical.to_owned(),
            },
            is_const: false,
            is_mutable: false,
        });
        parameter_type_identities.push(canonical.to_owned());
    }
    let result_text = module
        .identities
        .text(declaration.result_type)
        .filter(|text| !text.is_empty())
        .ok_or_else(incomplete)?;
    let (result, result_type_identity) = if result_text == "unit" {
        (None, None)
    } else {
        (
            Some(PackageReviewTypeIdentity {
                canonical: result_text.to_owned(),
            }),
            Some(result_text.to_owned()),
        )
    };
    Ok((
        parameters,
        parameter_type_identities,
        result,
        result_type_identity,
    ))
}

fn boundary_service_reach(
    context: ProviderReviewContext<'_>,
    boundary: &BoundaryMachineDeclaration,
) -> Result<(Vec<PackageReviewServiceIdentity>, Vec<String>), Vec<Diagnostic>> {
    let mut authority_reach = Vec::with_capacity(boundary.published_service_ceiling.len());
    let mut reach_names = Vec::with_capacity(boundary.published_service_ceiling.len());
    for &service_id in &boundary.published_service_ceiling {
        let reviewed = context
            .reviewed_services
            .iter()
            .find(|service| service.id == service_id)
            .ok_or_else(|| {
                super::super::declarations::unavailable("a checked service declaration")
            })?;
        authority_reach.push(reviewed.identity.clone());
        let raw_name = context
            .module
            .service(service_id)
            .and_then(|service| context.module.identities.text(service.identity))
            .ok_or_else(|| {
                super::super::declarations::unavailable("a published service identity")
            })?;
        reach_names.push(raw_name.to_owned());
    }
    authority_reach.sort();
    authority_reach.dedup();
    reach_names.sort();
    reach_names.dedup();
    Ok((authority_reach, reach_names))
}

fn boundary_synchronous_invocations(
    context: ProviderReviewContext<'_>,
    boundary: &BoundaryMachineDeclaration,
) -> Result<
    (
        Vec<PackageReviewSynchronousInvocation>,
        Vec<service_surface::ServiceSynchronousInvocation>,
    ),
    Vec<Diagnostic>,
> {
    let mut authority = Vec::new();
    let mut raw = Vec::new();
    for &service_id in &boundary.published_synchronous_entries {
        let reviewed = context
            .reviewed_services
            .iter()
            .find(|service| service.id == service_id)
            .ok_or_else(|| {
                super::super::declarations::unavailable("a checked synchronous invocation service")
            })?;
        authority.push(PackageReviewSynchronousInvocation::Service(
            reviewed.identity.clone(),
        ));
        let raw_name = context
            .module
            .service(service_id)
            .and_then(|service| context.module.identities.text(service.identity))
            .ok_or_else(|| {
                super::super::declarations::unavailable(
                    "a published synchronous invocation service identity",
                )
            })?;
        raw.push(service_surface::ServiceSynchronousInvocation::Service(
            Box::from(raw_name),
        ));
    }
    authority.sort();
    authority.dedup();
    raw.sort();
    raw.dedup();
    Ok((authority, raw))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::planning::package_review::{policy, services};
    use language_core::sealed_intrinsics::{FixedImageOperation, HostedOperation, WasmOperation};
    use semantic_vocabulary::{
        BoundaryCompletion, IntegerSign, IntegerType, MachineId, ScalarType, ServiceId,
    };
    use source_admission::{SourceOrigin, SourceResolutionStratum};
    use terminal_psi::{
        BoundaryDeclarationRole, BoundaryMachineDeclaration, BoundaryMachineResult,
        BoundaryParameterKind, CheckedBoundaryCallable, CheckedBoundaryExecution,
        CheckedMachineDeclaration, ExternalProviderOwner, NominalDeclarationIdentity,
        TerminalIdentityTableBuilder,
    };

    fn encode_hex_digest(digest: [u8; 32]) -> String {
        use std::fmt::Write;
        let mut encoded = String::with_capacity(64);
        for byte in digest {
            let _ = write!(&mut encoded, "{byte:02x}");
        }
        encoded
    }

    fn make_minimal_external_row(
        identities: &mut TerminalIdentityTableBuilder,
        target: Option<&str>,
        sealed_intrinsic: Option<TerminalSealedNativeIntrinsic>,
        realization_package: Option<PackageKeyIdentity>,
        requirement_package: Option<PackageKeyIdentity>,
        binding: ExternalBindingIdentity,
    ) -> (ExternalProviderConformance, BoundaryMachineDeclaration) {
        let req_owner_text = match requirement_package {
            Some(pkg) => format!(
                "nominal(package-owner(32:{}),path(main.omg::ExtSvc))",
                encode_hex_digest(pkg.digest())
            ),
            None => format!(
                "nominal(toolchain-source-owner(32:{}),path(core/wasm.omg::WasmMem))",
                "11".repeat(32)
            ),
        };
        let req_state_text = match requirement_package {
            Some(pkg) => format!(
                "nominal(package-owner(32:{}),path(main.omg::ExtSvc::op))",
                encode_hex_digest(pkg.digest())
            ),
            None => format!(
                "nominal(toolchain-source-owner(32:{}),path(core/wasm.omg::WasmMem::grow))",
                "11".repeat(32)
            ),
        };
        let real_machine_text = match realization_package {
            Some(pkg) => format!(
                "nominal(package-owner(32:{}),path(main.omg::ExtImpl::op))",
                encode_hex_digest(pkg.digest())
            ),
            None => format!(
                "nominal(toolchain-source-owner(32:{}),path(core/wasm.omg::WasmImpl::grow))",
                "11".repeat(32)
            ),
        };
        let req_owner = identities.intern(&req_owner_text);
        let req_state = identities.intern(&req_state_text);
        let req_callable = identities.intern("main.omg::ExtSvc::op()");
        let req_sem = identities.intern("sem::ExtSvc::op");
        let real_machine = identities.intern(&real_machine_text);
        let real_state = identities.intern(&real_machine_text);
        let real_callable = identities.intern("main.omg::ExtImpl::op()");
        let real_sem = identities.intern("sem::ExtImpl::op");
        let u32_id = identities.intern("u32");
        let prov_decl = identities.intern(&real_machine_text);
        let prov_ident = identities.intern("ExtImpl");

        let checked_req = CheckedMachineDeclaration {
            crypto_round: None,
            machine: NominalDeclarationIdentity::new(req_owner),
            state: NominalDeclarationIdentity::new(req_state),
            semantic_declaration: req_sem,
            parameter_types: vec![u32_id],
            callable: req_callable,
            result_type: u32_id,
            contract: [1; 32],
            published_may_suspend: false,
            published_may_block: false,
            specialization: None,
        };
        let checked_real = CheckedMachineDeclaration {
            crypto_round: None,
            machine: NominalDeclarationIdentity::new(real_machine),
            state: NominalDeclarationIdentity::new(real_state),
            semantic_declaration: real_sem,
            parameter_types: vec![u32_id],
            callable: real_callable,
            result_type: u32_id,
            contract: [2; 32],
            published_may_suspend: false,
            published_may_block: false,
            specialization: None,
        };
        let conformance = ExternalProviderConformance {
            requirement: NominalDeclarationIdentity::new(req_owner),
            requirement_identity: req_callable,
            requirement_package,
            numeric_intrinsic: None,
            sealed_intrinsic,
            requirement_schema: None,
            target: target.map(Into::into),
            realization: checked_real,
            realization_package,
            provider: Some(ExternalProviderOwner {
                declaration: NominalDeclarationIdentity::new(prov_decl),
                identity: prov_ident,
                package: realization_package,
            }),
            binding,
        };
        let boundary = BoundaryMachineDeclaration {
            id: BoundaryMachineId::new(1).unwrap(),
            identity: req_callable,
            owner: NominalDeclarationIdentity::new(req_owner),
            declaration: Some(CheckedBoundaryCallable {
                source: checked_req,
                execution: CheckedBoundaryExecution::Provider,
                method_arguments: Vec::new(),
                service_declaration: [0; 32],
                operational_dependencies: None,
            }),
            numeric_intrinsic: None,
            role: BoundaryDeclarationRole::Callable,
            kind: BoundaryRequirementKind::Trait,
            completion: BoundaryCompletion::NormalReturn,
            unconditional_termination: true,
            attachment: None,
            owning_service: Some(ServiceId::new(1).unwrap()),
            fixed_service_reach: Vec::new(),
            service_reach_is_installation_bound: false,
            published_service_ceiling: Vec::new(),
            published_synchronous_entries: Vec::new(),
            parameter_order: vec![BoundaryParameterKind::Scalar],
            scalar_parameters: vec![ScalarType::Integer(
                IntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
            )],
            scalar_secret_parameters: Vec::new(),
            structural_parameters: Vec::new(),
            requires: Vec::new(),
            normal_qualifications: Vec::new(),
            scalar_domain_requirements: Vec::new(),
            membership_requires: Vec::new(),
            membership_ensures: Vec::new(),
            result: BoundaryMachineResult::Scalar(
                ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap()).into(),
            ),
            result_lifetimes: None,
            scalar_requires: Vec::new(),
            scalar_ensures: Vec::new(),
            crash_routes: Vec::new(),
            reference_outputs: Vec::new(),
            program_local_root_introductions: Vec::new(),
            content_guarantees: Vec::new(),
        };
        (conformance, boundary)
    }

    #[test]
    fn canonical_external_execution_validates_target_families_and_refuses_retired() {
        let mut identities = TerminalIdentityTableBuilder::default();
        let (wasm_row, _) = make_minimal_external_row(
            &mut identities,
            None,
            Some(TerminalSealedNativeIntrinsic::Wasm(
                WasmOperation::MemoryGrow,
            )),
            None,
            None,
            ExternalBindingIdentity::CompilerIntrinsic,
        );
        assert!(external_provider_applies_to_target(
            &wasm_row,
            "wasm32_wasi"
        ));
        assert!(!external_provider_applies_to_target(
            &wasm_row,
            "linux_x86_64"
        ));
        assert_eq!(
            canonical_external_execution_for_target(&wasm_row, TargetProfile::Wasm32Wasi),
            Ok(None)
        );
        assert!(
            canonical_external_execution_for_target(&wasm_row, TargetProfile::LinuxX64).is_err()
        );

        let (fixed_row, _) = make_minimal_external_row(
            &mut identities,
            Some(FixedImageOperation::TARGET),
            Some(TerminalSealedNativeIntrinsic::FixedImage(
                FixedImageOperation::ProgramImageRetainedSuffixStart,
            )),
            None,
            None,
            ExternalBindingIdentity::CompilerIntrinsic,
        );
        assert_eq!(
            canonical_external_execution_for_target(&fixed_row, TargetProfile::UefiX64),
            Ok(Some(
                PackageReviewCompilerIntrinsicExecution::ProgramImageRetainedSuffixStart
            ))
        );
        assert!(
            canonical_external_execution_for_target(&fixed_row, TargetProfile::LinuxX64).is_err()
        );

        let (hosted_exit, _) = make_minimal_external_row(
            &mut identities,
            None,
            Some(TerminalSealedNativeIntrinsic::Hosted(
                HostedOperation::ProcessExit,
            )),
            None,
            None,
            ExternalBindingIdentity::CompilerIntrinsic,
        );
        assert_eq!(
            canonical_external_execution_for_target(&hosted_exit, TargetProfile::LinuxX64),
            Ok(Some(
                PackageReviewCompilerIntrinsicExecution::HostedExitProcessI32
            ))
        );
        assert!(
            canonical_external_execution_for_target(&hosted_exit, TargetProfile::UefiX64).is_err()
        );

        let (retired_read, _) = make_minimal_external_row(
            &mut identities,
            None,
            Some(TerminalSealedNativeIntrinsic::Hosted(
                HostedOperation::ConsoleReadByte,
            )),
            None,
            None,
            ExternalBindingIdentity::CompilerIntrinsic,
        );
        assert!(
            canonical_external_execution_for_target(&retired_read, TargetProfile::LinuxX64)
                .is_err()
        );
    }

    #[test]
    fn package_owned_external_provider_emits_canonical_supply_and_matching_callable() {
        let package = PackageKeyIdentity::from_digest([0x55; 32]).unwrap();
        let target = TargetProfile::LinuxX64;
        let mut identities = TerminalIdentityTableBuilder::default();
        let (conformance, boundary) = make_minimal_external_row(
            &mut identities,
            Some("linux_x86_64"),
            None,
            Some(package),
            Some(package),
            ExternalBindingIdentity::Syscall { number: 39 },
        );
        let svc_ident = identities.intern("main.omg::ExtSvc");
        let mut module = TerminalModule::declarations();
        module.identities = identities.build();
        module
            .interfaces
            .services
            .push(terminal_psi::ServiceDeclaration {
                id: ServiceId::new(1).unwrap(),
                identity: svc_ident,
                parents: Vec::new(),
            });
        module.interfaces.boundary_machines.push(boundary);
        module.interfaces.external_providers.push(conformance);

        let mut sources = source_compiler::representations::source_inputs::SourceMap::default();
        let _ = sources.add_checked_instance(
            "pkg/main.omg".into(),
            "public machine unused_anchor() {}",
            "pkg".into(),
            Some(package),
            SourceOrigin::User,
            SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Product,
        );
        let declarations =
            source_compiler::compile_product::PackageDeclarations::from_test_source_map(
                &sources,
                Vec::new(),
            );
        let reviewed_services = vec![services::ReviewedService {
            id: ServiceId::new(1).unwrap(),
            identity: PackageReviewServiceIdentity {
                declaration: PackageReviewNominalIdentity {
                    owner: PackageReviewNominalOwner::Package(package),
                    path: "main.omg::ExtSvc".into(),
                },
                application: None,
            },
        }];
        let build_identity = PackageReviewNominalIdentity {
            owner: PackageReviewNominalOwner::Package(package),
            path: "build.omg::build".into(),
        };
        let context = ProviderReviewContext {
            declarations: &declarations,
            files: &sources,
            module: &module,
            reviewed_services: &reviewed_services,
            build_identity: &build_identity,
            exact_toolchain_sources: &[],
            package,
            target,
        };
        let empty_native = ProjectedNativeBindings {
            bindings: Vec::new(),
            representation_demands: Vec::new(),
            covered_boundaries: Vec::new(),
            callback_slots: Vec::new(),
            covered_unused_generic_count: 0,
        };
        let empty_identities = terminal_psi::TerminalIdentityTable::default();
        let (supply, callable, covered) = project_package_owned_external_provider(
            context,
            &[],
            &empty_identities,
            &empty_native,
            &module.interfaces.external_providers[0],
            "build.omg::build",
        )
        .unwrap();
        assert_eq!(covered, vec![BoundaryMachineId::new(1).unwrap()]);
        let baseline = PackagePolicyBaseline {
            schema_version: review_evidence::encoding::PACKAGE_POLICY_BASELINE_VERSION,
            package,
            target,
            public_api: PackagePolicyPublicApi {
                traits: Vec::new(),
                conformances: Vec::new(),
                propositions: Vec::new(),
                consts: Vec::new(),
                data: Vec::new(),
                type_aliases: Vec::new(),
                mathematical_definitions: Vec::new(),
                domains: Vec::new(),
                operators: Vec::new(),
            },
            callables: PackagePolicyCallables {
                package,
                target,
                callables: vec![callable],
            },
            selected_providers: PackagePolicySelectedProviders {
                package,
                target,
                plans: Vec::new(),
                families: Vec::new(),
                boundary_grants: Vec::new(),
                exports: Vec::new(),
            },
            terminal_permissions: PackagePolicyTerminalPermissions {
                package,
                target,
                services: Vec::new(),
            },
            representation: PackagePolicyRepresentation {
                package,
                target: policy::representation_target(target).unwrap(),
                declarations: Vec::new(),
                producer_availability: Vec::new(),
                selected_availability: Vec::new(),
                demands: Vec::new(),
            },
            native_bindings: Vec::new(),
            external_supplies: vec![supply],
            dangerous_capabilities: Vec::new(),
            slack_uses: Vec::new(),
            semantic_dependencies: Vec::new(),
            boundary_applications: PackagePolicyBoundaryApplications {
                demands: Vec::new(),
                realizations: Vec::new(),
            },
            service_audits: Vec::new(),
            restricted_build_requests: Vec::new(),
            component_assumptions: Vec::new(),
        };
        assert_eq!(baseline.validate_canonical_structure(), Ok(()));

        // Negative twin: dropping the matching `ExternalRealization` callable must fail validation.
        let mut missing_callable = baseline.clone();
        missing_callable.callables.callables.clear();
        assert!(missing_callable.validate_canonical_structure().is_err());

        // Negative twin: negative syscall number fails closed during projection.
        let mut bad_syscall = module.interfaces.external_providers[0].clone();
        bad_syscall.binding = ExternalBindingIdentity::Syscall { number: -1 };
        assert!(
            project_package_owned_external_provider(
                context,
                &[],
                &empty_identities,
                &empty_native,
                &bad_syscall,
                "build.omg::build",
            )
            .is_err()
        );
        let _ = MachineId::new(1);
    }

    #[test]
    fn toolchain_external_provider_projects_wasm_and_fixed_image_plans_and_refuses_unsealed() {
        let package = PackageKeyIdentity::from_digest([0x77; 32]).unwrap();
        let target = TargetProfile::Wasm32Wasi;
        let mut identities = TerminalIdentityTableBuilder::default();
        let (wasm_row, wasm_boundary) = make_minimal_external_row(
            &mut identities,
            None,
            Some(TerminalSealedNativeIntrinsic::Wasm(
                WasmOperation::MemoryGrow,
            )),
            None,
            None,
            ExternalBindingIdentity::CompilerIntrinsic,
        );
        let svc_ident = identities.intern("core/wasm.omg::WasmMem");
        let mut module = TerminalModule::declarations();
        module.identities = identities.build();
        module
            .interfaces
            .services
            .push(terminal_psi::ServiceDeclaration {
                id: ServiceId::new(1).unwrap(),
                identity: svc_ident,
                parents: Vec::new(),
            });
        module.interfaces.boundary_machines.push(wasm_boundary);
        module.interfaces.external_providers.push(wasm_row);

        let mut sources = source_compiler::representations::source_inputs::SourceMap::default();
        let _ = sources.add_checked_instance(
            "pkg/main.omg".into(),
            "public machine unused_anchor() {}",
            "pkg".into(),
            Some(package),
            SourceOrigin::User,
            SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Product,
        );
        let declarations =
            source_compiler::compile_product::PackageDeclarations::from_test_source_map(
                &sources,
                Vec::new(),
            );
        let reviewed_services = vec![services::ReviewedService {
            id: ServiceId::new(1).unwrap(),
            identity: PackageReviewServiceIdentity {
                declaration: PackageReviewNominalIdentity {
                    owner: PackageReviewNominalOwner::ToolchainSource(
                        PackageReviewToolchainSourceIdentity { digest: [0x11; 32] },
                    ),
                    path: "core/wasm.omg::WasmMem".into(),
                },
                application: None,
            },
        }];
        let build_identity = PackageReviewNominalIdentity {
            owner: PackageReviewNominalOwner::Package(package),
            path: "build.omg::build".into(),
        };
        let context = ProviderReviewContext {
            declarations: &declarations,
            files: &sources,
            module: &module,
            reviewed_services: &reviewed_services,
            build_identity: &build_identity,
            exact_toolchain_sources: &[],
            package,
            target,
        };
        let mut extra_plans = Vec::new();
        let mut covered = Vec::new();
        project_toolchain_external_provider(
            context,
            &module.interfaces.external_providers[0],
            &[],
            &mut extra_plans,
            &mut covered,
        )
        .unwrap();
        assert_eq!(covered, vec![BoundaryMachineId::new(1).unwrap()]);
        assert_eq!(extra_plans.len(), 1);
        assert!(extra_plans[0].realizing_package.is_none());
        let baseline = PackagePolicyBaseline {
            schema_version: review_evidence::encoding::PACKAGE_POLICY_BASELINE_VERSION,
            package,
            target,
            public_api: PackagePolicyPublicApi {
                traits: Vec::new(),
                conformances: Vec::new(),
                propositions: Vec::new(),
                consts: Vec::new(),
                data: Vec::new(),
                type_aliases: Vec::new(),
                mathematical_definitions: Vec::new(),
                domains: Vec::new(),
                operators: Vec::new(),
            },
            callables: PackagePolicyCallables {
                package,
                target,
                callables: Vec::new(),
            },
            selected_providers: PackagePolicySelectedProviders {
                package,
                target,
                plans: extra_plans,
                families: Vec::new(),
                boundary_grants: Vec::new(),
                exports: Vec::new(),
            },
            terminal_permissions: PackagePolicyTerminalPermissions {
                package,
                target,
                services: Vec::new(),
            },
            representation: PackagePolicyRepresentation {
                package,
                target: policy::representation_target(target).unwrap(),
                declarations: Vec::new(),
                producer_availability: Vec::new(),
                selected_availability: Vec::new(),
                demands: Vec::new(),
            },
            native_bindings: Vec::new(),
            external_supplies: Vec::new(),
            dangerous_capabilities: Vec::new(),
            slack_uses: Vec::new(),
            semantic_dependencies: Vec::new(),
            boundary_applications: PackagePolicyBoundaryApplications {
                demands: Vec::new(),
                realizations: Vec::new(),
            },
            service_audits: Vec::new(),
            restricted_build_requests: Vec::new(),
            component_assumptions: Vec::new(),
        };
        assert_eq!(baseline.validate_canonical_structure(), Ok(()));

        // Negative twin: unowned unsealed external provider fails closed.
        let mut unsealed = module.interfaces.external_providers[0].clone();
        unsealed.sealed_intrinsic = None;
        let mut refused_plans = Vec::new();
        let mut refused_covered = Vec::new();
        assert!(
            project_toolchain_external_provider(
                context,
                &unsealed,
                &[],
                &mut refused_plans,
                &mut refused_covered,
            )
            .is_err()
        );
    }
}
