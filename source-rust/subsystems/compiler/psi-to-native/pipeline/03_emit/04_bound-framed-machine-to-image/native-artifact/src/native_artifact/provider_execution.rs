/*
We replay provider executions against canonical Terminal boundary declarations,
foreign-call bindings, and selected provider plans (`replay_provider_executions`).
We reconstruct required execution report keys from boundary settlements and
foreign calls, verify same-stack contributions and system-call bindings against
selected plan commitments, and confirm that the artifact's reported
`NativeProviderExecution` roster matches the required set in canonical order.
*/

use image_emission::{ObjectBoundarySettlement, ObjectForeignCall};
use provider_admission::ProviderExecutionEvidence;

use super::{NativeProviderExecution, NativeSelectedProviderPlan};
use crate::physical::sole_terminal_operation;
use semantic_vocabulary::BoundaryCompletion;
use terminal_psi::find_boundary_machine;

pub(super) fn replay_provider_executions(
    module: &terminal_psi::TerminalModule,
    boundary_settlements: &[ObjectBoundarySettlement],
    foreign_calls: &[ObjectForeignCall],
    selected_provider_plans: &[NativeSelectedProviderPlan],
    provider_executions: &[NativeProviderExecution],
    native_bindings: &native_binding_admission::RetainedNativeBindings,
    native_calling: &[calling_conventions::BoundaryCallingApplication],
) -> Result<(), ProviderExecutionReplayError> {
    let mut required_executions = Vec::new();
    let mut required_strictly_increasing = true;
    for installed in boundary_settlements {
        if matches!(
            installed.settlement.execution,
            machine_code::BoundaryExecutionRecord::NativeBinding(_)
        ) {
            return Err(ProviderExecutionReplayError::Shared(
                "native binding cannot replace builtin settlement custody",
            ));
        }
        let boundary = find_boundary_machine(
            &module.interfaces.boundary_machines,
            installed.settlement.boundary,
        )
        .ok_or(ProviderExecutionReplayError::AbsentSettlementBoundary)?;
        let machine_code::BoundaryExecutionRecord::AdmittedProvider(execution) =
            installed.settlement.execution
        else {
            continue;
        };
        let requirement = module
            .identities
            .text(boundary.identity)
            .unwrap_or_default();
        let key = required_report_key(requirement, execution, selected_provider_plans)?;
        push_unique_sorted_tracking(
            &mut required_executions,
            &mut required_strictly_increasing,
            key,
        );
    }
    for foreign in foreign_calls {
        let (boundary_id, completion) = match foreign.owner {
            target_vocabulary::CallSiteOwner::Operation(owner) => {
                let operation = sole_terminal_operation(module, foreign.machine, owner)
                    .ok_or(ProviderExecutionReplayError::NonUniqueForeignOperation)?;
                let terminal_psi::OperationKind::BoundaryCall { boundary, .. } = &operation.kind
                else {
                    return Err(ProviderExecutionReplayError::ForeignOperationIsNotBoundaryCall);
                };
                (*boundary, BoundaryCompletion::NormalReturn)
            }
            target_vocabulary::CallSiteOwner::ExternalCompletion(owner) => {
                let mut completions = module
                    .machine(foreign.machine)
                    .into_iter()
                    .flat_map(|machine| &machine.blocks)
                    .filter_map(|block| match &block.terminator {
                        terminal_psi::Terminator::ExternalCompletion {
                            edge,
                            boundary,
                            kind,
                            ..
                        } if *edge == owner => Some((*boundary, *kind)),
                        _ => None,
                    });
                let (Some((boundary, kind)), None) = (completions.next(), completions.next())
                else {
                    return Err(ProviderExecutionReplayError::NonUniqueForeignOperation);
                };
                if foreign.scalar_result.is_some()
                    || !foreign.callback_addresses.is_empty()
                    || foreign.x86_floating_control.is_some()
                    || foreign.aarch64_floating_control.is_some()
                    || foreign.binding.boundary_entry_plan.call.result.is_some()
                {
                    return Err(ProviderExecutionReplayError::Shared(
                        "native external completion retained returning-call custody",
                    ));
                }
                (boundary, BoundaryCompletion::External(kind))
            }
            target_vocabulary::CallSiteOwner::InvokeNoNormal(_)
            | target_vocabulary::CallSiteOwner::CleanupAction { .. }
            | target_vocabulary::CallSiteOwner::Installation { .. } => {
                return Err(ProviderExecutionReplayError::MissingForeignOperationOwner);
            }
        };
        let boundary = find_boundary_machine(&module.interfaces.boundary_machines, boundary_id)
            .ok_or(ProviderExecutionReplayError::AbsentForeignBoundary)?;
        if boundary.completion != completion {
            return Err(ProviderExecutionReplayError::Shared(
                "native external invocation changed its completion contract",
            ));
        }
        let execution = match foreign.provider_execution {
            machine_code::ExternalExecutionRecord::FixedActivation(binding) => {
                rejoin_fixed_activation(module, boundary, foreign, binding)
                    .map_err(ProviderExecutionReplayError::Shared)?;
                continue;
            }
            machine_code::ExternalExecutionRecord::CompilerImport(import) => {
                let requirement = module
                    .identities
                    .text(boundary.identity)
                    .ok_or(ProviderExecutionReplayError::AbsentForeignBoundary)?;
                let mut plans = selected_provider_plans.iter().filter(|plan| {
                    plan.requirement_identities()
                        .iter()
                        .any(|identity| identity == requirement)
                });
                let plan = plans.next().filter(|_| plans.next().is_none()).ok_or(
                    ProviderExecutionReplayError::Shared(
                        "compiler import has no unique selected primitive plan",
                    ),
                )?;
                rejoin_compiler_import(module, boundary, foreign, import, plan)
                    .map_err(ProviderExecutionReplayError::Shared)?;
                continue;
            }
            machine_code::ExternalExecutionRecord::Provider(provider) => provider,
            machine_code::ExternalExecutionRecord::NativeBinding(_) => {
                rejoin_native_foreign_execution(
                    module,
                    boundary_id,
                    foreign,
                    native_bindings,
                    native_calling,
                )
                .map_err(ProviderExecutionReplayError::Shared)?;
                continue;
            }
        };
        let requirement = module
            .identities
            .text(boundary.identity)
            .unwrap_or_default();
        validate_foreign_provider_binding(
            requirement,
            foreign,
            selected_provider_plans,
            &module.identities,
        )
        .map_err(ProviderExecutionReplayError::Shared)?;
        let key = required_report_key(requirement, execution, selected_provider_plans)?;
        push_unique_sorted_tracking(
            &mut required_executions,
            &mut required_strictly_increasing,
            key,
        );
    }
    if !required_strictly_increasing {
        required_executions.sort_unstable();
        required_executions.dedup();
    }
    validate_provider_execution_reports_borrowed(
        selected_provider_plans,
        provider_executions,
        &required_executions,
    )
    .map_err(ProviderExecutionReplayError::Shared)
}

fn push_unique_sorted_tracking<T: Ord>(
    values: &mut Vec<T>,
    strictly_increasing: &mut bool,
    key: T,
) {
    if let Some(last) = values.last() {
        match last.cmp(&key) {
            std::cmp::Ordering::Equal => return,
            std::cmp::Ordering::Greater => *strictly_increasing = false,
            std::cmp::Ordering::Less => {}
        }
    }
    values.push(key);
}

/// Recover the worker and reply from the source declaration that authorized this operation.
pub(crate) fn rejoin_fixed_activation(
    module: &terminal_psi::TerminalModule,
    declaration: &terminal_psi::BoundaryMachineDeclaration,
    foreign: &ObjectForeignCall,
    binding: target_vocabulary::FixedActivationBinding,
) -> Result<target_vocabulary::ExternalExecutionBinding, &'static str> {
    use target_vocabulary::FixedActivationAction as Action;
    use terminal_semantics::calls::owned_activation as activation;

    let call = foreign
        .binding
        .fixed_activation()
        .ok_or("fixed call has no activation mechanism")?;
    let execution = target_vocabulary::ExternalExecutionBinding::FixedActivation(binding);
    if call.binding() != binding
        || binding.boundary != declaration.id
        || !foreign.binding.matches_execution(execution)
        || declaration
            .declaration
            .as_ref()
            .map(|checked| checked.execution)
            != Some(terminal_psi::CheckedBoundaryExecution::OwnedActivation(
                binding.operation,
            ))
    {
        return Err("fixed call differs from its authenticated core declaration");
    }
    let selected = match call.action {
        Action::Prepare {
            storage, worker, ..
        } => {
            let entry = activation::prepare_shape(module, declaration)?.selected;
            if entry.storage != storage {
                return Err("activation prepare storage differs from its checked plan");
            }
            Some((worker, entry))
        }
        Action::Step { worker, .. } => {
            let preparation = activation::preparation_for(module, declaration)?;
            let entry = activation::step_shape(module, declaration, preparation)?.selected;
            if entry.storage != terminal_psi::TerminalActivationStorage::Fixed {
                return Err("step_fixed targets a non-Fixed activation plan");
            }
            Some((worker, entry))
        }
        Action::StepSplit { worker, .. } => {
            let preparation = activation::preparation_for(module, declaration)?;
            let entry = activation::step_shape(module, declaration, preparation)?.selected;
            if entry.storage != terminal_psi::TerminalActivationStorage::Split {
                return Err("step_split targets a non-Split activation plan");
            }
            Some((worker, entry))
        }
        Action::Park { reply_type, .. } => {
            if reply_type != activation::park_shape(module, declaration)?.reply {
                return Err("fixed park uses another reply type");
            }
            None
        }
        Action::Resume {
            worker, reply_type, ..
        } => {
            let preparation = activation::preparation_for(module, declaration)?;
            let shape = activation::resume_shape(module, declaration, preparation)?;
            if reply_type != shape.permit.reply {
                return Err("fixed resume uses another reply type");
            }
            Some((worker, shape.selected))
        }
        Action::ParkLease {
            mode,
            payload_type,
            reply_type,
            ..
        } => {
            let shape = activation::lease_park_shape(module, declaration)?;
            if mode != shape.mode.code() as u8
                || payload_type != shape.payload
                || reply_type != shape.reply
            {
                return Err("fixed lease park differs from its checked lease or reply type");
            }
            None
        }
        Action::OpenLease {
            worker,
            mode,
            payload_type,
            reply_type,
            ..
        } => {
            let preparation = activation::preparation_for(module, declaration)?;
            let shape = activation::open_lease_shape(module, declaration, preparation)?;
            if mode != shape.mode.code() as u8
                || payload_type != shape.payload
                || reply_type != shape.reply
            {
                return Err("fixed open_lease differs from its checked lease or reply type");
            }
            Some((worker, shape.selected))
        }
        Action::LeaseGet {
            worker,
            mutable_access,
        } => {
            let preparation = activation::preparation_for(module, declaration)?;
            let shape = activation::lease_get_shape(module, declaration, preparation)?;
            if mutable_access != shape.mutable_access {
                return Err("fixed lease get differs from its checked access mode");
            }
            Some((worker, shape.selected))
        }
        Action::ResumeLease {
            worker,
            mode,
            payload_type,
            reply_type,
            ..
        } => {
            let preparation = activation::preparation_for(module, declaration)?;
            let shape = activation::resume_lease_shape(module, declaration, preparation)?;
            if mode != shape.mode.code() as u8
                || payload_type != shape.payload
                || reply_type != shape.reply
            {
                return Err("fixed resume_lease differs from its checked lease or reply type");
            }
            Some((worker, shape.selected))
        }
    };
    if selected.is_some_and(|(worker, entry)| entry.entry_machine != worker) {
        return Err("fixed call differs from the worker selected by its preparation");
    }
    Ok(execution)
}

pub(crate) fn rejoin_compiler_import(
    module: &terminal_psi::TerminalModule,
    declaration: &terminal_psi::BoundaryMachineDeclaration,
    foreign: &ObjectForeignCall,
    import: target_vocabulary::CompilerImport,
    selected: &NativeSelectedProviderPlan,
) -> Result<target_vocabulary::ExternalExecutionBinding, &'static str> {
    let execution = target_vocabulary::ExternalExecutionBinding::CompilerImport(import);
    let requirement = module
        .identities
        .text(declaration.identity)
        .ok_or("compiler import lost its declaration")?;
    if !matches!(&foreign.binding.mechanism,
            target_vocabulary::NormalizedForeignCallMechanism::CompilerImport { selected_plan, .. } if selected_plan == selected.plan_digest().as_bytes())
        || !selected
            .requirement_identities()
            .iter()
            .any(|identity| identity == requirement)
        || !foreign.binding.matches_execution(execution)
        || foreign.binding.requirement_identity(&module.identities) != Some(requirement)
        || !matches!(
            foreign.owner,
            target_vocabulary::CallSiteOwner::ExternalCompletion(_)
        )
        || terminal_semantics::closed_conformances::hosted_primitive_requirement(
            module,
            declaration,
        )?
        .is_none()
    {
        return Err("compiler import changed its primitive or calling plan");
    }
    Ok(execution)
}

pub(crate) fn validate_foreign_provider_binding(
    requirement: &str,
    foreign: &ObjectForeignCall,
    selected_provider_plans: &[NativeSelectedProviderPlan],
    _identities: &terminal_psi::TerminalIdentityTable,
) -> Result<(), &'static str> {
    let machine_code::ExternalExecutionRecord::Provider(execution) = foreign.provider_execution
    else {
        return Err("native binding cannot supply provider execution reports");
    };
    if foreign.binding.native_binding_receipt().is_some() {
        return Err("provider execution cannot use native-binding backing");
    }
    let selected_plan = selected_provider_plans
        .iter()
        .find(|plan| plan.report_identity == execution.provider_plan_report_identity)
        .ok_or("native external call names an unselected provider plan")?;
    let binding_identities = selected_plan.identities();
    let selected_requirement = selected_plan.selected_requirement_identity(requirement);
    if foreign.binding.requirement_identity(binding_identities) != Some(selected_requirement)
        || !foreign.binding.has_valid_entry_mechanism()
    {
        return Err("native external call binding differs from its requirement");
    }
    if let Some(contribution) = foreign.binding.same_stack_contribution() {
        validate_foreign_stack_contribution(
            requirement,
            execution,
            binding_identities
                .text(contribution.requirement_identity())
                .unwrap_or_default(),
            contribution.provider_plan_report_identity(),
            contribution.provider_plan_commitment().as_bytes(),
            selected_provider_plans,
        )?;
    } else if let Some(kernel) = foreign.binding.system_call() {
        let matches_plan = |plan: &NativeSelectedProviderPlan| {
            kernel.execution
                == target_vocabulary::NormalizedForeignExecution::ProviderPlan {
                    report: plan.report_identity,
                    commitment: *plan.plan_digest.as_bytes(),
                }
                && plan.report_identity == execution.provider_plan_report_identity
                && plan
                    .requirement_identities
                    .binary_search_by(|candidate| candidate.as_str().cmp(requirement))
                    .is_ok()
        };
        if !matches_plan(selected_plan) && !selected_provider_plans.iter().any(matches_plan) {
            return Err("native kernel entry differs from its selected provider commitment");
        }
        if foreign.x86_floating_control.is_some()
            || foreign.aarch64_floating_control.is_some()
            || !foreign.callback_addresses.is_empty()
        {
            return Err("native kernel entry carries user-space callback or control custody");
        }
    }
    Ok(())
}

/// Rejoin an emitted native leaf with the evaluated Build receipt, complete
/// requirement schema and exact calling application retained by admission.
pub(crate) fn rejoin_native_foreign_execution(
    module: &terminal_psi::TerminalModule,
    boundary: semantic_vocabulary::BoundaryMachineId,
    foreign: &ObjectForeignCall,
    retained: &native_binding_admission::RetainedNativeBindings,
    calling: &[calling_conventions::BoundaryCallingApplication],
) -> Result<target_vocabulary::NativeBindingExecution, &'static str> {
    let machine_code::ExternalExecutionRecord::NativeBinding(execution) =
        foreign.provider_execution
    else {
        return Err("native binding has provider execution custody");
    };
    let mut rows = retained.rows.iter().filter(|row| row.boundary == boundary);
    let row = rows
        .next()
        .filter(|_| rows.next().is_none())
        .ok_or("native call has no unique retained Build binding")?;
    let abi = module
        .calling_abi_identity(boundary)
        .map_err(|_| "native call has no exact declared ABI")?;
    let mut applications = calling.iter().filter(|application| application.abi == abi);
    let application = applications
        .next()
        .filter(|_| applications.next().is_none())
        .ok_or("native call has no unique retained calling application")?;
    let checked = native_binding_admission::validate_native_binding_realization(
        row,
        retained,
        module,
        row.binding.target(),
        application,
        &foreign.binding,
    )
    .map_err(
        |_| "native call changed its evaluated receipt, complete schema or calling application",
    )?;
    if checked != execution
        || application.plan.plan() != &foreign.binding.boundary_entry_plan
        || foreign.binding.native_target() != Some(row.binding.target().native_target())
        || !foreign.binding.has_valid_entry_mechanism()
        || !foreign.binding.matches_execution(
            target_vocabulary::ExternalExecutionBinding::NativeBinding(execution),
        )
    {
        return Err("native call changed its execution, target or normalized calling plan");
    }
    if foreign.binding.system_call().is_some()
        && (foreign.x86_floating_control.is_some() || foreign.aarch64_floating_control.is_some())
    {
        return Err("native syscall carries user-space control custody");
    }
    if !foreign.callback_addresses.is_empty() {
        return Err("native Build binding has no admitted callback custody");
    }
    Ok(execution)
}

pub(super) enum ProviderExecutionReplayError {
    AbsentSettlementBoundary,
    MissingForeignOperationOwner,
    NonUniqueForeignOperation,
    ForeignOperationIsNotBoundaryCall,
    AbsentForeignBoundary,
    Shared(&'static str),
}

impl ProviderExecutionReplayError {
    pub(super) fn direct_message(self) -> &'static str {
        match self {
            Self::AbsentSettlementBoundary => {
                "native artifact image settlement names an absent boundary requirement"
            }
            Self::MissingForeignOperationOwner => {
                "native artifact foreign provider execution has no semantic operation owner"
            }
            Self::NonUniqueForeignOperation => {
                "native artifact foreign provider execution does not rejoin one semantic operation"
            }
            Self::ForeignOperationIsNotBoundaryCall => {
                "native artifact foreign provider execution owner is not a boundary call"
            }
            Self::AbsentForeignBoundary => {
                "native artifact foreign provider execution names an absent boundary"
            }
            Self::Shared(message) => message,
        }
    }
    pub(super) fn dynamic_message(self) -> &'static str {
        match self {
            Self::AbsentSettlementBoundary => {
                "dynamic native artifact settlement names an absent boundary requirement"
            }
            Self::MissingForeignOperationOwner => {
                "dynamic native artifact foreign provider execution has no semantic operation owner"
            }
            Self::NonUniqueForeignOperation => {
                "dynamic native artifact foreign execution does not rejoin one semantic operation"
            }
            Self::ForeignOperationIsNotBoundaryCall => {
                "dynamic native artifact foreign execution owner is not a boundary call"
            }
            Self::AbsentForeignBoundary => {
                "dynamic native artifact foreign execution names an absent boundary"
            }
            Self::Shared(message) => message,
        }
    }
}

type ProviderExecutionReportKey<'a> = (&'a str, u64, u64, u64, u64, u64);

fn required_report_key<'a>(
    requirement: &'a str,
    execution: machine_code::ProviderExecutionRecord,
    selected_provider_plans: &'a [NativeSelectedProviderPlan],
) -> Result<ProviderExecutionReportKey<'a>, ProviderExecutionReplayError> {
    let selected_plan = selected_provider_plans
        .iter()
        .find(|plan| plan.report_identity() == execution.provider_plan_report_identity)
        .ok_or(ProviderExecutionReplayError::Shared(
            "native execution names an unselected provider plan",
        ))?;
    Ok((
        selected_plan.selected_requirement_identity(requirement),
        execution.provider_plan_report_identity,
        execution.provider_execution_report_identity,
        execution.provider_execution_report_fingerprint,
        execution.normalized_root_report_identity,
        execution.boundary_contract_report_fingerprint,
    ))
}

#[cfg(test)]
pub(super) fn validate_provider_execution_reports(
    selected_provider_plans: &[NativeSelectedProviderPlan],
    provider_executions: &[NativeProviderExecution],
    required_executions: &[(String, u64, u64, u64, u64, u64)],
) -> Result<(), &'static str> {
    validate_provider_execution_reports_borrowed(
        selected_provider_plans,
        provider_executions,
        required_executions,
    )
}

fn validate_provider_execution_reports_borrowed<S: AsRef<str>>(
    selected_provider_plans: &[NativeSelectedProviderPlan],
    provider_executions: &[NativeProviderExecution],
    required_executions: &[(S, u64, u64, u64, u64, u64)],
) -> Result<(), &'static str> {
    let mut prior_plan = None;
    for plan in selected_provider_plans {
        plan.validate_external_requirement_applications()?;
        if plan.report_identity == 0
            || prior_plan.is_some_and(|prior| prior >= plan.report_identity)
        {
            return Err("native artifact selected provider plans are not canonical and unique");
        }
        prior_plan = Some(plan.report_identity);
        if plan.requirement_identities.is_empty()
            || plan
                .requirement_identities
                .windows(2)
                .any(|pair| pair[0] >= pair[1])
        {
            return Err(
                "native artifact selected provider requirements are not canonical and unique",
            );
        }
    }

    let mut prior_execution: Option<(&str, u64, u64)> = None;
    for execution in provider_executions {
        let key = (
            execution.requirement_identity(),
            execution.provider_plan_report_identity(),
            execution.provider_execution_report_identity(),
        );
        if let Some(prior) = prior_execution {
            if prior >= key {
                return Err("native artifact provider executions are not in canonical order");
            }
            if prior.0 == key.0 {
                return Err("native artifact contains duplicate provider requirement executions");
            }
        }
        prior_execution = Some(key);
        let Ok(plan_index) = selected_provider_plans
            .binary_search_by_key(&execution.provider_plan_report_identity(), |plan| {
                plan.report_identity
            })
        else {
            return Err("native artifact provider execution names an unselected plan");
        };
        let plan = &selected_provider_plans[plan_index];
        let requirement_id = execution.requirement_identity();
        let in_plan = plan
            .requirement_identities
            .binary_search_by(|candidate| candidate.as_str().cmp(requirement_id))
            .ok()
            .is_some_and(|index| {
                plan.selected_requirement_identity(&plan.requirement_identities[index])
                    == requirement_id
            })
            || plan
                .requirement_identities
                .iter()
                .any(|identity| plan.selected_requirement_identity(identity) == requirement_id);
        if !in_plan {
            return Err("native artifact provider execution is absent from its selected plan");
        }
    }
    if provider_executions.len() != required_executions.len()
        || provider_executions.iter().zip(required_executions).any(
            |(execution, (requirement, plan_id, exec_id, exec_fp, root_id, contract_fp))| {
                execution.requirement_identity() != requirement.as_ref()
                    || execution.provider_plan_report_identity() != *plan_id
                    || execution.provider_execution_report_identity() != *exec_id
                    || execution.provider_execution_report_fingerprint() != *exec_fp
                    || execution.normalized_root_report_identity() != *root_id
                    || execution.boundary_contract_report_fingerprint() != *contract_fp
            },
        )
    {
        return Err("native artifact provider execution reports disagree with its image");
    }
    Ok(())
}

pub(super) fn validate_foreign_stack_contribution(
    requirement_identity: &str,
    execution: machine_code::ProviderExecutionRecord,
    contribution_requirement_identity: &str,
    contribution_provider_plan_report_identity: u64,
    contribution_provider_plan_commitment: [u8; 32],
    selected_provider_plans: &[NativeSelectedProviderPlan],
) -> Result<(), &'static str> {
    if contribution_provider_plan_report_identity != execution.provider_plan_report_identity {
        return Err(
            "native artifact foreign stack contribution disagrees with its semantic requirement or provider execution",
        );
    }
    let Some(selected_plan) = selected_provider_plans
        .iter()
        .find(|plan| plan.report_identity() == contribution_provider_plan_report_identity)
    else {
        return Err("native artifact foreign stack contribution names an unselected provider plan");
    };
    if contribution_requirement_identity
        != selected_plan.selected_requirement_identity(requirement_identity)
    {
        return Err(
            "native artifact foreign stack contribution changed its exact selected requirement",
        );
    }
    if contribution_provider_plan_commitment != *selected_plan.plan_digest().as_bytes() {
        return Err(
            "native artifact foreign stack contribution disagrees with the exact selected provider plan",
        );
    }
    Ok(())
}
