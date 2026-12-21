// Replays boundary settlements, foreign-call bindings, and selected provider plans to verify that the artifact's `NativeProviderExecution` roster matches in canonical order.

use std::cell::OnceCell;

use image_emission::{ObjectBoundarySettlement, ObjectForeignCall};
use provider_admission::ProviderExecutionEvidence;

use super::{NativeProviderExecution, NativeSelectedProviderPlan};

enum ReportIdentityLookup {
    StrictlySorted,
    SortedEntries(Vec<(u64, usize)>),
}

pub(crate) struct SelectedProviderPlanIndex<'a> {
    plans: &'a [NativeSelectedProviderPlan],
    report_lookup: OnceCell<ReportIdentityLookup>, // Lazily built only when `plans.len() > 4` so small plans avoid allocation.
}

impl<'a> SelectedProviderPlanIndex<'a> {
    pub(crate) fn new(plans: &'a [NativeSelectedProviderPlan]) -> Self {
        Self {
            plans,
            report_lookup: OnceCell::new(),
        }
    }

    fn report_lookup(&self) -> &ReportIdentityLookup {
        self.report_lookup.get_or_init(|| {
            if self
                .plans
                .windows(2)
                .all(|pair| pair[0].report_identity() < pair[1].report_identity())
            {
                ReportIdentityLookup::StrictlySorted
            } else {
                let mut entries: Vec<(u64, usize)> = self
                    .plans
                    .iter()
                    .enumerate()
                    .map(|(plan_index, plan)| (plan.report_identity(), plan_index))
                    .collect();
                entries.sort_unstable();
                ReportIdentityLookup::SortedEntries(entries)
            }
        })
    }

    pub(crate) fn find_first_by_report_identity(
        &self,
        report_identity: u64,
    ) -> Option<&'a NativeSelectedProviderPlan> {
        if self.plans.len() <= 4 {
            return self
                .plans
                .iter()
                .find(|plan| plan.report_identity() == report_identity);
        }
        match self.report_lookup() {
            ReportIdentityLookup::StrictlySorted => self
                .plans
                .binary_search_by_key(&report_identity, |plan| plan.report_identity())
                .ok()
                .map(|plan_index| &self.plans[plan_index]),
            ReportIdentityLookup::SortedEntries(entries) => {
                let start = entries.partition_point(|&(id, _)| id < report_identity);
                entries
                    .get(start)
                    .filter(|&&(id, _)| id == report_identity)
                    .map(|&(_, plan_index)| &self.plans[plan_index])
            }
        }
    }

    fn any_plan_with_report_identity(
        &self,
        report_identity: u64,
        predicate: impl Fn(&NativeSelectedProviderPlan) -> bool,
    ) -> bool {
        if self.plans.len() <= 4 {
            return self
                .plans
                .iter()
                .any(|plan| plan.report_identity() == report_identity && predicate(plan));
        }
        match self.report_lookup() {
            ReportIdentityLookup::StrictlySorted => self
                .plans
                .binary_search_by_key(&report_identity, |plan| plan.report_identity())
                .ok()
                .is_some_and(|plan_index| predicate(&self.plans[plan_index])),
            ReportIdentityLookup::SortedEntries(entries) => {
                let start = entries.partition_point(|&(id, _)| id < report_identity);
                entries[start..]
                    .iter()
                    .take_while(|&&(id, _)| id == report_identity)
                    .any(|&(_, plan_index)| predicate(&self.plans[plan_index]))
            }
        }
    }
}

pub(crate) fn admitted_provider_plan(
    coordinate: Option<(usize, [u8; 32])>,
    plans: &[NativeSelectedProviderPlan],
) -> Result<Option<&NativeSelectedProviderPlan>, &'static str> {
    let Some((index, digest)) = coordinate else {
        return Ok(None);
    };
    let plan = plans
        .get(index)
        .ok_or("admitted provider plan is absent from the archive")?;
    if plan.plan_digest() != crate::NativeSelectedProviderPlanDigest::from_digest(digest) {
        return Err("provider plan changed after boundary admission");
    }
    plan.validate_external_requirement_applications()?;
    Ok(Some(plan))
}

pub(super) fn replay_provider_executions(
    admission: &target_vocabulary::publication::EmissionAdmission,
    boundary_settlements: &[ObjectBoundarySettlement],
    foreign_calls: &[ObjectForeignCall],
    selected_provider_plans: &[NativeSelectedProviderPlan],
    provider_executions: &[NativeProviderExecution],
    native_bindings: &native_binding_admission::RetainedNativeBindings,
    native_calling: &[calling_conventions::BoundaryCallingApplication],
) -> Result<(), ProviderExecutionReplayError> {
    let plan_index = SelectedProviderPlanIndex::new(selected_provider_plans);
    let calls = admission
        .calls()
        .ok_or(ProviderExecutionReplayError::MissingForeignOperationOwner)?;
    if calls.plans != selected_provider_plans
        || calls.native_digest != native_bindings.identity_digest()
        || calls.calling != native_calling
    {
        return Err(ProviderExecutionReplayError::Shared(
            "native archive changed the admitted bindings or calling applications",
        ));
    }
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
        let supply = calls
            .supply(installed.settlement.boundary)
            .ok_or(ProviderExecutionReplayError::AbsentSettlementBoundary)?;
        let machine_code::BoundaryExecutionRecord::AdmittedProvider(execution) =
            installed.settlement.execution
        else {
            continue;
        };
        let requirement = supply.requirement.as_ref();
        let plan = admitted_provider_plan(supply.plan, &calls.plans)
            .map_err(ProviderExecutionReplayError::Shared)?;
        let key = required_report_key(requirement, execution, plan)?;
        push_unique_sorted_tracking(
            &mut required_executions,
            &mut required_strictly_increasing,
            key,
        );
    }
    for foreign in foreign_calls {
        let site = match foreign.owner {
            target_vocabulary::CallSiteOwner::Operation(owner) => {
                semantic_vocabulary::InvocationSite::Operation(owner)
            }
            target_vocabulary::CallSiteOwner::ExternalCompletion(owner) => {
                // External completions never return to the caller, so any returning-call custody
                // (scalar results, callbacks, or FP control save/restore) is invalid here.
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
                semantic_vocabulary::InvocationSite::ExternalCompletion(owner)
            }
            target_vocabulary::CallSiteOwner::InvokeNoNormal(_)
            | target_vocabulary::CallSiteOwner::CleanupAction { .. }
            | target_vocabulary::CallSiteOwner::Installation { .. } => {
                return Err(ProviderExecutionReplayError::MissingForeignOperationOwner);
            }
        };
        let call = calls
            .site(foreign.machine, site)
            .ok_or(ProviderExecutionReplayError::NonUniqueForeignOperation)?;
        let supply = calls
            .supply(call.boundary)
            .ok_or(ProviderExecutionReplayError::AbsentForeignBoundary)?;
        if call.completion != supply.completion {
            return Err(ProviderExecutionReplayError::Shared(
                "native external invocation changed its completion contract",
            ));
        }
        let plan = admitted_provider_plan(supply.plan, selected_provider_plans)
            .map_err(ProviderExecutionReplayError::Shared)?;
        check_foreign_supply(supply, plan, foreign)
            .map_err(ProviderExecutionReplayError::Shared)?;
        let machine_code::ExternalExecutionRecord::Provider(execution) = foreign.provider_execution
        else {
            continue;
        };
        let requirement = supply.requirement.as_ref();
        validate_foreign_provider_binding_indexed(
            requirement,
            foreign,
            &plan_index,
            &admission.entry_facts().identities,
        )
        .map_err(ProviderExecutionReplayError::Shared)?;
        let key = required_report_key(requirement, execution, plan)?;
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

/// A receiver checks the exact mechanism and calling plan issued by provider admission.
pub(crate) fn check_foreign_supply(
    supply: &target_vocabulary::foreign_calls::BoundarySupply,
    selected: Option<&NativeSelectedProviderPlan>,
    foreign: &ObjectForeignCall,
) -> Result<(), &'static str> {
    use machine_code::ExternalExecutionRecord as Record;
    use target_vocabulary::ExternalExecutionBinding as Binding;
    if supply.foreign.as_deref() != Some(&foreign.binding)
        || !foreign.binding.has_valid_entry_mechanism()
    {
        return Err("foreign mechanism or calling application changed after admission");
    }
    let execution = match foreign.provider_execution {
        Record::Provider(_) => return Ok(()),
        Record::FixedActivation(binding) => {
            if selected.is_some() || binding.boundary != supply.boundary {
                return Err("fixed activation changed its admitted supply");
            }
            Binding::FixedActivation(binding)
        }
        Record::CompilerImport(import) => {
            let plan = selected.ok_or("compiler import lost its selected primitive plan")?;
            if !matches!(&foreign.binding.mechanism,
                target_vocabulary::NormalizedForeignCallMechanism::CompilerImport { selected_plan, .. } if selected_plan == plan.plan_digest().as_bytes())
                || !matches!(
                    foreign.owner,
                    target_vocabulary::CallSiteOwner::ExternalCompletion(_)
                )
            {
                return Err("compiler import changed its primitive or calling plan");
            }
            Binding::CompilerImport(import)
        }
        Record::NativeBinding(execution) => {
            if supply.native != Some(execution)
                || selected.is_some()
                || !foreign.callback_addresses.is_empty()
                || (foreign.binding.system_call().is_some()
                    && (foreign.x86_floating_control.is_some()
                        || foreign.aarch64_floating_control.is_some()))
            {
                return Err("native call changed its execution, target or normalized calling plan");
            }
            Binding::NativeBinding(execution)
        }
    };
    if !foreign.binding.matches_execution(execution) {
        return Err("foreign execution differs from the admitted mechanism");
    }
    Ok(())
}

pub(crate) fn validate_foreign_provider_binding(
    requirement: &str,
    foreign: &ObjectForeignCall,
    selected_provider_plans: &[NativeSelectedProviderPlan],
    identities: &terminal_psi::TerminalIdentityTable,
) -> Result<(), &'static str> {
    validate_foreign_provider_binding_indexed(
        requirement,
        foreign,
        &SelectedProviderPlanIndex::new(selected_provider_plans),
        identities,
    )
}

fn validate_foreign_provider_binding_indexed(
    requirement: &str,
    foreign: &ObjectForeignCall,
    plan_index: &SelectedProviderPlanIndex<'_>,
    _identities: &terminal_psi::TerminalIdentityTable,
) -> Result<(), &'static str> {
    let machine_code::ExternalExecutionRecord::Provider(execution) = foreign.provider_execution
    else {
        return Err("native binding cannot supply provider execution reports");
    };
    if foreign.binding.native_binding_receipt().is_some() {
        return Err("provider execution cannot use native-binding backing");
    }
    let Some(selected_plan) =
        plan_index.find_first_by_report_identity(execution.provider_plan_report_identity)
    else {
        return Err("native external call names an unselected provider plan");
    };
    let binding_identities = selected_plan.identities();
    let selected_requirement = selected_plan.selected_requirement_identity(requirement);
    if foreign.binding.requirement_identity(binding_identities) != Some(selected_requirement)
        || !foreign.binding.has_valid_entry_mechanism()
    {
        return Err("native external call binding differs from its requirement");
    }
    if let Some(contribution) = foreign.binding.same_stack_contribution() {
        validate_foreign_stack_contribution_indexed(
            requirement,
            execution,
            binding_identities
                .text(contribution.requirement_identity())
                .unwrap_or_default(),
            contribution.provider_plan_report_identity(),
            contribution.provider_plan_commitment().as_bytes(),
            plan_index,
        )?;
    } else if let Some(kernel) = foreign.binding.system_call() {
        let matches_plan = |plan: &NativeSelectedProviderPlan| {
            kernel.execution
                == target_vocabulary::NormalizedForeignExecution::ProviderPlan {
                    report: plan.report_identity(),
                    commitment: *plan.plan_digest().as_bytes(),
                }
                && plan.report_identity() == execution.provider_plan_report_identity
                && plan
                    .requirement_identities()
                    .binary_search_by(|candidate| candidate.as_str().cmp(requirement))
                    .is_ok()
        };
        if !matches_plan(selected_plan)
            && !plan_index.any_plan_with_report_identity(
                execution.provider_plan_report_identity,
                matches_plan,
            )
        {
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

pub(super) enum ProviderExecutionReplayError {
    AbsentSettlementBoundary,
    MissingForeignOperationOwner,
    NonUniqueForeignOperation,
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
    plan: Option<&'a NativeSelectedProviderPlan>,
) -> Result<ProviderExecutionReportKey<'a>, ProviderExecutionReplayError> {
    let selected_plan = plan
        .filter(|selected| selected.report_identity() == execution.provider_plan_report_identity)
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
        if plan.report_identity() == 0
            || prior_plan.is_some_and(|prior| prior >= plan.report_identity())
        {
            return Err("native artifact selected provider plans are not canonical and unique");
        }
        prior_plan = Some(plan.report_identity());
        if plan.requirement_identities().is_empty()
            || plan
                .requirement_identities()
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
                plan.report_identity()
            })
        else {
            return Err("native artifact provider execution names an unselected plan");
        };
        let plan = &selected_provider_plans[plan_index];
        let requirement_id = execution.requirement_identity();
        let in_plan = plan
            .requirement_identities()
            .binary_search_by(|candidate| candidate.as_str().cmp(requirement_id))
            .ok()
            .is_some_and(|index| {
                plan.selected_requirement_identity(&plan.requirement_identities()[index])
                    == requirement_id
            })
            || plan
                .requirement_identities()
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

#[cfg(test)]
pub(super) fn validate_foreign_stack_contribution(
    requirement_identity: &str,
    execution: machine_code::ProviderExecutionRecord,
    contribution_requirement_identity: &str,
    contribution_provider_plan_report_identity: u64,
    contribution_provider_plan_commitment: [u8; 32],
    selected_provider_plans: &[NativeSelectedProviderPlan],
) -> Result<(), &'static str> {
    validate_foreign_stack_contribution_indexed(
        requirement_identity,
        execution,
        contribution_requirement_identity,
        contribution_provider_plan_report_identity,
        contribution_provider_plan_commitment,
        &SelectedProviderPlanIndex::new(selected_provider_plans),
    )
}

fn validate_foreign_stack_contribution_indexed(
    requirement_identity: &str,
    execution: machine_code::ProviderExecutionRecord,
    contribution_requirement_identity: &str,
    contribution_provider_plan_report_identity: u64,
    contribution_provider_plan_commitment: [u8; 32],
    plan_index: &SelectedProviderPlanIndex<'_>,
) -> Result<(), &'static str> {
    if contribution_provider_plan_report_identity != execution.provider_plan_report_identity {
        return Err(
            "native artifact foreign stack contribution disagrees with its semantic requirement or provider execution",
        );
    }
    let Some(selected_plan) =
        plan_index.find_first_by_report_identity(contribution_provider_plan_report_identity)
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

#[cfg(test)]
mod tests {
    use super::SelectedProviderPlanIndex;
    use crate::NativeSelectedProviderPlan;
    use crate::native_artifact::NativeSelectedProviderPlanDigest;

    fn sample_plan(
        report_identity: u64,
        digest_byte: u8,
        requirements: &[&str],
    ) -> NativeSelectedProviderPlan {
        NativeSelectedProviderPlan::new(
            report_identity,
            NativeSelectedProviderPlanDigest::from_digest([digest_byte; 32]),
            requirements
                .iter()
                .map(|&requirement| requirement.to_owned())
                .collect(),
        )
    }

    #[test]
    fn selected_provider_plan_index_handles_sorted_unsorted_and_duplicate_plans() {
        // Strictly sorted fast path (> 4 plans).
        let sorted_plans = vec![
            sample_plan(10, 1, &["req.a", "req.shared"]),
            sample_plan(20, 2, &["req.b"]),
            sample_plan(30, 3, &["req.c", "req.c"]),
            sample_plan(40, 4, &["req.d", "req.shared"]),
            sample_plan(50, 5, &["req.e"]),
        ];
        let sorted_index = SelectedProviderPlanIndex::new(&sorted_plans);
        assert_eq!(
            sorted_index
                .find_first_by_report_identity(30)
                .map(|plan| plan.plan_digest().as_bytes()[0]),
            Some(3)
        );
        assert!(sorted_index.find_first_by_report_identity(25).is_none());
        let mut coordinate = Some((2, [3; 32]));
        assert_eq!(
            super::admitted_provider_plan(coordinate, &sorted_plans).unwrap(),
            Some(&sorted_plans[2])
        );
        coordinate = Some((2, [4; 32]));
        assert!(super::admitted_provider_plan(coordinate, &sorted_plans).is_err());
        coordinate = Some((5, [3; 32]));
        assert!(super::admitted_provider_plan(coordinate, &sorted_plans).is_err());

        // Unsorted fallback with duplicate report_identity: preserves first-match order
        // while `any_plan_with_report_identity` still inspects later duplicates.
        let unsorted_plans = vec![
            sample_plan(50, 5, &["req.e"]),
            sample_plan(20, 2, &["req.b1"]),
            sample_plan(40, 4, &["req.d"]),
            sample_plan(20, 9, &["req.b2"]),
            sample_plan(10, 1, &["req.a"]),
        ];
        let unsorted_index = SelectedProviderPlanIndex::new(&unsorted_plans);
        assert_eq!(
            unsorted_index
                .find_first_by_report_identity(20)
                .map(|plan| plan.plan_digest().as_bytes()[0]),
            Some(2)
        );
        assert!(
            unsorted_index.any_plan_with_report_identity(20, |plan| {
                plan.plan_digest().as_bytes()[0] == 9
            })
        );
        assert!(
            !unsorted_index.any_plan_with_report_identity(20, |plan| {
                plan.plan_digest().as_bytes()[0] == 7
            })
        );
    }
}
