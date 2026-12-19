// Replays boundary settlements, foreign-call bindings, and selected provider plans to verify that the artifact's `NativeProviderExecution` roster matches in canonical order.

use std::cell::OnceCell;

use image_emission::{ObjectBoundarySettlement, ObjectForeignCall};
use provider_admission::ProviderExecutionEvidence;

use super::{NativeProviderExecution, NativeSelectedProviderPlan};
use crate::physical::sole_terminal_operation;
use semantic_vocabulary::{BoundaryCompletion, BoundaryMachineId, CallingAbiIdentity};
use terminal_psi::find_boundary_machine;

pub(crate) enum SelectedPlanRequirementMatch<'a> {
    Absent,
    Unique(&'a NativeSelectedProviderPlan),
    Ambiguous,
}

enum ReportIdentityLookup {
    StrictlySorted,
    SortedEntries(Vec<(u64, usize)>),
}

pub(crate) struct SelectedProviderPlanIndex<'a> {
    plans: &'a [NativeSelectedProviderPlan],
    report_lookup: OnceCell<ReportIdentityLookup>, // Lazily built only when `plans.len() > 4` so small plans avoid allocation.
    requirement_entries: OnceCell<Vec<(&'a str, usize)>>, // Sorted deduplicated `(requirement, plan_index)` pairs for O(log n) uniqueness checks when `plans.len() > 2`.
}

impl<'a> SelectedProviderPlanIndex<'a> {
    pub(crate) fn new(plans: &'a [NativeSelectedProviderPlan]) -> Self {
        Self {
            plans,
            report_lookup: OnceCell::new(),
            requirement_entries: OnceCell::new(),
        }
    }

    fn report_lookup(&self) -> &ReportIdentityLookup {
        self.report_lookup.get_or_init(|| {
            if self
                .plans
                .windows(2)
                .all(|pair| pair[0].report_identity < pair[1].report_identity)
            {
                ReportIdentityLookup::StrictlySorted
            } else {
                let mut entries: Vec<(u64, usize)> = self
                    .plans
                    .iter()
                    .enumerate()
                    .map(|(plan_index, plan)| (plan.report_identity, plan_index))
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
                .find(|plan| plan.report_identity == report_identity);
        }
        match self.report_lookup() {
            ReportIdentityLookup::StrictlySorted => self
                .plans
                .binary_search_by_key(&report_identity, |plan| plan.report_identity)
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
                .any(|plan| plan.report_identity == report_identity && predicate(plan));
        }
        match self.report_lookup() {
            ReportIdentityLookup::StrictlySorted => self
                .plans
                .binary_search_by_key(&report_identity, |plan| plan.report_identity)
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

    pub(crate) fn find_unique_by_requirement(
        &self,
        requirement: &str,
    ) -> SelectedPlanRequirementMatch<'a> {
        if self.plans.len() <= 2 {
            let mut matched = None;
            for plan in self.plans {
                if plan
                    .requirement_identities()
                    .iter()
                    .any(|identity| identity == requirement)
                {
                    if matched.is_some() {
                        return SelectedPlanRequirementMatch::Ambiguous;
                    }
                    matched = Some(plan);
                }
            }
            return match matched {
                Some(plan) => SelectedPlanRequirementMatch::Unique(plan),
                None => SelectedPlanRequirementMatch::Absent,
            };
        }
        let entries = self.requirement_entries.get_or_init(|| {
            let total_requirements = self
                .plans
                .iter()
                .map(|plan| plan.requirement_identities().len())
                .sum();
            let mut flattened = Vec::with_capacity(total_requirements);
            for (plan_index, plan) in self.plans.iter().enumerate() {
                for identity in plan.requirement_identities() {
                    flattened.push((identity.as_str(), plan_index));
                }
            }
            flattened.sort_unstable();
            flattened.dedup();
            flattened
        });
        let start = entries.partition_point(|&(identity, _)| identity < requirement);
        let Some(&(matched_identity, plan_index)) = entries.get(start) else {
            return SelectedPlanRequirementMatch::Absent;
        };
        if matched_identity != requirement {
            return SelectedPlanRequirementMatch::Absent;
        }
        if entries
            .get(start + 1)
            .is_some_and(|&(next_identity, _)| next_identity == requirement)
        {
            return SelectedPlanRequirementMatch::Ambiguous;
        }
        SelectedPlanRequirementMatch::Unique(&self.plans[plan_index])
    }
}

enum BoundaryRowLookup {
    StrictlySorted,
    SortedEntries(Vec<(BoundaryMachineId, usize)>),
}

enum CallingAbiLookup {
    StrictlySorted,
    SortedIndices(Vec<usize>),
}

pub(crate) struct NativeForeignLookupIndex<'a> {
    retained: &'a native_binding_admission::RetainedNativeBindings,
    calling: &'a [calling_conventions::BoundaryCallingApplication],
    boundary_lookup: OnceCell<BoundaryRowLookup>, // Lazily built only when `retained.rows.len() > 4`.
    calling_lookup: OnceCell<CallingAbiLookup>,   // Lazily built only when `calling.len() > 4`.
}

impl<'a> NativeForeignLookupIndex<'a> {
    pub(crate) fn new(
        retained: &'a native_binding_admission::RetainedNativeBindings,
        calling: &'a [calling_conventions::BoundaryCallingApplication],
    ) -> Self {
        Self {
            retained,
            calling,
            boundary_lookup: OnceCell::new(),
            calling_lookup: OnceCell::new(),
        }
    }

    fn unique_retained_row(
        &self,
        boundary: BoundaryMachineId,
    ) -> Option<&'a native_binding_admission::RetainedNativeBinding> {
        let rows = &self.retained.rows;
        if rows.len() <= 4 {
            let mut matching = rows.iter().filter(|row| row.boundary == boundary);
            return matching.next().filter(|_| matching.next().is_none());
        }
        let lookup = self.boundary_lookup.get_or_init(|| {
            if rows
                .windows(2)
                .all(|pair| pair[0].boundary < pair[1].boundary)
            {
                BoundaryRowLookup::StrictlySorted
            } else {
                let mut entries: Vec<(BoundaryMachineId, usize)> = rows
                    .iter()
                    .enumerate()
                    .map(|(row_index, row)| (row.boundary, row_index))
                    .collect();
                entries.sort_unstable();
                BoundaryRowLookup::SortedEntries(entries)
            }
        });
        match lookup {
            BoundaryRowLookup::StrictlySorted => rows
                .binary_search_by_key(&boundary, |row| row.boundary)
                .ok()
                .map(|row_index| &rows[row_index]),
            BoundaryRowLookup::SortedEntries(entries) => {
                let start = entries.partition_point(|&(id, _)| id < boundary);
                let &(matched_id, row_index) = entries.get(start)?;
                if matched_id != boundary {
                    return None;
                }
                if entries
                    .get(start + 1)
                    .is_some_and(|&(next_id, _)| next_id == boundary)
                {
                    return None;
                }
                Some(&rows[row_index])
            }
        }
    }

    fn unique_calling_application(
        &self,
        abi: &CallingAbiIdentity,
    ) -> Option<&'a calling_conventions::BoundaryCallingApplication> {
        let calling = self.calling;
        if calling.len() <= 4 {
            let mut matching = calling.iter().filter(|application| &application.abi == abi);
            return matching.next().filter(|_| matching.next().is_none());
        }
        let lookup = self.calling_lookup.get_or_init(|| {
            if calling.windows(2).all(|pair| pair[0].abi < pair[1].abi) {
                CallingAbiLookup::StrictlySorted
            } else {
                let mut indices: Vec<usize> = (0..calling.len()).collect();
                indices.sort_unstable_by(|&left, &right| {
                    calling[left]
                        .abi
                        .cmp(&calling[right].abi)
                        .then_with(|| left.cmp(&right))
                });
                CallingAbiLookup::SortedIndices(indices)
            }
        });
        match lookup {
            CallingAbiLookup::StrictlySorted => calling
                .binary_search_by(|application| application.abi.cmp(abi))
                .ok()
                .map(|app_index| &calling[app_index]),
            CallingAbiLookup::SortedIndices(indices) => {
                let start = indices.partition_point(|&app_index| &calling[app_index].abi < abi);
                let &app_index = indices.get(start)?;
                if &calling[app_index].abi != abi {
                    return None;
                }
                if indices
                    .get(start + 1)
                    .is_some_and(|&next_index| &calling[next_index].abi == abi)
                {
                    return None;
                }
                Some(&calling[app_index])
            }
        }
    }
}

pub(super) fn replay_provider_executions(
    module: &terminal_psi::TerminalModule,
    boundary_settlements: &[ObjectBoundarySettlement],
    foreign_calls: &[ObjectForeignCall],
    selected_provider_plans: &[NativeSelectedProviderPlan],
    provider_executions: &[NativeProviderExecution],
    native_bindings: &native_binding_admission::RetainedNativeBindings,
    native_calling: &[calling_conventions::BoundaryCallingApplication],
) -> Result<(), ProviderExecutionReplayError> {
    let plan_index = SelectedProviderPlanIndex::new(selected_provider_plans);
    let native_index = NativeForeignLookupIndex::new(native_bindings, native_calling);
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
        let key = required_report_key_indexed(requirement, execution, &plan_index)?;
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
                    .filter_map(|block| {
                        if let terminal_psi::Terminator::ExternalCompletion {
                            edge,
                            boundary,
                            kind,
                            ..
                        } = &block.terminator
                            && *edge == owner
                        {
                            Some((*boundary, *kind))
                        } else {
                            None
                        }
                    });
                let (Some((boundary, kind)), None) = (completions.next(), completions.next())
                else {
                    return Err(ProviderExecutionReplayError::NonUniqueForeignOperation);
                };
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
                let SelectedPlanRequirementMatch::Unique(plan) =
                    plan_index.find_unique_by_requirement(requirement)
                else {
                    return Err(ProviderExecutionReplayError::Shared(
                        "compiler import has no unique selected primitive plan",
                    ));
                };
                rejoin_compiler_import(module, boundary, foreign, import, plan)
                    .map_err(ProviderExecutionReplayError::Shared)?;
                continue;
            }
            machine_code::ExternalExecutionRecord::Provider(provider) => provider,
            machine_code::ExternalExecutionRecord::NativeBinding(_) => {
                rejoin_native_foreign_execution_indexed(
                    module,
                    boundary_id,
                    foreign,
                    &native_index,
                )
                .map_err(ProviderExecutionReplayError::Shared)?;
                continue;
            }
        };
        let requirement = module
            .identities
            .text(boundary.identity)
            .unwrap_or_default();
        validate_foreign_provider_binding_indexed(
            requirement,
            foreign,
            &plan_index,
            &module.identities,
        )
        .map_err(ProviderExecutionReplayError::Shared)?;
        let key = required_report_key_indexed(requirement, execution, &plan_index)?;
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
                    report: plan.report_identity,
                    commitment: *plan.plan_digest.as_bytes(),
                }
                && plan.report_identity == execution.provider_plan_report_identity
                && plan
                    .requirement_identities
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

/// Rejoin an emitted native leaf with the evaluated Build receipt, complete
/// requirement schema and exact calling application retained by admission.
pub(crate) fn rejoin_native_foreign_execution_indexed(
    module: &terminal_psi::TerminalModule,
    boundary: semantic_vocabulary::BoundaryMachineId,
    foreign: &ObjectForeignCall,
    native_index: &NativeForeignLookupIndex<'_>,
) -> Result<target_vocabulary::NativeBindingExecution, &'static str> {
    let machine_code::ExternalExecutionRecord::NativeBinding(execution) =
        foreign.provider_execution
    else {
        return Err("native binding has provider execution custody");
    };
    let row = native_index
        .unique_retained_row(boundary)
        .ok_or("native call has no unique retained Build binding")?;
    let abi = module
        .calling_abi_identity(boundary)
        .map_err(|_| "native call has no exact declared ABI")?;
    let application = native_index
        .unique_calling_application(&abi)
        .ok_or("native call has no unique retained calling application")?;
    let checked = native_binding_admission::validate_native_binding_realization(
        row,
        native_index.retained,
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

fn required_report_key_indexed<'a>(
    requirement: &'a str,
    execution: machine_code::ProviderExecutionRecord,
    plan_index: &SelectedProviderPlanIndex<'a>,
) -> Result<ProviderExecutionReportKey<'a>, ProviderExecutionReplayError> {
    let selected_plan = plan_index
        .find_first_by_report_identity(execution.provider_plan_report_identity)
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
    use super::{SelectedPlanRequirementMatch, SelectedProviderPlanIndex};
    use crate::NativeSelectedProviderPlan;
    use crate::native_artifact::NativeSelectedProviderPlanDigest;

    fn sample_plan(
        report_identity: u64,
        digest_byte: u8,
        requirements: &[&str],
    ) -> NativeSelectedProviderPlan {
        NativeSelectedProviderPlan {
            report_identity,
            plan_digest: NativeSelectedProviderPlanDigest([digest_byte; 32]),
            requirement_identities: requirements.iter().map(|&req| req.to_owned()).collect(),
            external_requirement_applications: Vec::new(),
            identities: terminal_psi::TerminalIdentityTable::default(),
            closed_requirement_rows: Vec::new(),
        }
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
                .map(|plan| plan.plan_digest.as_bytes()[0]),
            Some(3)
        );
        assert!(sorted_index.find_first_by_report_identity(25).is_none());
        assert!(matches!(
            sorted_index.find_unique_by_requirement("req.c"),
            SelectedPlanRequirementMatch::Unique(plan) if plan.report_identity == 30
        ));
        assert!(matches!(
            sorted_index.find_unique_by_requirement("req.shared"),
            SelectedPlanRequirementMatch::Ambiguous
        ));
        assert!(matches!(
            sorted_index.find_unique_by_requirement("req.missing"),
            SelectedPlanRequirementMatch::Absent
        ));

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
                .map(|plan| plan.plan_digest.as_bytes()[0]),
            Some(2)
        );
        assert!(
            unsorted_index
                .any_plan_with_report_identity(20, |plan| { plan.plan_digest.as_bytes()[0] == 9 })
        );
        assert!(
            !unsorted_index
                .any_plan_with_report_identity(20, |plan| { plan.plan_digest.as_bytes()[0] == 7 })
        );
    }
}
