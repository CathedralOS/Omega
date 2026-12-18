// Source-selected import and syscall demand to exact terminal mechanism
// custody. The Darwin clock policy also requires the selected service declaration.
//
// `prepare_source_evaluated_bindings` already settled one execution per
// demanded import and syscall from these selected plans, and provider
// settlement extracted the external rows from the same plans, so
// `derive_source_evaluated_mechanisms` does not rejoin settlement coverage or
// re-compare targets, locators, and syscall numbers. Each leaf must still
// resolve to one selected row, one Terminal boundary, and (for an import or
// table binding) one external implementation contract to derive its
// `TerminalMechanismIdentity` and optional Darwin clock review.

use crate::AdmittedTerminalMechanism;
use crate::NativeCallbackArgumentProposal;
use crate::terminal_authority_policy::TerminalAuthorityPolicyRow;
use build_providers::plans::{ProviderBinding, ProviderPlan, ProviderPlanRow};
use diagnostics::Diagnostic;
use semantic_vocabulary::BoundaryMachineId;

// The saved native choice must still name the declaration used to form this
// ABI. Ordinary calls and direct imports are checked separately.
fn require_exact_native_declaration_abi(
    plan: &ProviderPlan,
    row: &ProviderPlanRow,
    abi: &semantic_vocabulary::CallingAbiIdentity,
) -> Result<(), &'static str> {
    if let Some(signature) = row.calling_signature {
        if signature != abi.id() {
            return Err("signature");
        }
        if plan.identities.text(row.declared_requirement_identity) != abi.requirement_identity {
            return Err("declared method");
        }
    }
    Ok(())
}

#[derive(Default)]
struct UnanimousCallbackSummary<'input> {
    first: Option<&'input NativeCallbackArgumentProposal>,
    count: usize,
    unanimous: bool,
}

impl<'input> UnanimousCallbackSummary<'input> {
    fn record(&mut self, callback: &'input NativeCallbackArgumentProposal) {
        match self.first {
            None => {
                self.first = Some(callback);
                self.count = 1;
                self.unanimous = true;
            }
            Some(first) => {
                self.count += 1;
                if self.unanimous
                    && (callback.registrar_boundary_entry_plan
                        != first.registrar_boundary_entry_plan
                        || callback.registrar_context != first.registrar_context)
                {
                    self.unanimous = false;
                }
            }
        }
    }
}

enum BoundaryIdentityIndex<'input, T> {
    Direct {
        rows: &'input [T],
        identities: &'input terminal_psi::TerminalIdentityTable,
        id_of: fn(&T) -> BoundaryMachineId,
        identity_of: fn(&T) -> terminal_psi::TerminalIdentityIndex,
    },
    Sorted(Vec<(BoundaryMachineId, &'input str)>),
}

impl<'input, T> BoundaryIdentityIndex<'input, T> {
    fn build(
        boundaries: &'input [T],
        identities: &'input terminal_psi::TerminalIdentityTable,
        id_of: fn(&T) -> BoundaryMachineId,
        identity_of: fn(&T) -> terminal_psi::TerminalIdentityIndex,
    ) -> Result<Self, Vec<Diagnostic>> {
        let mut prev_id: Option<BoundaryMachineId> = None;
        let mut strictly_sorted = true;
        for boundary in boundaries {
            if identities.text(identity_of(boundary)).is_none() {
                return Err(vec![
                    Diagnostic::error(
                        "external-binding boundary lost its exact requirement identity",
                    )
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid),
                ]);
            }
            let id = id_of(boundary);
            if let Some(prev) = prev_id
                && prev >= id
            {
                strictly_sorted = false;
            }
            prev_id = Some(id);
        }
        if strictly_sorted {
            return Ok(Self::Direct {
                rows: boundaries,
                identities,
                id_of,
                identity_of,
            });
        }
        let mut rows: Vec<(BoundaryMachineId, &'input str)> = Vec::with_capacity(boundaries.len());
        for boundary in boundaries {
            let requirement = identities
                .text(identity_of(boundary))
                .expect("all boundary identities validated above");
            rows.push((id_of(boundary), requirement));
        }
        rows.sort_unstable_by_key(|(id, _)| *id);
        if rows.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err(vec![
                Diagnostic::error("external-binding plan repeats a boundary declaration identity")
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid),
            ]);
        }
        Ok(Self::Sorted(rows))
    }

    fn get(&self, boundary: BoundaryMachineId) -> Option<&'input str> {
        match self {
            Self::Direct {
                rows,
                identities,
                id_of,
                identity_of,
            } => rows
                .binary_search_by_key(&boundary, id_of)
                .ok()
                .and_then(|index| identities.text(identity_of(&rows[index]))),
            Self::Sorted(rows) => rows
                .binary_search_by_key(&boundary, |(id, _)| *id)
                .ok()
                .map(|index| rows[index].1),
        }
    }
}

struct ImportCoverageRows<'input> {
    boundary: BoundaryMachineId,
    requirement: &'input str,
    selected_count: usize,
    selected_external: Option<(&'input ProviderPlan, &'input ProviderPlanRow)>,
    selected_external_fingerprint: u64,
    native_binding: Option<&'input native_binding_admission::RetainedNativeBinding>,
    native_binding_count: usize,
    external: Option<&'input calling_conventions::ExternalBindingRow>,
    external_count: usize,
    callbacks: UnanimousCallbackSummary<'input>,
}

pub(super) fn derive_source_evaluated_mechanisms(
    input: &crate::AdmissionSource<'_>,
    selected_plans: &build_providers::selections::SelectedProviderPlanFacts,
    native_bindings: &native_binding_admission::RetainedNativeBindings,
    installed_calling: &[calling_conventions::BoundaryCallingApplication],
    external_binding_rows: &[calling_conventions::ExternalBindingRow],
    native_callbacks: &[crate::NativeCallbackArgumentProposal],
) -> Result<
    (
        Vec<AdmittedTerminalMechanism>,
        Vec<TerminalAuthorityPolicyRow>,
    ),
    Vec<Diagnostic>,
> {
    let plan = input.plan();
    let demanded = join_import_coverage_rows(
        input,
        plan,
        selected_plans,
        native_bindings,
        installed_calling,
        external_binding_rows,
        native_callbacks,
    )?;
    let mut admitted_mechanisms = Vec::new();
    let mut cohort_rows: Vec<TerminalAuthorityPolicyRow> = Vec::new();
    for rows in demanded {
        let requirement = rows.requirement;
        let Some((provider_plan, row)) = rows.selected_external else {
            continue;
        };
        let abi = input
            .selected_calling_abi_identity(rows.boundary)
            .map_err(|reason| {
                vec![
                    Diagnostic::error(format!(
                        "source import settlement for `{requirement}` at {:?}: {reason}",
                        rows.boundary
                    ))
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid),
                ]
            })?;
        require_exact_native_declaration_abi(provider_plan, row, &abi).map_err(|reason| {
            vec![Diagnostic::error(format!(
                "source import settlement for `{requirement}` substituted its exact declaration ABI ({reason})"
            )).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid)]
        })?;
        if rows.selected_count > 1 {
            return Err(
                vec![Diagnostic::error(format!(
                "demanded external binding `{requirement}` resolves to {} selected provider rows",
                rows.selected_count,
            )).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid)],
            );
        }
        let mechanism = match &row.binding {
            ProviderBinding::Syscall { number } => {
                let target_profile =
                    target::TargetProfile::from_canonical_target_name(&provider_plan.target)
                        .map_err(|diagnostic| vec![diagnostic])?;
                crate::terminal_authority_policy::conservative_syscall_terminal_mechanism(
                    target_profile,
                    *number,
                    plan,
                    rows.boundary,
                    input.closed_module(),
                )
                .map_err(|error| {
                    vec![Diagnostic::error(format!(
                        "demanded syscall `{requirement}` has no exact checked argument contract: {error}"
                    )).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid)]
                })?
            }
            ProviderBinding::Import { evaluated } => {
                let Some(external) = rows.external.filter(|_| rows.external_count == 1) else {
                    return Err(vec![Diagnostic::error(format!(
                        "demanded normalized import `{requirement}` resolves to {} retained external implementation contracts",
                        rows.external_count,
                    )).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid)]);
                };
                let boundary_entry_plan =
                    super::external_calling_application(external, provider_plan, &abi)?
                        .plan
                        .plan();
                match rows.callbacks.first {
                    None => crate::normalized_foreign_terminal_mechanism(
                        evaluated.locator(),
                        boundary_entry_plan,
                        None,
                    ),
                    Some(first)
                        if rows.callbacks.unanimous
                            && first.registrar_boundary_entry_plan == *boundary_entry_plan =>
                    {
                        crate::normalized_foreign_terminal_mechanism(
                            evaluated.locator(),
                            boundary_entry_plan,
                            Some(&first.registrar_context),
                        )
                    }
                    Some(_) => Err(format!(
                        "retained implementation contract rejoins {} exact native callbacks with no unique matching registrar plan",
                        rows.callbacks.count,
                    )),
                }
                .map_err(|error| {
                    vec![Diagnostic::error(format!(
                        "demanded normalized import `{requirement}` has an invalid admitted implementation contract: {error}"
                    )).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid)]
                })?
            }
            _ => continue,
        };
        let cohort_row = selected_darwin_clock_row(provider_plan, row, mechanism);
        if let Some(row) = cohort_row.filter(|row| !cohort_rows.contains(row)) {
            cohort_rows.push(row);
        }
        admitted_mechanisms.push(AdmittedTerminalMechanism {
            boundary: rows.boundary,
            mechanism,
        });
    }
    if admitted_mechanisms.len() > 1 && !admitted_mechanisms.is_sorted_by_key(|row| row.boundary) {
        admitted_mechanisms.sort_unstable_by_key(|row| row.boundary);
    }
    Ok((admitted_mechanisms, cohort_rows))
}

fn selected_darwin_clock_row(
    provider_plan: &ProviderPlan,
    row: &ProviderPlanRow,
    mechanism: terminal_authority_receipts::TerminalMechanismIdentity,
) -> Option<TerminalAuthorityPolicyRow> {
    let requirement = provider_plan
        .identities
        .text(row.declared_requirement_identity);
    let mut methods = provider_plan
        .schema
        .declaration
        .methods
        .iter()
        .filter(|method| {
            provider_plan
                .schema
                .identity_text(method.requirement_identity)
                == requirement
        });
    let method = methods.next()?;
    if methods.next().is_some() {
        return None;
    }
    crate::terminal_authority_policy::darwin_clock_mechanism_row(
        mechanism,
        &provider_plan.schema,
        method,
    )
}

fn join_import_coverage_rows<'input>(
    input: &crate::AdmissionSource<'_>,
    plan: &'input abstract_operations::AbstractOperationPlan,
    selected_plans: &'input build_providers::selections::SelectedProviderPlanFacts,
    native_bindings: &'input native_binding_admission::RetainedNativeBindings,
    installed_calling: &'input [calling_conventions::BoundaryCallingApplication],
    external_binding_rows: &'input [calling_conventions::ExternalBindingRow],
    native_callbacks: &'input [NativeCallbackArgumentProposal],
) -> Result<Vec<ImportCoverageRows<'input>>, Vec<Diagnostic>> {
    let boundary_identities = BoundaryIdentityIndex::build(
        &plan.boundary_machines,
        &plan.identities,
        |row| row.id,
        |row| row.identity,
    )?;
    let mut demanded: Vec<ImportCoverageRows<'input>> = Vec::new();
    let mut seen_boundaries = arena::IdSet::default();
    let mut callback_boundaries: Vec<(
        (
            semantic_vocabulary::MachineId,
            semantic_vocabulary::OperationId,
        ),
        Option<(usize, semantic_vocabulary::BoundaryMachineId)>,
    )> = native_callbacks
        .iter()
        .map(|callback| {
            (
                (callback.registrar_machine, callback.terminal_operation),
                None,
            )
        })
        .collect();
    if callback_boundaries.len() > 1 {
        if !callback_boundaries.is_sorted_by_key(|(key, _)| *key) {
            callback_boundaries.sort_unstable_by_key(|(key, _)| *key);
        }
        callback_boundaries.dedup_by_key(|(key, _)| *key);
    }
    for (machine, operation) in plan.functions.iter().flat_map(|function| {
        function
            .operations()
            .map(move |operation| (function.machine, operation))
    }) {
        let (boundary, site) = match operation {
            abstract_operations::AbstractOperation::BoundaryCall {
                boundary,
                psi_operation,
                ..
            } => (
                boundary,
                semantic_vocabulary::InvocationSite::Operation(*psi_operation),
            ),
            abstract_operations::AbstractOperation::ExternalCompletion {
                boundary,
                psi_edge,
                ..
            } => (
                boundary,
                semantic_vocabulary::InvocationSite::ExternalCompletion(*psi_edge),
            ),
            _ => continue,
        };
        if seen_boundaries.insert(*boundary) {
            let Some(requirement) = boundary_identities.get(*boundary) else {
                return Err(vec![
                    Diagnostic::error(format!(
                        "external-binding demand cites absent boundary {boundary:?}"
                    ))
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid),
                ]);
            };
            demanded.push(ImportCoverageRows {
                boundary: *boundary,
                requirement,
                selected_count: 0,
                selected_external: None,
                selected_external_fingerprint: 0,
                native_binding: None,
                native_binding_count: 0,
                external: None,
                external_count: 0,
                callbacks: UnanimousCallbackSummary::default(),
            });
        }
        if !callback_boundaries.is_empty()
            && let Some(operation) = site.operation()
            && let Ok(cb_idx) =
                callback_boundaries.binary_search_by_key(&(machine, operation), |(key, _)| *key)
        {
            let (count, _) = callback_boundaries[cb_idx]
                .1
                .get_or_insert((0usize, *boundary));
            *count += 1;
        }
    }
    if demanded.len() > 1 && !demanded.is_sorted_by_key(|row| row.boundary) {
        demanded.sort_unstable_by_key(|row| row.boundary);
    }

    if demanded.is_empty() && native_callbacks.is_empty() {
        return Ok(demanded);
    }

    let mut by_expected_requirement: Vec<(&'input str, usize, Option<u64>)> = Vec::new();
    for (index, rows) in demanded.iter().enumerate() {
        if let Some((expected_requirement, expected_plan_fingerprint)) =
            selected_plans.selected_requirement_target(rows.requirement)
        {
            by_expected_requirement.push((expected_requirement, index, expected_plan_fingerprint));
        }
    }
    if !by_expected_requirement.is_empty() {
        if by_expected_requirement.len() > 1
            && !by_expected_requirement.is_sorted_by_key(|&(req, index, _)| (req, index))
        {
            by_expected_requirement.sort_unstable_by_key(|&(req, index, _)| (req, index));
        }

        let mut has_external_demand = false;
        for (provider_plan, plan_fingerprint) in selected_plans.plans_with_report_fingerprints() {
            for row in &provider_plan.rows {
                let req_text = provider_plan.identities.text(row.requirement_identity);
                let start = by_expected_requirement.partition_point(|(req, _, _)| *req < req_text);
                if start == by_expected_requirement.len()
                    || by_expected_requirement[start].0 != req_text
                {
                    continue;
                }
                let end = start
                    + by_expected_requirement[start..]
                        .partition_point(|(req, _, _)| *req == req_text);
                for &(_, index, expected_plan_fingerprint) in &by_expected_requirement[start..end] {
                    if expected_plan_fingerprint
                        .is_some_and(|expected| expected != plan_fingerprint)
                    {
                        continue;
                    }
                    let rows = &mut demanded[index];
                    rows.selected_count += 1;
                    if matches!(
                        row.binding,
                        ProviderBinding::Import { .. } | ProviderBinding::Syscall { .. }
                    ) {
                        rows.selected_external = Some((provider_plan, row));
                        rows.selected_external_fingerprint = plan_fingerprint;
                        has_external_demand = true;
                    }
                }
            }
        }
        if has_external_demand {
            for external in external_binding_rows {
                let req_text = external.requirement_identity.as_str();
                let start = by_expected_requirement.partition_point(|(req, _, _)| *req < req_text);
                if start == by_expected_requirement.len()
                    || by_expected_requirement[start].0 != req_text
                {
                    continue;
                }
                let end = start
                    + by_expected_requirement[start..]
                        .partition_point(|(req, _, _)| *req == req_text);
                for &(_, index, expected_plan_fingerprint) in &by_expected_requirement[start..end] {
                    let rows = &mut demanded[index];
                    if rows.selected_external.is_none() {
                        continue;
                    }
                    let plan_fingerprint = rows.selected_external_fingerprint;
                    if expected_plan_fingerprint
                        .is_some_and(|expected| expected != plan_fingerprint)
                    {
                        continue;
                    }
                    rows.external = Some(external);
                    rows.external_count += 1;
                }
            }
        }
    }

    if !demanded.is_empty() {
        for row in &native_bindings.rows {
            if let Ok(position) = demanded.binary_search_by_key(&row.boundary, |rows| rows.boundary)
            {
                let rows = &mut demanded[position];
                rows.native_binding = Some(row);
                rows.native_binding_count += 1;
            }
        }
    }

    let installed_calling_index =
        InstalledCallingIndex::build(installed_calling, native_callbacks.len(), |installed| {
            &installed.abi
        });

    for callback in native_callbacks {
        let matching = callback_boundaries
            .binary_search_by_key(
                &(callback.registrar_machine, callback.terminal_operation),
                |(key, _)| *key,
            )
            .ok()
            .and_then(|idx| callback_boundaries[idx].1);
        let count = matching.map_or(0, |(count, _)| count);
        let Some((1, boundary)) = matching else {
            return Err(vec![Diagnostic::error(format!(
                "native callback operation {} resolves to {} abstract boundary calls during source-import coverage",
                callback.terminal_operation.get(),
                count,
            )).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid)]);
        };
        let position = demanded
            .binary_search_by_key(&boundary, |rows| rows.boundary)
            .map_err(|_| {
                vec![
                    Diagnostic::error("native callback has no demanded selected registrar")
                        .with_refusal_kind(
                            diagnostics::NativeRefusalKind::ProviderAdmissionInvalid,
                        ),
                ]
            })?;
        let rows = &mut demanded[position];
        let requirement = rows.requirement;
        authenticate_callback_application(
            input,
            requirement,
            rows,
            callback,
            selected_plans,
            &installed_calling_index,
        )
        .map_err(|reason| {
            vec![
                Diagnostic::error(format!("native callback admission: {reason}"))
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid),
            ]
        })?;
        rows.callbacks.record(callback);
    }

    Ok(demanded)
}

enum InstalledCallingIndex<'input, T> {
    Direct {
        rows: &'input [T],
        abi_of: fn(&T) -> &semantic_vocabulary::CallingAbiIdentity,
    },
    Indexed {
        by_signature: Vec<(semantic_vocabulary::CallingSignatureId, &'input T)>,
        abi_of: fn(&T) -> &semantic_vocabulary::CallingAbiIdentity,
    },
}

impl<'input, T> InstalledCallingIndex<'input, T> {
    fn build(
        rows: &'input [T],
        callback_count: usize,
        abi_of: fn(&T) -> &semantic_vocabulary::CallingAbiIdentity,
    ) -> Self {
        if callback_count <= 1 || rows.len() <= 8 {
            return Self::Direct { rows, abi_of };
        }
        let mut by_signature: Vec<_> = rows.iter().map(|row| (abi_of(row).id(), row)).collect();
        if by_signature.len() > 1 && !by_signature.is_sorted_by_key(|(sig, _)| *sig) {
            by_signature.sort_unstable_by_key(|(sig, _)| *sig);
        }
        Self::Indexed {
            by_signature,
            abi_of,
        }
    }

    fn unique(&self, abi: &semantic_vocabulary::CallingAbiIdentity) -> Option<&'input T> {
        match self {
            Self::Direct { rows, abi_of } => {
                let mut matching = rows.iter().filter(|row| abi_of(row) == abi);
                matching.next().filter(|_| matching.next().is_none())
            }
            Self::Indexed {
                by_signature,
                abi_of,
            } => {
                let sig = abi.id();
                let start = by_signature.partition_point(|(key, _)| *key < sig);
                let mut matching = by_signature[start..]
                    .iter()
                    .take_while(|(key, _)| *key == sig)
                    .map(|(_, row)| *row)
                    .filter(|row| abi_of(row) == abi);
                matching.next().filter(|_| matching.next().is_none())
            }
        }
    }
}

fn authenticate_callback_application(
    input: &crate::AdmissionSource<'_>,
    requirement: &str,
    rows: &ImportCoverageRows<'_>,
    callback: &NativeCallbackArgumentProposal,
    selected: &build_providers::selections::SelectedProviderPlanFacts,
    installed_calling: &InstalledCallingIndex<'_, calling_conventions::BoundaryCallingApplication>,
) -> Result<(), String> {
    let application = &callback.registrar_application;
    let expected = if let Some((plan, row)) = rows
        .selected_external
        .filter(|_| rows.selected_count == 1 && rows.native_binding_count == 0)
    {
        let mut methods = plan.schema.declaration.methods.iter().filter(|method| {
            plan.schema.identity_text(method.requirement_identity)
                == plan.identities.text(row.declared_requirement_identity)
        });
        let method = methods
            .next()
            .ok_or("callback selected provider has no method contract")?;
        if methods.next().is_some() {
            return Err("callback selected provider method is ambiguous".to_owned());
        }
        let calling_app = plan.schema.calling_application(&application.abi);
        if application.abi.requirement_identity
            != plan.schema.identity_text(method.requirement_identity)
            || application.requirement_identity
                != plan.identities.text(row.declared_requirement_identity)
            || row
                .calling_signature
                .is_some_and(|signature| signature != application.abi.id())
            || !selected.selected_row_matches_requirement(
                requirement,
                plan.identities.text(row.requirement_identity),
                plan.report_fingerprint(),
            )
            || calling_app.map(|plan| plan.report_fingerprint)
                != Some(application.report_fingerprint)
            || callback.registrar_application_commitment != application.commitment
            || callback.registrar_boundary_entry_plan != *application.plan.plan()
        {
            return Err(
                "callback application changed its exact selected registrar contract".to_owned(),
            );
        }
        calling_app
            .map(|plan| plan.commitment)
            .ok_or("callback selected method has no admitted calling application")?
            .as_bytes()
    } else if rows
        .native_binding
        .filter(|_| rows.selected_count == 0 && rows.native_binding_count == 1)
        .is_some()
    {
        let abi = input
            .selected_calling_abi_identity(rows.boundary)
            .map_err(|reason| format!("callback registrar calling ABI: {reason}"))?;
        let installed = installed_calling
            .unique(&abi)
            .ok_or("callback native binding has no unique admitted calling application")?;
        if application.abi != installed.abi
            || application.requirement_identity != installed.requirement_identity
            || application.report_fingerprint != installed.report_fingerprint
            || application.commitment != installed.commitment
            || callback.registrar_application_commitment != installed.commitment
            || callback.registrar_boundary_entry_plan != *installed.plan.plan()
            || !installed.callback_context_closed
            || callback.registrar_context != installed.callback_context
        {
            return Err(
                "callback application changed its exact native binding registrar contract"
                    .to_owned(),
            );
        }
        installed.commitment
    } else {
        return Err("callback registrar has no unique selected external provider".to_owned());
    };
    let placements = application.authenticated_callback_placements(
        expected,
        callback.binder,
        &callback.destination,
        &callback.application,
        &callback.registrar_context,
    )?;
    if placements.as_deref()
        != callback
            .field_placements
            .as_ref()
            .map(|placements| placements.as_slice())
    {
        return Err(
            "callback field placements differ from its authenticated catalog geometry".to_owned(),
        );
    }
    Ok(())
}

#[cfg(test)]
mod exact_native_declaration_tests;
