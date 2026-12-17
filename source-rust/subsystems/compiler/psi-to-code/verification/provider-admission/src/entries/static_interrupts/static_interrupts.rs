/*
Static interrupt handler entry admission, arrival helper association checking,
and installed interrupt boundary settlement.

`require_helper_associations` checks semantic token associations before the
separate physical installation gate, and `admit` binds each proposed handler
entry to its checked installation occurrence, private placement, and registrar
table materialization before preparing the installation's `scopes`.
*/

/*
`settle` settles only operations whose exact installation (`Scope`) or arrival
helper was admitted into `AdmittedInstalledInterruptCohort`. A recognized
declaration alone never supplies a native implementation, and these rows grant
neither root memory nor permission to publish IDTR until the native
implementation executes its guarded installation.
*/

use diagnostics::Diagnostic;
use language_core::static_interrupts::StaticInterruptOperation;
use semantic_vocabulary::{BoundaryMachineId, MachineId, OperationId};
use terminal_psi::OperationKind;

use crate::{
    AdmissionSource, AdmittedBoundaryExecution, AdmittedBoundarySettlement,
    AdmittedTerminalMechanism, ProviderAdmissionRequest, SettledCompilerBuiltin,
    TerminalAuthorityPolicy,
};
use crate::{AdmittedInstalledInterruptCohort, AdmittedInstalledInterruptEntry};

type OperationSite = (MachineId, OperationId);

mod arrival_helpers;
mod scopes;

const ORDINAL_INLINE_BITS: usize = 256;
const ORDINAL_OVERFLOW_INLINE_LIMIT: usize = 16;
const ORDINAL_EMPTY_SLOT: u32 = u32::MAX;

#[inline]
fn hash_ordinal(value: u64) -> u64 {
    std::hash::BuildHasher::hash_one(&arena::BuildIndexHasher, value)
}

#[derive(Default)]
struct DenseOrdinalSet {
    inline_words: [u64; 4],
    overflow_entries: Vec<u64>,
    overflow_slots: Option<Box<[u32]>>,
}

impl DenseOrdinalSet {
    fn contains(&self, value: u64) -> bool {
        if value < ORDINAL_INLINE_BITS as u64 {
            let bit_index = value as usize;
            return (self.inline_words[bit_index >> 6] & (1u64 << (bit_index & 63))) != 0;
        }
        let Some(slots) = self.overflow_slots.as_deref() else {
            return self.overflow_entries.contains(&value);
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (hash_ordinal(value) as usize) & slot_mask;
        loop {
            let slot_value = slots[slot_position];
            if slot_value == ORDINAL_EMPTY_SLOT {
                return false;
            }
            if self.overflow_entries[slot_value as usize] == value {
                return true;
            }
            slot_position = (slot_position + 1) & slot_mask;
        }
    }

    fn insert(&mut self, value: u64) -> bool {
        if value < ORDINAL_INLINE_BITS as u64 {
            let bit_index = value as usize;
            let word_index = bit_index >> 6;
            let bit_mask = 1u64 << (bit_index & 63);
            let prior = self.inline_words[word_index];
            if (prior & bit_mask) != 0 {
                return false;
            }
            self.inline_words[word_index] = prior | bit_mask;
            return true;
        }
        if self.contains(value) {
            return false;
        }
        let entry_index = self.overflow_entries.len();
        self.overflow_entries.push(value);
        if self.overflow_slots.is_some() {
            if self.overflow_entries.len() * 2
                > self.overflow_slots.as_ref().map_or(0, |slots| slots.len())
            {
                self.rehash_overflow();
            } else {
                self.place_overflow_slot(entry_index);
            }
        } else if self.overflow_entries.len() > ORDINAL_OVERFLOW_INLINE_LIMIT {
            self.rehash_overflow();
        }
        true
    }

    fn rehash_overflow(&mut self) {
        let slot_count = (self.overflow_entries.len() * 2)
            .next_power_of_two()
            .max(32);
        let mut slots = vec![ORDINAL_EMPTY_SLOT; slot_count].into_boxed_slice();
        let slot_mask = slot_count - 1;
        for (entry_index, &entry_value) in self.overflow_entries.iter().enumerate() {
            let compact_index =
                u32::try_from(entry_index).expect("ordinal overflow count fits in u32");
            debug_assert_ne!(compact_index, ORDINAL_EMPTY_SLOT);
            let mut slot_position = (hash_ordinal(entry_value) as usize) & slot_mask;
            while slots[slot_position] != ORDINAL_EMPTY_SLOT {
                slot_position = (slot_position + 1) & slot_mask;
            }
            slots[slot_position] = compact_index;
        }
        self.overflow_slots = Some(slots);
    }

    fn place_overflow_slot(&mut self, entry_index: usize) {
        let value_hash = hash_ordinal(self.overflow_entries[entry_index]);
        let compact_index = u32::try_from(entry_index).expect("ordinal overflow count fits in u32");
        debug_assert_ne!(compact_index, ORDINAL_EMPTY_SLOT);
        let Some(slots) = self.overflow_slots.as_deref_mut() else {
            return;
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (value_hash as usize) & slot_mask;
        while slots[slot_position] != ORDINAL_EMPTY_SLOT {
            slot_position = (slot_position + 1) & slot_mask;
        }
        slots[slot_position] = compact_index;
    }
}

fn require_helper_associations(
    reached: &[OperationSite],
    input: &AdmissionSource<'_>,
    analyses: Option<&terminal_semantics::ModuleAnalyses<'_>>,
    request: &ProviderAdmissionRequest<'_, '_>,
    artifact: &terminal_codec::CanonicalTerminalArtifact,
    entry_custody: &crate::callback_entries::PreparedEntries<'_>,
    installation: Option<&psi_provider_selections::AdmittedProviderSelections>,
) -> Result<Vec<crate::AdmittedInstalledInterruptHelper>, Vec<Diagnostic>> {
    let uses = if input
        .module()
        .interfaces
        .installed_interrupt_registrations
        .is_empty()
    {
        Vec::new()
    } else {
        let calls = crate::selected_synchronous_call_graph(
            artifact.view(),
            analyses,
            input.target_context(),
            None,
            installation,
            request.profile,
        )
        .map_err(|reason| crate::realization_error("installed arrival call graph", reason))?;
        arrival_helpers::validate(input, request, entry_custody, &calls, reached).map_err(
            |reason| {
                vec![
                    Diagnostic::error(format!("installed interrupt arrival: {reason}"))
                        .with_refusal_kind(
                            diagnostics::NativeRefusalKind::ProviderAdmissionInvalid,
                        ),
                ]
            },
        )?
    };
    let has_helper_boundary = !reached.is_empty()
        && input
            .module()
            .interfaces
            .boundary_machines
            .iter()
            .any(|boundary| {
                boundary
                    .declaration
                    .as_ref()
                    .and_then(|declaration| declaration.execution.static_interrupt_operation())
                    .is_some_and(|kind| kind != StaticInterruptOperation::Install)
            });
    if !has_helper_boundary {
        return Ok(uses);
    }
    let mut covered: Vec<_> = uses
        .iter()
        .map(|row| (row.machine(), row.operation()))
        .collect();
    if covered.len() > 1 {
        if !covered.is_sorted() {
            covered.sort_unstable();
        }
        covered.dedup();
    }
    for (machine, operation) in input
        .module()
        .machines
        .iter()
        .flat_map(|machine| {
            machine
                .operations()
                .map(move |operation| (machine.id, operation))
        })
        .filter(|(machine, operation)| reached.binary_search(&(*machine, operation.id)).is_ok())
    {
        let OperationKind::BoundaryCall { boundary, .. } = operation.kind else {
            continue;
        };
        let kind = input
            .module()
            .boundary_machine(boundary)
            .and_then(|boundary| boundary.declaration.as_ref())
            .and_then(|declaration| declaration.execution.static_interrupt_operation());
        if kind.is_some_and(|kind| kind != StaticInterruptOperation::Install)
            && covered.binary_search(&(machine, operation.id)).is_err()
        {
            return Err(vec![Diagnostic::error(format!(
                "installed interrupt arrival: helper {:?} has no exact registered arrival association",
                operation.id
            )).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid)]);
        }
    }
    Ok(uses)
}

pub(crate) fn admit(
    reached: &[OperationSite],
    input: &AdmissionSource<'_>,
    analyses: Option<&terminal_semantics::ModuleAnalyses<'_>>,
    artifact: &terminal_codec::CanonicalTerminalArtifact,
    request: &ProviderAdmissionRequest<'_, '_>,
    installation: Option<&psi_provider_selections::AdmittedProviderSelections>,
    entry_custody: &crate::callback_entries::PreparedEntries<'_>,
) -> Result<AdmittedInstalledInterruptCohort, Vec<Diagnostic>> {
    let fail = |reason: String| {
        vec![
            Diagnostic::error(format!("installed interrupt entry: {reason}"))
                .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid),
        ]
    };
    let helpers = require_helper_associations(
        reached,
        input,
        analyses,
        request,
        artifact,
        entry_custody,
        installation,
    )?;
    let module = input.module();
    if input.plan().psi != artifact.view().identity() {
        return Err(fail(
            "entry proposal belongs to another Terminal program".into(),
        ));
    }
    if helpers.is_empty()
        && request.installed_interrupts.is_empty()
        && !module
            .interfaces
            .installed_interrupt_registrations
            .iter()
            .any(|row| reached.binary_search(&(row.machine, row.operation)).is_ok())
    {
        return Ok(AdmittedInstalledInterruptCohort::empty(input.plan().psi));
    }
    if request.profile.is_wasm() {
        return Err(fail(format!(
            "static interrupt installation is not supported on WebAssembly target `{}`",
            request.profile.target_name()
        )));
    }
    let mut operations = module
        .machines
        .iter()
        .flat_map(|machine| {
            machine
                .operations()
                .map(move |operation| ((machine.id, operation.id), operation))
        })
        .collect::<Vec<_>>();
    if operations.len() > 1 {
        if !operations.is_sorted_by_key(|(id, _)| *id) {
            operations.sort_unstable_by_key(|(id, _)| *id);
        }
        if operations.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err(fail("Terminal operation identity is duplicated".into()));
        }
    }
    let mut registrations =
        Vec::with_capacity(module.interfaces.installed_interrupt_registrations.len());
    let callback_count: usize = module
        .interfaces
        .installed_interrupt_registrations
        .iter()
        .map(|registration| registration.callbacks.len())
        .sum();
    let mut callbacks = Vec::with_capacity(callback_count);
    for registration in &module.interfaces.installed_interrupt_registrations {
        registrations.push(((registration.machine, registration.operation), registration));
        for callback in &registration.callbacks {
            callbacks.push((
                (
                    (registration.machine, registration.operation),
                    callback.application_index,
                ),
                callback,
            ));
        }
    }
    if registrations.len() > 1 {
        if !registrations.is_sorted_by_key(|(key, _)| *key) {
            registrations.sort_unstable_by_key(|(key, _)| *key);
        }
        if registrations.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err(fail("checked installation occurrence is duplicated".into()));
        }
    }
    if callbacks.len() > 1 {
        if !callbacks.is_sorted_by_key(|(key, _)| *key) {
            callbacks.sort_unstable_by_key(|(key, _)| *key);
        }
        if callbacks.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err(fail("checked installation callback is duplicated".into()));
        }
    }
    let mut admitted = Vec::with_capacity(request.installed_interrupts.len());
    let mut applications = DenseOrdinalSet::default();
    let mut placements = DenseOrdinalSet::default();
    for proposal in request.installed_interrupts {
        let check = || -> Result<crate::AdmittedCallbackEntry, String> {
            let registration = registrations
                .binary_search_by_key(&(proposal.machine, proposal.operation), |(key, _)| *key)
                .ok()
                .map(|index| registrations[index].1)
                .ok_or("entry has no checked installation occurrence")?;
            let operation = operations
                .binary_search_by_key(&(proposal.machine, proposal.operation), |(id, _)| *id)
                .ok()
                .map(|position| operations[position].1)
                .ok_or("installation has no Terminal operation")?;
            if !matches!(&operation.kind, OperationKind::BoundaryCall { boundary, .. }
                if *boundary == registration.installer)
            {
                return Err("installation changed its checked boundary occurrence".into());
            }
            let callback = callbacks
                .binary_search_by_key(
                    &(
                        (proposal.machine, proposal.operation),
                        proposal.placement.application_index,
                    ),
                    |(key, _)| *key,
                )
                .ok()
                .map(|index| callbacks[index].1)
                .ok_or("entry is absent from the checked installation roster")?;
            if !callback.entry_admitted
                || callback.registrar_machine != proposal.machine
                || callback.registrar != proposal.operation
                || callback.static_machine_ordinal != proposal.placement.static_machine_ordinal
                || callback.requirement != proposal.placement.canonical_requirement_overload
                || callback.body.contract != proposal.placement.contract_commitment
            {
                return Err("entry changed its checked callback contract".into());
            }
            if proposal.callback_function.caller() != input.plan().psi
                || proposal.callback_function.callback_thunk_placement_index()
                    != Some(proposal.placement_index)
            {
                return Err("entry changed its program or private placement identity".into());
            }
            let occurrence = entry_custody.occurrence(proposal.placement_index)?;
            if occurrence.application_index() != proposal.placement.application_index
                || occurrence.terminal_operation() != proposal.operation
                || occurrence.callback_thunk_identity() != proposal.callback_function
                || *occurrence.boundary_entry_plan() != proposal.placement.boundary_entry_plan
                || occurrence.entry_parameters() != proposal.placement.entry_parameters.as_slice()
            {
                return Err("entry changed its retained body/placement association".into());
            }
            let thunk = occurrence.callback_thunk_artifact();
            if reached
                .binary_search(&(proposal.machine, proposal.operation))
                .is_err()
                && thunk.entry() != input.plan().entry
            {
                return Err(
                    "entry is neither at a reached installation nor this exact private body".into(),
                );
            }
            let admitted_entry = entry_custody.admit(callback, occurrence)?;
            let registrar = entry_custody.selected(
                registration.registrar_boundary,
                &registration.registrar_application,
            )?;
            let materialization = proposal
                .placement
                .private_materialization
                .as_ref()
                .ok_or("entry lost its private address destination")?;
            if materialization.registrar_application != *registrar
                || materialization.registrar_application_commitment != registrar.commitment
                || materialization.registrar_boundary_entry_plan != *registrar.plan.plan()
            {
                return Err("entry changed its independently selected registrar plan".into());
            }
            let registrar_boundary = registration.registrar_boundary;
            let registrar_parameters =
                calling_conventions::TerminalCallingTelescope::for_application(
                    module,
                    registrar_boundary,
                    registrar,
                )?;
            let mut binders = registrar_parameters.binders.iter().filter(|row| {
                row.static_machine_ordinal == callback.static_machine_ordinal
                    && row.requirement_identity == callback.requirement
            });
            let (Some(binder), None) = (binders.next(), binders.next()) else {
                return Err("entry has no unique declared registrar binder".into());
            };
            if binder.binder != materialization.binder
                || binder.requirement != materialization.requirement
                || binder.invokes_synchronously != materialization.registrar_invokes_callback
            {
                return Err(
                    "entry changed its declared registrar binder or invocation contract".into(),
                );
            }
            let expected = registrar.authenticated_callback_placements(
                registrar.commitment,
                materialization.binder,
                &materialization.destination,
                materialization.destination_application.application(),
                &materialization.context,
            )?;
            if expected.as_deref()
                != materialization
                    .destination_application
                    .placements()
                    .map(|rows| rows.as_slice())
            {
                return Err("entry changed its selected private address geometry".into());
            }
            Ok(admitted_entry)
        };
        let admitted_entry = check().map_err(fail)?;
        if !applications.insert(u64::from(proposal.placement.application_index))
            || !placements.insert(proposal.placement_index as u64)
        {
            return Err(fail(
                "entry repeats a checked application or private placement".into(),
            ));
        }
        admitted.push(AdmittedInstalledInterruptEntry::admit(
            provider_cohorts::issuer::PROVIDER_COHORT_ISSUER,
            proposal.clone(),
            admitted_entry,
        ));
    }
    for registration in &module.interfaces.installed_interrupt_registrations {
        if reached
            .binary_search(&(registration.machine, registration.operation))
            .is_ok()
            && registration
                .callbacks
                .iter()
                .any(|row| !applications.contains(u64::from(row.application_index)))
        {
            return Err(fail(
                "reached installation is missing a selected handler entry".into(),
            ));
        }
    }
    let scopes = scopes::prepare(
        input,
        analyses,
        artifact,
        request,
        installation,
        &admitted,
        &helpers,
        &operations,
        reached,
    )
    .map_err(fail)?;
    Ok(AdmittedInstalledInterruptCohort::issue(
        provider_cohorts::issuer::PROVIDER_COHORT_ISSUER,
        input.plan().psi,
        admitted.into(),
        scopes.into(),
        helpers.into(),
    ))
}

pub(crate) fn settle<'execution>(
    input: &AdmissionSource<'_>,
    cohort: &AdmittedInstalledInterruptCohort,
    policy: &TerminalAuthorityPolicy,
) -> Result<
    (
        Vec<AdmittedBoundarySettlement<'execution>>,
        Vec<AdmittedTerminalMechanism>,
    ),
    Vec<Diagnostic>,
> {
    let fail = |reason: &str| {
        vec![
            Diagnostic::error(format!("installed interrupt execution: {reason}"))
                .with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid),
        ]
    };
    if cohort.psi() != input.plan().psi {
        return Err(fail("cohort belongs to another Terminal program"));
    }
    let mut scopes = cohort
        .scopes()
        .iter()
        .map(|scope| ((scope.machine(), scope.operation()), scope))
        .collect::<Vec<_>>();
    if scopes.len() > 1 {
        if !scopes.is_sorted_by_key(|(operation, _)| *operation) {
            scopes.sort_unstable_by_key(|(operation, _)| *operation);
        }
        if scopes.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err(fail("installation operation has duplicate scopes"));
        }
    }
    let mut helpers = cohort
        .helpers()
        .iter()
        .map(|helper| ((helper.machine(), helper.operation()), helper.kind()))
        .collect::<Vec<_>>();
    if helpers.len() > 1 {
        if !helpers.is_sorted() {
            helpers.sort_unstable();
        }
        if helpers
            .windows(2)
            .any(|pair| pair[0].0 == pair[1].0 && pair[0].1 != pair[1].1)
        {
            return Err(fail("arrival helper has conflicting operation kinds"));
        }
        helpers.dedup();
    }
    let mut has_static_interrupt_boundary = false;
    let mut boundaries = input
        .plan()
        .boundary_machines
        .iter()
        .map(|boundary| {
            if boundary
                .declaration
                .as_ref()
                .and_then(|declaration| declaration.execution.static_interrupt_operation())
                .is_some()
            {
                has_static_interrupt_boundary = true;
            }
            (boundary.id, boundary)
        })
        .collect::<Vec<_>>();
    if boundaries.len() > 1 {
        if !boundaries.is_sorted_by_key(|(boundary, _)| *boundary) {
            boundaries.sort_unstable_by_key(|(boundary, _)| *boundary);
        }
        if boundaries.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err(fail("boundary declaration is duplicated"));
        }
    }
    if !has_static_interrupt_boundary {
        return Ok((Vec::new(), Vec::new()));
    }
    let mut executions: Vec<(BoundaryMachineId, StaticInterruptOperation)> = Vec::new();
    for (machine, row) in input.plan().functions.iter().flat_map(|function| {
        function
            .operations()
            .map(move |row| (function.machine, row))
    }) {
        let abstract_operations::AbstractOperation::BoundaryCall {
            psi_operation,
            boundary,
            ..
        } = row
        else {
            continue;
        };
        let declaration = boundaries
            .binary_search_by_key(boundary, |(id, _)| *id)
            .ok()
            .and_then(|position| boundaries[position].1.declaration.as_ref());
        let Some(kind) =
            declaration.and_then(|declaration| declaration.execution.static_interrupt_operation())
        else {
            continue;
        };
        match kind {
            StaticInterruptOperation::Install => {
                let scope = scopes
                    .binary_search_by_key(&(machine, *psi_operation), |(operation, _)| *operation)
                    .ok()
                    .map(|position| scopes[position].1)
                    .ok_or_else(|| fail("reached installation has no exact admitted scope"))?;
                if scope.boundary() != *boundary {
                    return Err(fail("installation changed its admitted boundary"));
                }
            }
            _ => {
                let position = helpers
                    .binary_search_by_key(&(machine, *psi_operation), |(operation, _)| *operation)
                    .map_err(|_| fail("reached helper has no admitted arrival association"))?;
                if helpers[position].1 != kind {
                    return Err(fail("helper changed its admitted kind"));
                }
            }
        }
        executions.push((*boundary, kind));
    }
    if executions.is_empty() {
        return Ok((Vec::new(), Vec::new()));
    }
    if executions.len() > 1 {
        if !executions.is_sorted() {
            executions.sort_unstable();
        }
        if executions
            .windows(2)
            .any(|pair| pair[0].0 == pair[1].0 && pair[0].1 != pair[1].1)
        {
            return Err(fail("boundary has conflicting installed operation kinds"));
        }
        executions.dedup();
    }
    let mut settlements = Vec::with_capacity(executions.len());
    let mut mechanisms = Vec::with_capacity(executions.len());
    for (boundary, operation) in executions {
        let identity =
            native_intrinsics::CompilerIntrinsicExecutionIdentity::StaticInterrupt(operation);
        policy.classify(identity).map_err(|error| {
            fail(&format!(
                "operation has no receiving physical classification: {error:?}"
            ))
        })?;
        let settled = SettledCompilerBuiltin::from_identity(identity, boundary, None)
            .ok_or_else(|| fail("operation is absent from the compiler execution catalog"))?;
        settlements.push(AdmittedBoundarySettlement {
            boundary,
            execution: AdmittedBoundaryExecution::CompilerBuiltin(settled),
            realization: target_vocabulary::BoundarySettlementRealization::Builtin(
                target_vocabulary::BoundaryRealization::StaticInterrupt {
                    boundary,
                    operation,
                },
            ),
        });
        mechanisms.push(AdmittedTerminalMechanism {
            boundary,
            mechanism: identity.into(),
        });
    }
    Ok((settlements, mechanisms))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn dense_ordinal_set_handles_inline_and_overflow() {
        let mut set = DenseOrdinalSet::default();
        for id in [0u64, 63, 64, 255] {
            assert!(set.insert(id));
            assert!(!set.insert(id));
            assert!(set.contains(id));
        }
        assert!(!set.contains(128));
        for step in (0u64..36).rev() {
            let ordinal = 300 + step * 7;
            assert!(set.insert(ordinal));
            assert!(!set.insert(ordinal));
        }
        assert!(set.overflow_slots.is_some());
        for step in 0u64..36 {
            assert!(set.contains(300 + step * 7));
        }
        assert!(!set.contains(9999));
    }
}
