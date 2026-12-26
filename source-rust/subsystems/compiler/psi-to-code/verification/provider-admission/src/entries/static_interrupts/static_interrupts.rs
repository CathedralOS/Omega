// Static interrupt handler entry admission, arrival helper association
// checking, and installed interrupt boundary settlement.
//
// Admission runs in two stages inside `admit`. First,
// `require_helper_associations` builds the selected synchronous call graph and
// checks that every reached non-`Install` static-interrupt helper has an exact
// registered arrival association before the physical installation gate runs.
// Second, `admit` binds each proposed handler entry to its checked installation
// occurrence, private placement, callback contract, and registrar table
// materialization, rejects duplicate applications/placements or missing
// handlers on reached installations, and delegates to `scopes::prepare` to
// produce an `AdmittedInstalledInterruptCohort`.
//
// Afterwards, `settle` maps every reached `Install` and arrival-helper
// boundary call in the lowered plan against that admitted cohort, verifies that
// `TerminalAuthorityPolicy` classifies each operation, and emits the resulting
// `AdmittedBoundarySettlement` and `AdmittedTerminalMechanism` rows.

// Scope boundary: `settle` settles only operations whose exact installation
// (`Scope`) or arrival helper was admitted into
// `AdmittedInstalledInterruptCohort`. A recognized declaration alone never
// supplies a native implementation, WebAssembly targets are rejected up front,
// and these rows grant neither root memory nor permission to publish IDTR until
// the native implementation executes its guarded installation.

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
    inline_words: [u64; 4], // Bitset covering ordinals 0..256 without heap allocation.
    overflow_entries: Vec<u64>, // Ordinals >= 256 in insertion order.
    overflow_slots: Option<std::sync::Arc<[u32]>>, // Open-addressed index into `overflow_entries`; allocated once length exceeds `ORDINAL_OVERFLOW_INLINE_LIMIT`, using `ORDINAL_EMPTY_SLOT` as empty sentinel.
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
        let mut slots = vec![ORDINAL_EMPTY_SLOT; slot_count];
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
        self.overflow_slots = Some(std::sync::Arc::from(slots));
    }

    fn place_overflow_slot(&mut self, entry_index: usize) {
        let value_hash = hash_ordinal(self.overflow_entries[entry_index]);
        let compact_index = u32::try_from(entry_index).expect("ordinal overflow count fits in u32");
        debug_assert_ne!(compact_index, ORDINAL_EMPTY_SLOT);
        let Some(slots) = self
            .overflow_slots
            .as_mut()
            .and_then(std::sync::Arc::get_mut)
        else {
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

fn collect_helper_boundary_ids(
    boundaries: &[terminal_psi::BoundaryMachineDeclaration],
) -> Vec<BoundaryMachineId> {
    let mut ids = Vec::new();
    for boundary in boundaries {
        if boundary
            .declaration
            .as_ref()
            .and_then(|declaration| declaration.execution.static_interrupt_operation())
            .is_some_and(|kind| kind != StaticInterruptOperation::Install)
        {
            ids.push(boundary.id);
        }
    }
    if ids.len() > 1 {
        if !ids.is_sorted() {
            ids.sort_unstable();
        }
        ids.dedup();
    }
    ids
}

// Linear scan up to 8 entries avoids binary-search branch mispredictions on small tables.
#[inline]
fn contains_sorted_boundary_id(ids: &[BoundaryMachineId], target: BoundaryMachineId) -> bool {
    if ids.len() <= 8 {
        ids.contains(&target)
    } else {
        ids.binary_search(&target).is_ok()
    }
}

fn require_helper_associations(
    reached: &crate::admission_source::ReachedOperations<'_>,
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
            installation,
            request.profile,
        )
        .map_err(|reason| crate::realization_error("installed arrival call graph", reason))?;
        arrival_helpers::validate(input, request, entry_custody, &calls, reached.sites()).map_err(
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
    let helper_boundaries =
        collect_helper_boundary_ids(&input.module().interfaces.boundary_machines);
    if helper_boundaries.is_empty() {
        return Ok(uses);
    }
    let reached = reached.sites();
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
    let module = input.module();
    for machine in &module.machines {
        let start = reached.partition_point(|(machine_id, _)| *machine_id < machine.id);
        if start == reached.len() || reached[start].0 != machine.id {
            continue;
        }
        let mut end = start + 1;
        while end < reached.len() && reached[end].0 == machine.id {
            end += 1;
        }
        let machine_reached = &reached[start..end];
        for operation in machine.operations() {
            let OperationKind::BoundaryCall { boundary, .. } = operation.kind else {
                continue;
            };
            if !contains_sorted_boundary_id(&helper_boundaries, boundary) {
                continue;
            }
            if machine_reached
                .binary_search_by_key(&operation.id, |(_, reached_operation)| *reached_operation)
                .is_err()
            {
                continue;
            }
            let kind = module
                .boundary_machine(boundary)
                .and_then(|boundary| boundary.declaration.as_ref())
                .and_then(|declaration| declaration.execution.static_interrupt_operation());
            if kind.is_some_and(|kind| kind != StaticInterruptOperation::Install)
                && covered.binary_search(&(machine.id, operation.id)).is_err()
            {
                return Err(vec![Diagnostic::error(format!(
                    "installed interrupt arrival: helper {:?} has no exact registered arrival association",
                    operation.id
                )).with_refusal_kind(diagnostics::NativeRefusalKind::ProviderAdmissionInvalid)]);
            }
        }
    }
    Ok(uses)
}

pub(crate) fn admit(
    reached: &crate::admission_source::ReachedOperations<'_>,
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
            .any(|row| {
                reached
                    .sites()
                    .binary_search(&(row.machine, row.operation))
                    .is_ok()
            })
    {
        return Ok(AdmittedInstalledInterruptCohort::empty(input.plan().psi));
    }
    let reached = reached.sites();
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
                || callback.requirement.as_ref()
                    != proposal.placement.canonical_requirement_overload.as_ref()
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
                    && *row.requirement_identity == *callback.requirement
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

// Borrows the slice directly when already strictly sorted to avoid allocating
// a temporary index vector, while still rejecting duplicate keys on either path.
enum SortedUniqueIndex<'a, K, T> {
    Direct(&'a [T]),
    Owned(Vec<(K, &'a T)>),
}

impl<'a, K: Ord + Copy, T> SortedUniqueIndex<'a, K, T> {
    fn build(
        items: &'a [T],
        key: impl Fn(&T) -> K,
        duplicate_error: &'static str,
    ) -> Result<Self, &'static str> {
        let mut strictly_sorted = true;
        for window in items.windows(2) {
            if key(&window[0]) >= key(&window[1]) {
                strictly_sorted = false;
                break;
            }
        }
        if strictly_sorted {
            return Ok(Self::Direct(items));
        }
        let mut owned: Vec<(K, &'a T)> = items.iter().map(|item| (key(item), item)).collect();
        owned.sort_unstable_by_key(|(item_key, _)| *item_key);
        if owned.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err(duplicate_error);
        }
        Ok(Self::Owned(owned))
    }

    fn get(&self, target: K, key: impl Fn(&T) -> K) -> Option<&'a T> {
        match self {
            Self::Direct(items) => items
                .binary_search_by_key(&target, key)
                .ok()
                .map(|position| &items[position]),
            Self::Owned(items) => items
                .binary_search_by_key(&target, |(item_key, _)| *item_key)
                .ok()
                .map(|position| items[position].1),
        }
    }
}

enum SortedHelperIndex<'a> {
    Direct(&'a [crate::AdmittedInstalledInterruptHelper]),
    Owned(Vec<(OperationSite, StaticInterruptOperation)>),
}

impl<'a> SortedHelperIndex<'a> {
    fn build(items: &'a [crate::AdmittedInstalledInterruptHelper]) -> Result<Self, &'static str> {
        let mut strictly_sorted = true;
        for window in items.windows(2) {
            let left = (window[0].machine(), window[0].operation());
            let right = (window[1].machine(), window[1].operation());
            if left >= right {
                strictly_sorted = false;
                break;
            }
        }
        if strictly_sorted {
            return Ok(Self::Direct(items));
        }
        let mut owned: Vec<(OperationSite, StaticInterruptOperation)> = items
            .iter()
            .map(|helper| ((helper.machine(), helper.operation()), helper.kind()))
            .collect();
        owned.sort_unstable();
        if owned
            .windows(2)
            .any(|pair| pair[0].0 == pair[1].0 && pair[0].1 != pair[1].1)
        {
            return Err("arrival helper has conflicting operation kinds");
        }
        owned.dedup();
        Ok(Self::Owned(owned))
    }

    fn get(&self, target: OperationSite) -> Option<StaticInterruptOperation> {
        match self {
            Self::Direct(items) => items
                .binary_search_by_key(&target, |helper| (helper.machine(), helper.operation()))
                .ok()
                .map(|position| items[position].kind()),
            Self::Owned(items) => items
                .binary_search_by_key(&target, |(site, _)| *site)
                .ok()
                .map(|position| items[position].1),
        }
    }
}

fn collect_static_interrupt_boundaries<T>(
    items: &[T],
    id_of: impl Fn(&T) -> BoundaryMachineId,
    kind_of: impl Fn(&T) -> Option<StaticInterruptOperation>,
) -> Result<Vec<(BoundaryMachineId, StaticInterruptOperation)>, &'static str> {
    let mut strictly_sorted = true;
    let mut interrupt_count = 0usize;
    let mut previous: Option<BoundaryMachineId> = None;
    for item in items {
        let id = id_of(item);
        if let Some(prev) = previous
            && prev >= id
        {
            strictly_sorted = false;
        }
        previous = Some(id);
        if kind_of(item).is_some() {
            interrupt_count += 1;
        }
    }
    if strictly_sorted {
        if interrupt_count == 0 {
            return Ok(Vec::new());
        }
        let mut interrupt_boundaries = Vec::with_capacity(interrupt_count);
        for item in items {
            if let Some(kind) = kind_of(item) {
                interrupt_boundaries.push((id_of(item), kind));
            }
        }
        return Ok(interrupt_boundaries);
    }
    let mut entries: Vec<(BoundaryMachineId, Option<StaticInterruptOperation>)> = items
        .iter()
        .map(|item| (id_of(item), kind_of(item)))
        .collect();
    entries.sort_unstable_by_key(|(id, _)| *id);
    if entries.windows(2).any(|pair| pair[0].0 == pair[1].0) {
        return Err("boundary declaration is duplicated");
    }
    if interrupt_count == 0 {
        return Ok(Vec::new());
    }
    let mut interrupt_boundaries = Vec::with_capacity(interrupt_count);
    for (id, kind) in entries {
        if let Some(kind) = kind {
            interrupt_boundaries.push((id, kind));
        }
    }
    Ok(interrupt_boundaries)
}

// Linear scan up to 8 entries avoids binary-search branch mispredictions on small tables.
#[inline]
fn lookup_static_interrupt_boundary(
    interrupt_boundaries: &[(BoundaryMachineId, StaticInterruptOperation)],
    target: BoundaryMachineId,
) -> Option<StaticInterruptOperation> {
    if interrupt_boundaries.len() <= 8 {
        interrupt_boundaries
            .iter()
            .find_map(|&(id, kind)| (id == target).then_some(kind))
    } else {
        interrupt_boundaries
            .binary_search_by_key(&target, |(id, _)| *id)
            .ok()
            .map(|position| interrupt_boundaries[position].1)
    }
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
    let scopes = SortedUniqueIndex::build(
        cohort.scopes(),
        |scope| (scope.machine(), scope.operation()),
        "installation operation has duplicate scopes",
    )
    .map_err(fail)?;
    let helpers = SortedHelperIndex::build(cohort.helpers()).map_err(fail)?;
    let interrupt_boundaries = collect_static_interrupt_boundaries(
        &input.plan().boundary_machines,
        |boundary| boundary.id,
        |boundary| {
            boundary
                .declaration
                .as_ref()
                .and_then(|declaration| declaration.execution.static_interrupt_operation())
        },
    )
    .map_err(fail)?;
    if interrupt_boundaries.is_empty() {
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
        let Some(kind) = lookup_static_interrupt_boundary(&interrupt_boundaries, *boundary) else {
            continue;
        };
        match kind {
            StaticInterruptOperation::Install => {
                let scope = scopes
                    .get((machine, *psi_operation), |scope| {
                        (scope.machine(), scope.operation())
                    })
                    .ok_or_else(|| fail("reached installation has no exact admitted scope"))?;
                if scope.boundary() != *boundary {
                    return Err(fail("installation changed its admitted boundary"));
                }
            }
            StaticInterruptOperation::Context
            | StaticInterruptOperation::BeginCompletion
            | StaticInterruptOperation::FinishCompletion
            | StaticInterruptOperation::ArrivalFrame => {
                let admitted_kind = helpers
                    .get((machine, *psi_operation))
                    .ok_or_else(|| fail("reached helper has no admitted arrival association"))?;
                if admitted_kind != kind {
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

    #[test]
    fn sorted_unique_index_handles_direct_owned_and_duplicates() {
        let sorted = [(1u32, "a"), (3u32, "b"), (7u32, "c")];
        let direct = SortedUniqueIndex::build(&sorted, |row| row.0, "dup").unwrap();
        assert!(matches!(direct, SortedUniqueIndex::Direct(_)));
        assert_eq!(direct.get(3, |row| row.0).map(|row| row.1), Some("b"));
        assert_eq!(direct.get(4, |row| row.0), None);

        let unsorted = [(7u32, "c"), (1u32, "a"), (3u32, "b")];
        let owned = SortedUniqueIndex::build(&unsorted, |row| row.0, "dup").unwrap();
        assert!(matches!(owned, SortedUniqueIndex::Owned(_)));
        assert_eq!(owned.get(1, |row| row.0).map(|row| row.1), Some("a"));
        assert_eq!(owned.get(7, |row| row.0).map(|row| row.1), Some("c"));

        let duplicated = [(2u32, "x"), (5u32, "y"), (2u32, "z")];
        assert_eq!(
            SortedUniqueIndex::build(&duplicated, |row| row.0, "dup").err(),
            Some("dup")
        );
    }

    #[test]
    fn collect_static_interrupt_boundaries_handles_sorted_unsorted_and_duplicates() {
        let bid = |value: u64| BoundaryMachineId::new(value).unwrap();
        let sorted_none = [(bid(1), None), (bid(2), None), (bid(5), None)];
        assert!(
            collect_static_interrupt_boundaries(&sorted_none, |row| row.0, |row| row.1)
                .unwrap()
                .is_empty()
        );

        let unsorted_mixed = [
            (bid(20), Some(StaticInterruptOperation::ArrivalFrame)),
            (bid(5), None),
            (bid(10), Some(StaticInterruptOperation::Install)),
        ];
        let collected =
            collect_static_interrupt_boundaries(&unsorted_mixed, |row| row.0, |row| row.1).unwrap();
        assert_eq!(
            collected,
            vec![
                (bid(10), StaticInterruptOperation::Install),
                (bid(20), StaticInterruptOperation::ArrivalFrame),
            ]
        );
        assert_eq!(
            lookup_static_interrupt_boundary(&collected, bid(10)),
            Some(StaticInterruptOperation::Install)
        );
        assert_eq!(lookup_static_interrupt_boundary(&collected, bid(5)), None);

        let duplicated_none = [(bid(3), None), (bid(1), None), (bid(3), None)];
        assert_eq!(
            collect_static_interrupt_boundaries(&duplicated_none, |row| row.0, |row| row.1).err(),
            Some("boundary declaration is duplicated")
        );
    }
}
