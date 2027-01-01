// Scans every machine, block, operation, and terminator in a `TerminalModule`
// to classify synchronization obligations into `SynchronizationRow`s, driving
// publication admission, native-lowering admission, interpreter screening,
// package-policy review, and Build-wait review. The scan always runs directly
// over the immutable module (including at decode) using compiler Psi tag
// numbers ÃƒÂ¢Ã¢â€šÂ¬Ã¢â‚¬Â never serialized flags, producer verdicts, or saved PSITERM opcode
// numbers.
//
// Scope boundary: a clean synchronization scan never grants execution
// authority by itself. Receiving hosts still independently admit the chosen
// root, provider installations, and (for hardware assembly or static
// interrupts) target and arrival/completion correspondence. Static interrupt
// validation lives in `interrupts.rs`; caller-owned suspension/transfer and
// Build-wait graph checks live in `transfers.rs`.

mod admission;
mod interrupts;
#[cfg(test)]
mod tests;
mod transfers;
mod visit;
use admission::{
    Admission, CallbackReview, HardwareInventory, admission_result, first_rejection,
    first_unreviewed_with, has_callbacks, preparation_root,
};
pub use admission::{
    admit_psi_cohort, admit_psi_preparation, admit_psi_publication, checked_synchronous_provider,
    checked_synchronous_providers, first_unreviewed_publication_row, first_unreviewed_row,
};
pub(crate) use admission::{admits_published_policy_entry, package_policies, review_inventory};
pub use transfers::dormant_portable_provider_calls;
pub(super) use transfers::review_build_waits;
use visit::{emit_global_rows, emit_machine_rows, installation_closure, operation};
pub use visit::{visit, visit_at};

use semantic_vocabulary::{BoundaryMachineId, ExternalCompletionKind};
use terminal_psi::{AtomicAccessEvent, TargetMachineCallable, TerminalModule, Terminator};

/// An empty first obligation describes only the inspected rows. This is
/// neither execution authority nor proof that lowering preserved effects.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq)]
pub struct SynchronizationReport {
    pub rows: usize,        // Total rows visited across global and per-machine scans.
    pub obligations: usize, // Count of rows with a non-zero tag.
    pub first: Option<(usize, u8)>, // 1-based row index and tag of the first non-zero row.
}

impl SynchronizationReport {
    fn observe(&mut self, tag: u8) {
        self.rows += 1;
        if tag != 0 {
            self.obligations += 1;
            self.first.get_or_insert((self.rows, tag));
        }
    }
}

// Derived only from the receiving in-memory module. The report describes
// every row, while each admission policy retains its own first rejection.
#[derive(Debug, Default, Clone, Copy)]
pub(crate) struct ClosedSynchronization {
    pub report: SynchronizationReport,
    pub native: Option<(u64, u8)>,
    preparation: Option<(u64, u8)>,
    publication: Option<(u64, u8)>,
    registration_failure: Option<&'static str>,
}

impl ClosedSynchronization {
    pub fn inspect(module: &TerminalModule) -> Self {
        let root = preparation_root(module);
        let worker_count = if module.machines.len() >= 256 {
            worker_budget::current_workers().max(1)
        } else {
            1
        };
        let (inventory, local) = if worker_count > 1 {
            worker_budget::join(
                || HardwareInventory::inspect(module, Admission::Native),
                || {
                    let descriptors = &module.execution.callables.descriptors;
                    if descriptors.is_empty() {
                        false
                    } else {
                        let mut ids: Vec<_> =
                            module.machines.iter().map(|machine| machine.id).collect();
                        if !ids.is_sorted() {
                            ids.sort_unstable();
                        }
                        descriptors
                            .iter()
                            .all(|descriptor| ids.binary_search(&descriptor.machine).is_ok())
                    }
                },
            )
        } else {
            let inventory = HardwareInventory::inspect(module, Admission::Native);
            let local = {
                let descriptors = &module.execution.callables.descriptors;
                if descriptors.is_empty() {
                    false
                } else {
                    let mut ids: Vec<_> =
                        module.machines.iter().map(|machine| machine.id).collect();
                    if !ids.is_sorted() {
                        ids.sort_unstable();
                    }
                    descriptors
                        .iter()
                        .all(|descriptor| ids.binary_search(&descriptor.machine).is_ok())
                }
            };
            (inventory, local)
        };
        let same_root = root == module.entry;
        let caller = matches!(module.entry, Some(TargetMachineCallable::Machine(id)) if module.caller_owned_transfers(id));
        let transfer = std::sync::OnceLock::new();
        let get_transfer = || *transfer.get_or_init(|| caller || transfers::direct(module, &[]));
        let portable = std::sync::OnceLock::new();
        let get_portable = || *portable.get_or_init(|| transfers::portable_provider_calls(module));
        let dormant_crossings = std::sync::OnceLock::new();
        let get_dormant = || {
            *dormant_crossings
                .get_or_init(|| transfers::dormant_portable_provider_calls(module, module.entry))
        };
        let (native_providers, (pub_providers, prep_providers)) = if worker_count > 1 {
            worker_budget::join(
                || BoundaryProviderIndex::new(module, Admission::Native, inventory.interrupts),
                || {
                    worker_budget::join(
                        || {
                            BoundaryProviderIndex::new(
                                module,
                                Admission::Publication,
                                inventory.interrupts,
                            )
                        },
                        || {
                            (!same_root).then(|| {
                                BoundaryProviderIndex::new(
                                    module,
                                    Admission::Preparation,
                                    inventory.interrupts,
                                )
                            })
                        },
                    )
                },
            )
        } else {
            (
                BoundaryProviderIndex::new(module, Admission::Native, inventory.interrupts),
                (
                    BoundaryProviderIndex::new(
                        module,
                        Admission::Publication,
                        inventory.interrupts,
                    ),
                    (!same_root).then(|| {
                        BoundaryProviderIndex::new(
                            module,
                            Admission::Preparation,
                            inventory.interrupts,
                        )
                    }),
                ),
            )
        };

        let native_policy = SyncReviewPolicy {
            caller,
            interrupts: inventory.interrupts,
            callbacks: CallbackReview::Inventory(inventory.callbacks),
            checked_fences: true,
            admission: Admission::Native,
            providers: &native_providers,
        };
        let prep_policy = SyncReviewPolicy {
            caller,
            interrupts: inventory.interrupts,
            callbacks: CallbackReview::Inventory(inventory.callbacks),
            checked_fences: true,
            admission: Admission::Preparation,
            providers: &native_providers,
        };
        let pub_policy = SyncReviewPolicy {
            caller,
            interrupts: inventory.interrupts,
            callbacks: CallbackReview::Inventory(false),
            checked_fences: false,
            admission: Admission::Publication,
            providers: &pub_providers,
        };

        let mut result = Self::default();
        let mut observe_global = |row: SynchronizationRow| {
            if row == SynchronizationRow::Other(0) {
                result.report.rows += 1;
                return;
            }
            let tag = row.tag();
            result.report.observe(tag);
            if result.native.is_none()
                && !review_sync_row(module, None, row, &native_policy, get_portable, get_dormant)
            {
                result.native = Some((0, tag));
            }
            if same_root
                && result.preparation.is_none()
                && !review_sync_row(module, None, row, &prep_policy, get_portable, get_dormant)
            {
                result.preparation = Some((0, tag));
            }
            if same_root
                && result.publication.is_none()
                && !review_sync_row(module, None, row, &pub_policy, get_portable, get_dormant)
            {
                result.publication = Some((0, tag));
            }
        };
        emit_global_rows(
            module,
            module.entry,
            false,
            caller,
            get_transfer,
            &mut observe_global,
        );

        let ranges = weighted_sync_machine_ranges(&module.machines, worker_count);
        let inspect_range = |range: std::ops::Range<usize>| {
            let mut rows = 0usize;
            let mut obligations = 0usize;
            let mut first: Option<(usize, u8)> = None;
            let mut native_reject: Option<(u64, u8)> = None;
            let mut prep_reject: Option<(u64, u8)> = None;
            let mut pub_reject: Option<(u64, u8)> = None;
            for machine in &module.machines[range] {
                emit_machine_rows(
                    module,
                    machine,
                    false,
                    false,
                    || local,
                    get_transfer,
                    &mut |owner, row| {
                        rows += 1;
                        if row == SynchronizationRow::Other(0) {
                            return;
                        }
                        let tag = row.tag();
                        obligations += 1;
                        if first.is_none() {
                            first = Some((rows, tag));
                        }
                        if native_reject.is_none()
                            && !review_sync_row(
                                module,
                                Some(owner),
                                row,
                                &native_policy,
                                get_portable,
                                get_dormant,
                            )
                        {
                            native_reject = Some((owner.id.get(), tag));
                        }
                        if same_root
                            && prep_reject.is_none()
                            && !review_sync_row(
                                module,
                                Some(owner),
                                row,
                                &prep_policy,
                                get_portable,
                                get_dormant,
                            )
                        {
                            prep_reject = Some((owner.id.get(), tag));
                        }
                        if same_root
                            && pub_reject.is_none()
                            && !review_sync_row(
                                module,
                                Some(owner),
                                row,
                                &pub_policy,
                                get_portable,
                                get_dormant,
                            )
                        {
                            pub_reject = Some((owner.id.get(), tag));
                        }
                    },
                );
            }
            (
                rows,
                obligations,
                first,
                native_reject,
                prep_reject,
                pub_reject,
            )
        };
        let chunks: Vec<(
            usize,
            usize,
            Option<(usize, u8)>,
            Option<(u64, u8)>,
            Option<(u64, u8)>,
            Option<(u64, u8)>,
        )> = if worker_count > 1 && ranges.len() > 1 {
            terminal_semantics::ordered_work::map_batches(ranges, inspect_range)
        } else {
            ranges.into_iter().map(inspect_range).collect()
        };

        for (rows, obligations, first, native_reject, prep_reject, pub_reject) in chunks {
            let offset = result.report.rows;
            result.report.rows += rows;
            result.report.obligations += obligations;
            if result.report.first.is_none()
                && let Some((local_row, tag)) = first
            {
                result.report.first = Some((offset + local_row, tag));
            }
            if result.native.is_none() {
                result.native = native_reject;
            }
            if same_root && result.preparation.is_none() {
                result.preparation = prep_reject;
            }
            if same_root && result.publication.is_none() {
                result.publication = pub_reject;
            }
        }
        if !same_root {
            // Entryless components use a representative machine for membership.
            // Check every body under the portable publication policy before streaming.
            result.publication =
                admission::first_unreviewed_hardware_row(module, root, Admission::Publication);
            let providers = prep_providers.expect("initialized when root != entry");
            let prep_caller = matches!(root, Some(TargetMachineCallable::Machine(id)) if module.caller_owned_transfers(id));
            let prep_portable = std::sync::OnceLock::new();
            let get_prep_portable =
                || *prep_portable.get_or_init(|| transfers::portable_provider_calls(module));
            let prep_dormant = std::sync::OnceLock::new();
            let get_prep_dormant = || {
                *prep_dormant
                    .get_or_init(|| transfers::dormant_portable_provider_calls(module, root))
            };
            let separate_prep_policy = SyncReviewPolicy {
                caller: prep_caller,
                interrupts: inventory.interrupts,
                callbacks: CallbackReview::Inventory(inventory.callbacks),
                checked_fences: true,
                admission: Admission::Preparation,
                providers: &providers,
            };
            result.preparation = first_rejection(module, root, false, |machine, row| {
                if row == SynchronizationRow::Other(0) {
                    return None;
                }
                (!review_sync_row(
                    module,
                    machine,
                    row,
                    &separate_prep_policy,
                    get_prep_portable,
                    get_prep_dormant,
                ))
                .then(|| (machine.map_or(0, |body| body.id.get()), row.tag()))
            });
        }
        let rejection = [result.preparation, result.publication]
            .into_iter()
            .flatten()
            .find(|&(_, tag)| matches!(tag, 152 | 153));
        result.registration_failure = admission::registration_failure(module, rejection);
        result
    }

    pub fn admit_preparation(&self) -> Result<(), String> {
        admission_result(self.preparation, self.registration_failure)
    }

    pub fn admit_publication(&self) -> Result<(), String> {
        admission_result(self.publication, self.registration_failure)
    }
}

fn weighted_sync_machine_ranges(
    machines: &[terminal_psi::TerminalMachine],
    workers: usize,
) -> Vec<std::ops::Range<usize>> {
    const MAX_MACHINES_PER_CHUNK: usize = 256;
    if machines.is_empty() {
        return Vec::new();
    }
    let machine_weight = |machine: &terminal_psi::TerminalMachine| -> usize {
        let ops: usize = machine
            .blocks
            .iter()
            .map(|block| block.operations.len())
            .sum();
        1usize
            .saturating_add(machine.blocks.len())
            .saturating_add(ops)
    };
    let target_chunks = workers.saturating_mul(4).clamp(1, machines.len());
    let total_weight: usize = machines.iter().map(machine_weight).sum();
    let target_weight = total_weight.div_ceil(target_chunks).max(1);
    let mut ranges = Vec::with_capacity(target_chunks + 4);
    let mut start = 0usize;
    while start < machines.len() {
        let mut end = start;
        let mut weight = 0usize;
        while end < machines.len() && (end - start) < MAX_MACHINES_PER_CHUNK {
            let item = machine_weight(&machines[end]);
            if end > start && weight.saturating_add(item) > target_weight {
                break;
            }
            weight = weight.saturating_add(item);
            end += 1;
            if weight >= target_weight {
                break;
            }
        }
        ranges.push(start..end);
        start = end;
    }
    ranges
}

/// Flat read-only index for `local_provider_choice` avoiding O(N^2) linear
/// scans over `provider_candidates` and `boundary_machines`. Fails closed when
/// either table is unsorted or contains duplicate canonical keys.
struct BoundaryProviderIndex {
    canonical_tables: bool,
    admission: Admission,
    interrupts: bool,
    verdicts: std::sync::Arc<[std::sync::atomic::AtomicU8]>, // 0 = unchecked, 1 = false, 2 = true.
    // Boundary slots owned by each service, in row `service_id - 1`; `None` when
    // the module is small or its service IDs are too sparse to index.
    service_boundaries: Option<std::sync::Arc<arena::CsrTable<u32>>>,
}

fn index_service_boundaries(module: &TerminalModule) -> Option<arena::CsrTable<u32>> {
    let boundaries = &module.interfaces.boundary_machines;
    let max_service_id = module
        .interfaces
        .services
        .iter()
        .map(|service| service.id.get())
        .max()
        .filter(|&id| id <= 65_536)?;
    if boundaries.len() < 8 {
        return None;
    }
    // A service outside the declared range owns no row, as in the linear scan.
    let owned = || {
        boundaries
            .iter()
            .zip(0u32..)
            .filter_map(|(boundary, slot)| {
                let service = boundary.owning_service?.get();
                (service <= max_service_id).then_some(((service - 1) as u32, slot))
            })
    };
    let mut builder = arena::CsrBuilder::new(max_service_id as u32);
    for (service, _) in owned() {
        builder.count(service).ok()?;
    }
    let mut fill = builder.start_fill().ok()?;
    for (service, slot) in owned() {
        fill.push(service, slot).ok()?;
    }
    fill.finish().ok()
}

impl BoundaryProviderIndex {
    fn new(module: &TerminalModule, admission: Admission, interrupts: bool) -> Self {
        let boundaries = &module.interfaces.boundary_machines;
        let boundary_ids_canonical = boundaries.windows(2).all(|pair| pair[0].id < pair[1].id);
        let candidates_canonical = module
            .interfaces
            .provider_candidates
            .windows(2)
            .all(|pair| {
                let key = |candidate: &terminal_psi::ProviderCandidateConformance| {
                    (
                        candidate.boundary,
                        module.identities.text(candidate.provider_identity),
                        module
                            .identities
                            .text(candidate.provider_declaration.identity()),
                        module.identities.text(candidate.candidate_identity),
                        candidate.candidate,
                    )
                };
                key(&pair[0]) < key(&pair[1])
            });
        let canonical_tables = boundary_ids_canonical && candidates_canonical;
        let verdicts = (0..boundaries.len())
            .map(|_| std::sync::atomic::AtomicU8::new(0))
            .collect::<Vec<_>>()
            .into();
        Self {
            canonical_tables,
            admission,
            interrupts,
            verdicts,
            service_boundaries: index_service_boundaries(module).map(std::sync::Arc::new),
        }
    }

    fn boundary_slot(&self, module: &TerminalModule, id: BoundaryMachineId) -> Option<usize> {
        if !self.canonical_tables {
            return None;
        }
        module
            .interfaces
            .boundary_machines
            .binary_search_by_key(&id, |row| row.id)
            .ok()
    }

    fn has_local_candidate(&self, module: &TerminalModule, id: BoundaryMachineId) -> bool {
        if !self.canonical_tables {
            return false;
        }
        let candidates = &module.interfaces.provider_candidates;
        let start = candidates.partition_point(|candidate| candidate.boundary < id);
        let end = start + candidates[start..].partition_point(|candidate| candidate.boundary == id);
        let slice = &candidates[start..end];
        if slice.is_empty() {
            return false;
        }
        slice
            .iter()
            .all(|candidate| module.machine(candidate.candidate).is_some())
    }

    fn check(&self, module: &TerminalModule, id: BoundaryMachineId) -> bool {
        use std::sync::atomic::Ordering;
        use terminal_semantics::descriptor_results::selected_checked_provider_body;
        let Some(slot) = self.boundary_slot(module, id) else {
            return false;
        };
        let boundary = &module.interfaces.boundary_machines[slot];
        if boundary.published_synchronous_entries.is_empty() {
            return false;
        }
        if self.interrupts
            && module
                .interfaces
                .installed_interrupt_registrations
                .iter()
                .any(|registration| {
                    registration.registrar_boundary == boundary.id
                        && selected_checked_provider_body(module, boundary)
                            == Some(registration.machine)
                        && module.boundary_machine(registration.installer).is_some_and(
                            |installer| {
                                installer.published_synchronous_entries
                                    == boundary.published_synchronous_entries
                            },
                        )
                })
        {
            return true;
        }
        match self.verdicts[slot].load(Ordering::Relaxed) {
            1 => return false,
            2 => return true,
            _ => {}
        }
        let mut visited = Vec::new();
        let mut visiting = Vec::new();
        let ok = self.visit_entry(module, slot, &mut visited, &mut visiting);
        self.verdicts[slot].store(if ok { 2 } else { 1 }, Ordering::Relaxed);
        ok
    }

    fn local_ok(
        &self,
        module: &TerminalModule,
        requirement: &terminal_psi::BoundaryMachineDeclaration,
    ) -> bool {
        use terminal_semantics::descriptor_results::selected_checked_provider_bodies;
        if self.admission == Admission::Native {
            return selected_checked_provider_bodies(module, requirement)
                .is_some_and(|bodies| !bodies.is_empty());
        }
        self.has_local_candidate(module, requirement.id)
            && matches!(
                requirement
                    .declaration
                    .as_ref()
                    .map(|callable| &callable.execution),
                Some(terminal_psi::CheckedBoundaryExecution::Provider)
            )
    }

    fn visit_entry(
        &self,
        module: &TerminalModule,
        slot: usize,
        visited: &mut Vec<usize>,
        visiting: &mut Vec<usize>,
    ) -> bool {
        use std::sync::atomic::Ordering;
        match self.verdicts[slot].load(Ordering::Relaxed) {
            1 => return false,
            2 => return true,
            _ => {}
        }
        if visited.contains(&slot) {
            return true;
        }
        let requirement = &module.interfaces.boundary_machines[slot];
        if visiting.contains(&slot) || !self.local_ok(module, requirement) {
            return false;
        }
        visiting.push(slot);
        let boundaries = &module.interfaces.boundary_machines;
        let ok = requirement
            .published_synchronous_entries
            .iter()
            .all(|&service| {
                if module.service(service).is_none() {
                    return false;
                }
                if let Some(owned) = &self.service_boundaries {
                    let row = u32::try_from(service.get() - 1)
                        .ok()
                        .and_then(|row| owned.get(row));
                    return row
                        .into_iter()
                        .flatten()
                        .all(|&child| self.visit_entry(module, child as usize, visited, visiting));
                }
                boundaries
                    .iter()
                    .enumerate()
                    .filter(|(_, child)| child.owning_service == Some(service))
                    .all(|(child_slot, _)| self.visit_entry(module, child_slot, visited, visiting))
            });
        visiting.pop();
        if ok {
            visited.push(slot);
        }
        ok
    }
}

struct SyncReviewPolicy<'a> {
    caller: bool,
    interrupts: bool,
    callbacks: CallbackReview,
    checked_fences: bool,
    admission: Admission,
    providers: &'a BoundaryProviderIndex,
}

fn review_sync_row(
    module: &TerminalModule,
    machine: Option<&terminal_psi::TerminalMachine>,
    row: SynchronizationRow,
    policy: &SyncReviewPolicy<'_>,
    portable: impl FnOnce() -> bool,
    dormant_crossings: impl FnOnce() -> bool,
) -> bool {
    let SyncReviewPolicy {
        caller,
        interrupts,
        ref callbacks,
        checked_fences,
        admission,
        providers,
    } = *policy;
    match row {
        SynchronizationRow::ProcessExit(id) => reviewed_boundary(module, id, false),
        SynchronizationRow::BoundaryCall(id) => {
            reviewed_boundary(module, id, interrupts)
                || providers.check(module, id)
                || (admission != Admission::Native && open_service_contract(module, id))
                || (module.activation_operation(id).is_some() && portable())
                || (module.activation_operation(id).is_some() && caller)
        }
        SynchronizationRow::Other(152)
            if interrupts || matches!(callbacks, CallbackReview::Inventory(true)) =>
        {
            true
        }
        SynchronizationRow::Other(153) if interrupts => true,
        SynchronizationRow::Fence(_) => {
            checked_fences
                && machine.is_some_and(|body| {
                    body.declaration.as_ref().is_some_and(|declaration| {
                        declaration.contract != [0; 32]
                            && module
                                .identities
                                .text(declaration.semantic_declaration)
                                .is_some_and(|name| !name.is_empty())
                            && module
                                .execution
                                .callables
                                .machine_envelope(body.id)
                                .is_some_and(|envelope| {
                                    envelope.blocks == declaration.published_may_block
                                        && envelope.suspends == declaration.published_may_suspend
                                        && envelope.service_reach == body.published_service_ceiling
                                })
                    })
                })
        }
        SynchronizationRow::Other(_)
        | SynchronizationRow::AddressBorrow
        | SynchronizationRow::MutabilityUpgrade
        | SynchronizationRow::MayBlock
        | SynchronizationRow::CallerTransfer
        | SynchronizationRow::Atomic(_)
        | SynchronizationRow::CatalogCall => {
            reviewed_for_publication(row)
                || (matches!(row, SynchronizationRow::Other(121 | 122)) && portable())
                || (row == SynchronizationRow::Other(121) && dormant_crossings())
        }
    }
}

impl crate::ClosedTerminalModule {
    /// Print the full projection for an independent compatibility check.
    /// One byte per observed row, in traversal order, with no guest text.
    pub fn synchronization_projection(&self) -> String {
        use std::fmt::Write as _;
        let summary = self.synchronization_report();
        let (row, tag) = summary.first.unwrap_or_default();
        let mut line = format!(
            "psisync-v6.1 report rows={} obligations={} first_row={row} first_tag={tag}",
            summary.rows, summary.obligations
        );
        // Keep the descriptor order, including repeated targets. The
        // verifier compares it to the installed catalog before replay.
        let mut map = String::new();
        let mut computed = false;
        let mut layout = String::new();
        let mut slots = String::new();
        let mut exits = String::new();
        let mut last = None;
        visit(self.module(), |owner, row| {
            if let Some(machine) = owner
                && last != Some(machine.id)
            {
                let sep = if last.is_some() { "," } else { " layout=" };
                write!(layout, "{sep}{}:{}", machine.id.get(), map.len() / 2).unwrap();
                for call in machine.module_invocations() {
                    write!(layout, ":{}", call.inputs.callee.get()).unwrap();
                }
                last = Some(machine.id);
            }
            if let Some((id, exit)) = row.boundary_slot() {
                let sep = if slots.is_empty() { " slots=" } else { "," };
                write!(slots, "{sep}{id}:{}", u8::from(exit)).unwrap();
            }
            if let SynchronizationRow::ProcessExit(id) = row {
                let sep = if exits.is_empty() { " exits=" } else { "," };
                // Zero cannot be a requirement. Keep invalid sites visible.
                let requirement = row
                    .exit_requirement(self.module())
                    .map_or(0, |exit_requirement| exit_requirement.get());
                write!(exits, "{sep}{}:{requirement}", id.get()).unwrap();
            }
            computed |= row == SynchronizationRow::CatalogCall;
            write!(map, "{:02x}", row.tag()).unwrap();
        });
        line.push_str(&layout);
        line.push_str(&slots);
        if !slots.is_empty() {
            let mut sep = " offers=";
            for row in &self.module().interfaces.provider_candidates {
                write!(line, "{sep}{}:{}", row.boundary.get(), row.candidate.get()).unwrap();
                sep = ",";
            }
        }
        line.push_str(&exits);
        if computed {
            let mut sep = " catalog=";
            for descriptor in &self.module().execution.callables.descriptors {
                write!(line, "{sep}{}", descriptor.machine.get()).unwrap();
                sep = ",";
            }
        }
        line.push_str(" map=");
        line.push_str(&map);
        line
    }

    /// Project the control instruction at each position of the ordinary
    /// synchronization report. No source names or guest strings appear here.
    /// A question mark keeps a site outside the checked cursor profile.
    pub fn synchronization_control(&self) -> String {
        use std::fmt::Write as _;
        let mut out = String::from("psi control-v1 ");
        for (machine_index, machine) in self.module().machines.iter().enumerate() {
            if machine_index != 0 {
                out.push(';');
            }
            write!(out, "{}:{}:", machine.id.get(), machine.entry.get()).unwrap();
            if machine.published_may_suspend
                || machine.declared_must_block
                || machine.declared_must_suspend
            {
                out.push('?');
            } else {
                out.push(if machine.published_may_block {
                    '1'
                } else {
                    '0'
                });
            }
            for block in &machine.blocks {
                write!(out, "/{}", block.id.get()).unwrap();
                for instruction in &block.operations {
                    out.push(',');
                    if instruction.suspension_crossing.is_some() {
                        out.push('?');
                    } else if let Some(call) = instruction.module_invocation() {
                        // Crash buckets contain predicates, not executable
                        // handlers. A failed call is a terminal error. The
                        // successful edge still names this exact callee.
                        write!(out, "c:{}", call.callee.get()).unwrap();
                    } else {
                        match operation(&instruction.kind) {
                            SynchronizationRow::Other(0) => out.push('l'),
                            SynchronizationRow::BoundaryCall(id) => {
                                write!(out, "b:{}", id.get()).unwrap()
                            }
                            row @ SynchronizationRow::Atomic(_) => {
                                write!(out, "e:{}", row.tag()).unwrap()
                            }
                            SynchronizationRow::Other(_)
                            | SynchronizationRow::AddressBorrow
                            | SynchronizationRow::MutabilityUpgrade
                            | SynchronizationRow::MayBlock
                            | SynchronizationRow::CallerTransfer
                            | SynchronizationRow::Fence(_)
                            | SynchronizationRow::CatalogCall
                            | SynchronizationRow::ProcessExit(_) => out.push('?'),
                        }
                    }
                }
                out.push(',');
                control_terminator(&mut out, block);
            }
        }
        out
    }
}

// Local disposal may fail, but cannot invoke another machine. A cleanup
// with a nested call requires its own continuation before we can admit it.
fn control_terminator(output_text: &mut String, block: &terminal_psi::Block) {
    use std::fmt::Write as _;
    use terminal_psi::TerminalAffineCleanupAction as Cleanup;
    if block.assembly_exit.is_some()
        || block.terminator.cleanup_rosters().any(|(_, actions)| {
            actions.iter().any(|action| match action {
                Cleanup::InvokeOwned(_) => true,
                Cleanup::RetireHome(_) | Cleanup::DiscardRoot(_) | Cleanup::DiscardResidual(_) => {
                    false
                }
            })
        })
    {
        output_text.push('?');
        return;
    }
    match &block.terminator {
        Terminator::Jump { edge, target, .. } => {
            write!(output_text, "j:{}:{}", edge.get(), target.get()).unwrap()
        }
        Terminator::Conditional {
            when_true: yes,
            when_false: no,
            ..
        } => write!(
            output_text,
            "q:{}:{}:{}:{}",
            yes.edge.get(),
            yes.target.get(),
            no.edge.get(),
            no.target.get()
        )
        .unwrap(),
        Terminator::StructuralCase { cases, .. } => {
            output_text.push('s');
            for arm in cases {
                write!(output_text, ":{}:{}", arm.edge.get(), arm.target.get()).unwrap();
            }
        }
        Terminator::Return { .. } | Terminator::ReturnStructural { .. } => output_text.push('r'),
        Terminator::ReturnUnit { .. } => output_text.push('u'),
        Terminator::Crash { .. } => output_text.push('a'),
        Terminator::ExternalCompletion {
            kind: ExternalCompletionKind::ProcessExit,
            boundary,
            ..
        } => write!(output_text, "x:{}", boundary.get()).unwrap(),
        Terminator::PrivilegeExit { .. }
        | Terminator::EliminateEmpty { .. }
        | Terminator::InvokeNoNormal { .. } => output_text.push('?'),
    }
}

/// Only a may-block declaration can be discharged by inspecting all
/// dispatch sites. A suspension or a must-block claim is a distinct row.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SynchronizationRow {
    Other(u8),
    AddressBorrow,
    MutabilityUpgrade,
    MayBlock,
    CallerTransfer,
    Atomic(AtomicAccessEvent),
    Fence(terminal_psi::FenceOrdering),
    CatalogCall,
    BoundaryCall(BoundaryMachineId),
    ProcessExit(BoundaryMachineId),
}

impl SynchronizationRow {
    /// The executable identifies the requirement, the installer its implementation.
    pub fn boundary_slot(self) -> Option<(u64, bool)> {
        match self {
            Self::BoundaryCall(id) => Some((id.get(), false)),
            Self::ProcessExit(id) => Some((id.get(), true)),
            Self::Other(_)
            | Self::AddressBorrow
            | Self::MutabilityUpgrade
            | Self::MayBlock
            | Self::CallerTransfer
            | Self::Atomic(_)
            | Self::Fence(_)
            | Self::CatalogCall => None,
        }
    }

    /// A sealed primitive has its own callable ID. Its host grant belongs
    /// to the public requirement validated by the closed module.
    pub fn exit_requirement(self, module: &TerminalModule) -> Option<BoundaryMachineId> {
        let Self::ProcessExit(id) = self else {
            return None;
        };
        let site = module.boundary_machine(id)?;
        let requirement = site.external_completion_requirement();
        let public = module.boundary_machine(requirement)?;
        let exit = terminal_psi::BoundaryCompletion::External(ExternalCompletionKind::ProcessExit);
        (site.completion == exit
            && public.completion == exit
            && public.external_completion_requirement() == requirement)
            .then_some(requirement)
    }

    // @Volatile: tag numbers are part of the `psisync-v6.1` projection wire
    // string and admission predicates (`reviewed`, `reviewed_for_publication`,
    // `review_inventory`, `first_unreviewed_with`).
    pub fn tag(self) -> u8 {
        match self {
            Self::Other(code) => code,
            Self::AddressBorrow => 77,
            Self::MutabilityUpgrade => 78,
            Self::MayBlock => 121,
            Self::CallerTransfer => 127,
            Self::CatalogCall => 111,
            Self::Fence(_) => 76,
            Self::Atomic(event) => match event {
                AtomicAccessEvent::Load { .. } => 71,
                AtomicAccessEvent::Store { .. } => 72,
                AtomicAccessEvent::Swap { .. } => 73,
                AtomicAccessEvent::CompareExchange { .. }
                | AtomicAccessEvent::CompareExchangeOnce { .. } => 74,
                AtomicAccessEvent::ReadModifyWrite { .. } => 75,
            },
            Self::BoundaryCall(_) | Self::ProcessExit(_) => 38,
        }
    }
}

// Boundary calls share the same wire tag. Classify the declaration as well
// so activation, interrupts and reentry cannot hide behind an ordinary call.
fn reviewed_boundary(module: &TerminalModule, id: BoundaryMachineId, interrupts: bool) -> bool {
    use terminal_psi::CheckedBoundaryExecution::*;
    let Some(decl) = module.boundary_machine(id) else {
        return false;
    };
    let reentrant = !decl.published_synchronous_entries.is_empty();
    // A requirement without a checked callable cannot select a sealed operation.
    // Its actual supply still needs independent installation admission.
    let Some(callable) = &decl.declaration else {
        return !reentrant;
    };
    match callable.execution {
        // Installation selects local validation and work helpers. No other
        // interrupt primitive may introduce synchronous entries.
        StaticInterruptInstall => interrupts,
        _ if reentrant => false,
        OwnedActivation(_) => false,
        StaticInterruptContext
        | StaticInterruptBeginCompletion
        | StaticInterruptFinishCompletion
        | StaticInterruptArrivalFrame => interrupts,
        Provider
        | NumericPrimitive
        | LayoutTargetFacts
        | HostedPrimitive { .. }
        | AccessView
        | CoreResident(_)
        | CoreResidentPinnedFieldMut { .. }
        | CoreEach(_)
        | AlphaConsoleReadByte
        | AlphaConsoleWriteByte => true,
    }
}

fn reviewed(row: SynchronizationRow) -> bool {
    match row {
        SynchronizationRow::Other(0) | SynchronizationRow::MutabilityUpgrade => true,
        SynchronizationRow::AddressBorrow => false,
        SynchronizationRow::MayBlock => true,
        SynchronizationRow::CallerTransfer => true,
        SynchronizationRow::Atomic(_) => true,
        SynchronizationRow::Fence(_) => false,
        SynchronizationRow::CatalogCall => true,
        SynchronizationRow::BoundaryCall(_) => true,
        SynchronizationRow::ProcessExit(_) => true,
        SynchronizationRow::Other(_) => false,
    }
}

fn reviewed_for_publication(row: SynchronizationRow) -> bool {
    reviewed(row)
        || matches!(
            row,
            SynchronizationRow::AddressBorrow | SynchronizationRow::Other(141 | 142)
        )
}

/// An uninstalled portable module can describe an open service contract.
/// No body has been supplied. Preserve each synchronous entry as a concrete
/// obligation and require its exact checked callable envelope. A partially
/// installed module must instead pass the provider choice checks below.
fn open_service_contract(module: &TerminalModule, id: BoundaryMachineId) -> bool {
    let interfaces = &module.interfaces;
    if !interfaces.provider_candidates.is_empty()
        || !interfaces.provider_selections.is_empty()
        || !interfaces.external_providers.is_empty()
        || !interfaces.boundary_application_candidates.is_empty()
        || !interfaces.callback_applications.is_empty()
        || !interfaces.installed_interrupt_registrations.is_empty()
        || !interfaces.calling_abi_signatures.is_empty()
    {
        return false;
    }
    let Some(requirement) = module.boundary_machine(id) else {
        return false;
    };
    let Some(callable) = &requirement.declaration else {
        return false;
    };
    let Some(envelope) = module.execution.callables.boundary_envelope(id) else {
        return false;
    };
    let entries = &requirement.published_synchronous_entries;
    let known = |service| {
        module
            .service(service)
            .and_then(|row| module.identities.text(row.identity))
            .is_some_and(|name| !name.is_empty())
    };
    requirement.role == terminal_psi::BoundaryDeclarationRole::Callable
        && callable.execution == terminal_psi::CheckedBoundaryExecution::Provider
        && callable.service_declaration != [0; 32]
        && callable.source.contract != [0; 32]
        && !callable.source.published_may_suspend
        && !callable.source.published_may_block
        && !envelope.suspends
        && !envelope.blocks
        && requirement.owning_service.is_some_and(known)
        && !entries.is_empty()
        && entries.windows(2).all(|pair| pair[0] < pair[1])
        && entries.iter().copied().all(known)
        && envelope.service_reach == requirement.published_service_ceiling
        && envelope.invocations.iter().cloned().eq(entries
            .iter()
            .copied()
            .map(terminal_psi::TerminalCallableInvocation::Service))
}

/// Portable publication scans all local candidates. Native lowering also
/// requires every target in the module to resolve uniquely to a checked local
/// selection with no competing external provider. Neither screen grants
/// permission to execute a provider in the interpreter.
fn local_provider_choice(
    module: &TerminalModule,
    id: BoundaryMachineId,
    admission: Admission,
    interrupts: bool,
) -> bool {
    use terminal_semantics::descriptor_results::{
        selected_checked_provider_bodies, selected_checked_provider_body,
    };
    let Some(boundary) = module.boundary_machine(id) else {
        return false;
    };
    if boundary.published_synchronous_entries.is_empty() {
        return false;
    }
    // A registrar forwards its synchronous calls to the validator and work
    // chosen at the installation site. Those helpers have no separate
    // provider rows. Require the same caller, requirement and entry set.
    if interrupts
        && module
            .interfaces
            .installed_interrupt_registrations
            .iter()
            .any(|registration| {
                registration.registrar_boundary == id
                    && selected_checked_provider_body(module, boundary)
                        == Some(registration.machine)
                    && module
                        .boundary_machine(registration.installer)
                        .is_some_and(|installer| {
                            installer.published_synchronous_entries
                                == boundary.published_synchronous_entries
                        })
            })
    {
        return true;
    }
    let local = |requirement: &terminal_psi::BoundaryMachineDeclaration| {
        if admission == Admission::Native {
            return selected_checked_provider_bodies(module, requirement)
                .is_some_and(|bodies| !bodies.is_empty());
        }
        let mut found = false;
        for candidate in &module.interfaces.provider_candidates {
            if candidate.boundary == requirement.id {
                if module.machine(candidate.candidate).is_none() {
                    return false;
                }
                found = true;
            }
        }
        found
            && matches!(
                requirement
                    .declaration
                    .as_ref()
                    .map(|callable| &callable.execution),
                Some(terminal_psi::CheckedBoundaryExecution::Provider)
            )
    };
    // Walk transitive synchronous entries fail-closed: every reachable
    // requirement must be a local checked provider and the graph must be acyclic.
    let mut visited = Vec::new();
    let mut visiting = Vec::new();
    fn visit_entries(
        module: &TerminalModule,
        requirement: &terminal_psi::BoundaryMachineDeclaration,
        local: &impl Fn(&terminal_psi::BoundaryMachineDeclaration) -> bool,
        visited: &mut Vec<BoundaryMachineId>,
        visiting: &mut Vec<BoundaryMachineId>,
    ) -> bool {
        if visited.contains(&requirement.id) {
            return true;
        }
        if visiting.contains(&requirement.id) || !local(requirement) {
            return false;
        }
        visiting.push(requirement.id);
        let ok = requirement
            .published_synchronous_entries
            .iter()
            .all(|&service| {
                module.service(service).is_some()
                    && module
                        .interfaces
                        .boundary_machines
                        .iter()
                        .filter(|child| child.owning_service == Some(service))
                        .all(|child| visit_entries(module, child, local, visited, visiting))
            });
        visiting.pop();
        if ok {
            visited.push(requirement.id);
        }
        ok
    }
    visit_entries(module, boundary, &local, &mut visited, &mut visiting)
}
