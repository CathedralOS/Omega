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

mod interrupts;
mod transfers;
pub use transfers::dormant_portable_provider_calls;
pub(super) use transfers::review_build_waits;

use semantic_vocabulary::{BoundaryMachineId, ExternalCompletionKind};
use terminal_psi::{
    AtomicAccessEvent, OperationKind, TargetMachineCallable, TerminalModule, Terminator,
};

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
}

impl ClosedSynchronization {
    pub fn inspect(module: &TerminalModule) -> Self {
        let root = preparation_root(module);
        let inventory = HardwareInventory::inspect(module, Admission::Native);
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
        let native_providers =
            BoundaryProviderIndex::new(module, Admission::Native, inventory.interrupts);
        let pub_providers =
            BoundaryProviderIndex::new(module, Admission::Publication, inventory.interrupts);
        let prep_providers = (!same_root).then(|| {
            BoundaryProviderIndex::new(module, Admission::Preparation, inventory.interrupts)
        });

        let local = {
            let descriptors = &module.execution.callables.descriptors;
            if descriptors.is_empty() {
                false
            } else {
                let mut ids: Vec<_> = module.machines.iter().map(|machine| machine.id).collect();
                if !ids.is_sorted() {
                    ids.sort_unstable();
                }
                descriptors
                    .iter()
                    .all(|descriptor| ids.binary_search(&descriptor.machine).is_ok())
            }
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
                && !review_sync_row(
                    module,
                    caller,
                    None,
                    row,
                    inventory.interrupts,
                    CallbackReview::Inventory(inventory.callbacks),
                    true,
                    Admission::Native,
                    &native_providers,
                    get_portable,
                    get_dormant,
                )
            {
                result.native = Some((0, tag));
            }
            if same_root
                && result.preparation.is_none()
                && !review_sync_row(
                    module,
                    caller,
                    None,
                    row,
                    inventory.interrupts,
                    CallbackReview::Inventory(inventory.callbacks),
                    true,
                    Admission::Preparation,
                    &native_providers,
                    get_portable,
                    get_dormant,
                )
            {
                result.preparation = Some((0, tag));
            }
            if result.publication.is_none()
                && !review_sync_row(
                    module,
                    caller,
                    None,
                    row,
                    inventory.interrupts,
                    CallbackReview::Inventory(false),
                    true,
                    Admission::Publication,
                    &pub_providers,
                    get_portable,
                    get_dormant,
                )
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

        let ranges = weighted_sync_machine_ranges(&module.machines, 1);
        let chunks: Vec<(
            usize,
            usize,
            Option<(usize, u8)>,
            Option<(u64, u8)>,
            Option<(u64, u8)>,
            Option<(u64, u8)>,
        )> = ranges
            .into_iter()
            .map(|range| {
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
                                    caller,
                                    Some(owner),
                                    row,
                                    inventory.interrupts,
                                    CallbackReview::Inventory(inventory.callbacks),
                                    true,
                                    Admission::Native,
                                    &native_providers,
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
                                    caller,
                                    Some(owner),
                                    row,
                                    inventory.interrupts,
                                    CallbackReview::Inventory(inventory.callbacks),
                                    true,
                                    Admission::Preparation,
                                    &native_providers,
                                    get_portable,
                                    get_dormant,
                                )
                            {
                                prep_reject = Some((owner.id.get(), tag));
                            }
                            if pub_reject.is_none()
                                && !review_sync_row(
                                    module,
                                    caller,
                                    Some(owner),
                                    row,
                                    inventory.interrupts,
                                    CallbackReview::Inventory(false),
                                    true,
                                    Admission::Publication,
                                    &pub_providers,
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
            })
            .collect();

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
            if result.publication.is_none() {
                result.publication = pub_reject;
            }
        }
        if !same_root {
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
            result.preparation = first_rejection(module, root, false, |machine, row| {
                if row == SynchronizationRow::Other(0) {
                    return None;
                }
                (!review_sync_row(
                    module,
                    prep_caller,
                    machine,
                    row,
                    inventory.interrupts,
                    CallbackReview::Inventory(inventory.callbacks),
                    true,
                    Admission::Preparation,
                    &providers,
                    get_prep_portable,
                    get_prep_dormant,
                ))
                .then(|| (machine.map_or(0, |body| body.id.get()), row.tag()))
            });
        }
        result
    }

    pub fn admit_preparation(&self) -> Result<(), String> {
        admission_result(self.preparation)
    }

    pub fn admit_publication(&self) -> Result<(), String> {
        admission_result(self.publication)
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
/// scans over `provider_candidates` and `boundary_machines`.
struct BoundaryProviderIndex {
    candidates_sorted: bool,
    boundary_ids_sorted: bool,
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
        let candidates_sorted = module
            .interfaces
            .provider_candidates
            .windows(2)
            .all(|pair| pair[0].boundary <= pair[1].boundary);
        let boundary_ids_sorted = boundaries.windows(2).all(|pair| pair[0].id < pair[1].id);
        let verdicts = (0..boundaries.len())
            .map(|_| std::sync::atomic::AtomicU8::new(0))
            .collect::<Vec<_>>()
            .into();
        Self {
            candidates_sorted,
            boundary_ids_sorted,
            admission,
            interrupts,
            verdicts,
            service_boundaries: index_service_boundaries(module).map(std::sync::Arc::new),
        }
    }

    fn boundary_slot(&self, module: &TerminalModule, id: BoundaryMachineId) -> Option<usize> {
        let boundaries = &module.interfaces.boundary_machines;
        if self.boundary_ids_sorted {
            boundaries.binary_search_by_key(&id, |row| row.id).ok()
        } else {
            boundaries.iter().position(|row| row.id == id)
        }
    }

    fn has_local_candidate(&self, module: &TerminalModule, id: BoundaryMachineId) -> bool {
        let candidates = &module.interfaces.provider_candidates;
        let slice = if self.candidates_sorted {
            let start = candidates.partition_point(|candidate| candidate.boundary < id);
            let end =
                start + candidates[start..].partition_point(|candidate| candidate.boundary == id);
            &candidates[start..end]
        } else {
            candidates.as_slice()
        };
        let mut found = false;
        for candidate in slice {
            if candidate.boundary == id {
                if module.machine(candidate.candidate).is_none() {
                    return false;
                }
                found = true;
            }
        }
        found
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

#[allow(clippy::too_many_arguments)]
fn review_sync_row(
    module: &TerminalModule,
    caller: bool,
    machine: Option<&terminal_psi::TerminalMachine>,
    row: SynchronizationRow,
    interrupts: bool,
    callbacks: CallbackReview,
    checked_fences: bool,
    admission: Admission,
    providers: &BoundaryProviderIndex,
    portable: impl FnOnce() -> bool,
    dormant_crossings: impl FnOnce() -> bool,
) -> bool {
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
fn control_terminator(out: &mut String, block: &terminal_psi::Block) {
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
        out.push('?');
        return;
    }
    match &block.terminator {
        Terminator::Jump { edge, target, .. } => {
            write!(out, "j:{}:{}", edge.get(), target.get()).unwrap()
        }
        Terminator::Conditional {
            when_true: yes,
            when_false: no,
            ..
        } => write!(
            out,
            "q:{}:{}:{}:{}",
            yes.edge.get(),
            yes.target.get(),
            no.edge.get(),
            no.target.get()
        )
        .unwrap(),
        Terminator::StructuralCase { cases, .. } => {
            out.push('s');
            for arm in cases {
                write!(out, ":{}:{}", arm.edge.get(), arm.target.get()).unwrap();
            }
        }
        Terminator::Return { .. } | Terminator::ReturnStructural { .. } => out.push('r'),
        Terminator::ReturnUnit { .. } => out.push('u'),
        Terminator::Crash { .. } => out.push('a'),
        Terminator::ExternalCompletion {
            kind: ExternalCompletionKind::ProcessExit,
            boundary,
            ..
        } => write!(out, "x:{}", boundary.get()).unwrap(),
        Terminator::PrivilegeExit { .. }
        | Terminator::EliminateEmpty { .. }
        | Terminator::InvokeNoNormal { .. } => out.push('?'),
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

#[derive(Clone, Copy, PartialEq, Eq)]
enum Admission {
    Native,
    Publication,
    Cohort,
    Preparation,
}

fn first_unreviewed_hardware_row(
    module: &TerminalModule,
    root: Option<TargetMachineCallable>,
    admission: Admission,
) -> Option<(u64, u8)> {
    let inventory = HardwareInventory::inspect(module, admission);
    let review = inventory.review(module, root, admission);
    first_rejection(module, root, false, move |machine, row| {
        if row == SynchronizationRow::Other(0) {
            return None;
        }
        review(machine, row)
    })
}

struct HardwareInventory {
    interrupts: bool,
    callbacks: bool,
}

impl HardwareInventory {
    fn inspect(module: &TerminalModule, admission: Admission) -> Self {
        let interrupts = interrupts::reviewed(module);
        let callbacks = admission != Admission::Publication
            && module
                .interfaces
                .installed_interrupt_registrations
                .is_empty()
            && (!module.interfaces.callback_applications.is_empty() || has_registrar(module))
            && review_registrations(module).is_ok();
        Self {
            interrupts,
            callbacks,
        }
    }

    fn review(
        &self,
        module: &TerminalModule,
        root: Option<TargetMachineCallable>,
        admission: Admission,
    ) -> impl Fn(Option<&terminal_psi::TerminalMachine>, SynchronizationRow) -> Option<(u64, u8)>
    {
        let Self {
            interrupts,
            callbacks,
        } = *self;
        let portable = std::cell::LazyCell::new(move || {
            admission != Admission::Native && transfers::portable_provider_calls(module)
        });
        let dormant_crossings = std::cell::LazyCell::new(move || {
            admission == Admission::Native
                && transfers::dormant_portable_provider_calls(module, root)
        });
        review_rows(
            module,
            root,
            move |row| {
                if let SynchronizationRow::BoundaryCall(id) = row {
                    local_provider_choice(module, id, admission, interrupts)
                        || (admission != Admission::Native && open_service_contract(module, id))
                        || (module.activation_operation(id).is_some() && *portable)
                } else {
                    reviewed_for_publication(row)
                        || (matches!(row, SynchronizationRow::Other(121 | 122)) && *portable)
                        || (row == SynchronizationRow::Other(121) && *dormant_crossings)
                }
            },
            interrupts,
            CallbackReview::Inventory(callbacks),
            matches!(admission, Admission::Native | Admission::Preparation),
        )
    }
}

enum CallbackReview {
    Inventory(bool),
    SerialEntry,
}

fn first_unreviewed_with(
    module: &TerminalModule,
    root: Option<TargetMachineCallable>,
    admit_row: impl Fn(SynchronizationRow) -> bool,
    pending_provider: impl Fn(BoundaryMachineId) -> bool,
    interrupts: bool,
    callbacks: CallbackReview,
    checked_fences: bool,
) -> Option<(u64, u8)> {
    let serial = matches!(callbacks, CallbackReview::SerialEntry);
    let review = review_rows(
        module,
        root,
        move |row| {
            if let SynchronizationRow::BoundaryCall(id) = row {
                pending_provider(id)
            } else {
                admit_row(row)
            }
        },
        interrupts,
        callbacks,
        checked_fences,
    );
    first_rejection(module, root, serial, review)
}

fn first_rejection(
    module: &TerminalModule,
    root: Option<TargetMachineCallable>,
    serial: bool,
    review: impl Fn(Option<&terminal_psi::TerminalMachine>, SynchronizationRow) -> Option<(u64, u8)>,
) -> Option<(u64, u8)> {
    let mut rejected = None;
    visit_inventory(module, root, serial, |machine, row| {
        rejected = rejected.or_else(|| review(machine, row));
    });
    rejected
}

fn review_rows(
    module: &TerminalModule,
    root: Option<TargetMachineCallable>,
    admit_row: impl Fn(SynchronizationRow) -> bool,
    interrupts: bool,
    callbacks: CallbackReview,
    checked_fences: bool,
) -> impl Fn(Option<&terminal_psi::TerminalMachine>, SynchronizationRow) -> Option<(u64, u8)> {
    let caller = std::cell::LazyCell::new(
        move || matches!(root, Some(TargetMachineCallable::Machine(id)) if module.caller_owned_transfers(id)),
    );
    move |machine, row| {
        let accepted = match row {
            SynchronizationRow::ProcessExit(id) => reviewed_boundary(module, id, false),
            SynchronizationRow::BoundaryCall(id) => {
                reviewed_boundary(module, id, interrupts)
                    || admit_row(row)
                    || (module.activation_operation(id).is_some() && *caller)
            }
            SynchronizationRow::Other(152)
                if interrupts || matches!(callbacks, CallbackReview::Inventory(true)) =>
            {
                true
            }
            SynchronizationRow::Other(153) if interrupts => true,
            // A fence has no resident access event. Require the enclosing
            // checked callable and its matching operational envelope. Raw
            // bodies with an inserted fence remain outside this profile.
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
                                            && envelope.suspends
                                                == declaration.published_may_suspend
                                            && envelope.service_reach
                                                == body.published_service_ceiling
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
            | SynchronizationRow::CatalogCall => admit_row(row),
        };
        (!accepted).then(|| (machine.map_or(0, |body| body.id.get()), row.tag()))
    }
}

/// A reentrant service may execute in Psi only when the entire synchronous
/// surface closes over selected local bodies across every target in the module.
/// The installation must still match one of the returned target-selected
/// machines before it can issue a provider fact.
pub fn checked_synchronous_providers(
    module: &TerminalModule,
    boundary: BoundaryMachineId,
) -> Option<Vec<semantic_vocabulary::MachineId>> {
    let declaration = module.boundary_machine(boundary)?;
    if declaration.published_synchronous_entries.is_empty()
        || !local_provider_choice(module, boundary, Admission::Native, false)
    {
        return None;
    }
    let bodies = terminal_semantics::descriptor_results::selected_checked_provider_bodies(
        module,
        declaration,
    )?;
    (!bodies.is_empty()).then_some(bodies)
}

/// Single-target convenience wrapper around [`checked_synchronous_providers`].
pub fn checked_synchronous_provider(
    module: &TerminalModule,
    boundary: BoundaryMachineId,
) -> Option<semantic_vocabulary::MachineId> {
    let bodies = checked_synchronous_providers(module, boundary)?;
    (bodies.len() == 1).then(|| bodies[0])
}

/// Check every body before Psi execution. The caller selects the actual root.
/// Typed boundary calls and completion sites still require separate
/// installation and provider checks.
pub fn first_unreviewed_row(
    module: &TerminalModule,
    root: Option<TargetMachineCallable>,
) -> Option<(u64, u8)> {
    // A dormant address borrow is legal in a shared image. Capability
    // admission rejects any reached raw address operation before entry.
    let dormant_crossings =
        std::cell::LazyCell::new(|| transfers::dormant_portable_provider_calls(module, root));
    first_unreviewed_with(
        module,
        root,
        |row| {
            reviewed(row)
                || row == SynchronizationRow::AddressBorrow
                || (row == SynchronizationRow::Other(121) && *dormant_crossings)
        },
        |boundary| checked_synchronous_providers(module, boundary).is_some(),
        false,
        CallbackReview::SerialEntry,
        true,
    )
}

/// Check every body before native lowering. Checked hardware assembly,
/// asynchronous native callbacks, and static interrupt scopes still need
/// target and provider admission. The interpreter refuses all three through
/// [`first_unreviewed_row`].
pub fn first_unreviewed_publication_row(
    module: &TerminalModule,
    root: Option<TargetMachineCallable>,
) -> Option<(u64, u8)> {
    first_unreviewed_hardware_row(module, root, Admission::Native)
}

/// Reject unsupported executable content before writing any Psi bytes.
/// Cohorts and components may have no default entry. A representative
/// machine checks membership only. All bodies are scanned, and the host
/// must independently admit the actual root and its provider installation.
pub fn admit_psi_publication(module: &TerminalModule) -> Result<(), String> {
    admit_program(module, Admission::Publication)
}

/// A registered test cohort can contain checked registrars outside a test's
/// closure. Each installed root must independently prove them dormant.
pub fn admit_psi_cohort(module: &TerminalModule) -> Result<(), String> {
    admit_program(module, Admission::Cohort)
}

/// Check a compiler-produced in-memory program before host selection.
/// Checked local fences and asynchronous native callback registrations are
/// admitted for native preparation. Saving a portable image still requires
/// the stricter publication profile.
pub fn admit_psi_preparation(module: &TerminalModule) -> Result<(), String> {
    admit_program(module, Admission::Preparation)
}

fn admit_program(module: &TerminalModule, admission: Admission) -> Result<(), String> {
    let root = preparation_root(module);
    admission_result(first_unreviewed_hardware_row(module, root, admission))
}

fn preparation_root(module: &TerminalModule) -> Option<TargetMachineCallable> {
    module.entry.or_else(|| {
        module
            .machines
            .first()
            .map(|body| TargetMachineCallable::Machine(body.id))
    })
}

fn admission_result(rejection: Option<(u64, u8)>) -> Result<(), String> {
    if let Some((machine, tag)) = rejection {
        return Err(format!(
            "Psi synchronization admission refused machine {machine}, tag {tag}"
        ));
    }
    Ok(())
}

/// A calling policy computes an ABI plan during package review. It is
/// separate from the callbacks described by the plan. Check the entire
/// inventory first, then close all policy entries under direct calls.
/// The only admissible transfers are internal block edges and direct calls.
pub(crate) fn package_policies(
    module: &TerminalModule,
) -> Result<Vec<semantic_vocabulary::MachineId>, String> {
    review_inventory(module)?;
    // An entryless inventory can contain pending provider or raw-access
    // declarations even without callback registrations. A policy needs
    // separate review exactly when ordinary publication cannot cover it.
    let root = module
        .machines
        .first()
        .map(|machine| TargetMachineCallable::Machine(machine.id));
    if module.interfaces.calling_policy_requests.is_empty()
        || first_unreviewed_hardware_row(module, root, Admission::Publication).is_none()
    {
        return Ok(Vec::new());
    }
    let mut roots: Vec<_> = declared_policies(module).collect();
    roots.sort_unstable();
    roots.dedup();
    review_policy_bodies(module, &roots)?;
    Ok(roots)
}

fn declared_policies(
    module: &TerminalModule,
) -> impl Iterator<Item = semantic_vocabulary::MachineId> + '_ {
    module
        .interfaces
        .calling_policy_requests
        .iter()
        .flat_map(|request| request.instances.iter().flatten())
        .filter_map(|instance| match instance.policy {
            Ok(TargetMachineCallable::Machine(id)) if instance.policy_declaration.is_ok() => {
                Some(id)
            }
            _ => None,
        })
}

// A program may still have local provider choices when the compiler
// computes an ABI plan. No such choice is available to the policy itself.
pub(crate) fn admits_published_policy_entry(
    module: &TerminalModule,
    entry: semantic_vocabulary::MachineId,
) -> bool {
    module.entry.is_some()
        && declared_policies(module).any(|id| id == entry)
        && review_policy_bodies(module, &[entry]).is_ok()
}

fn review_policy_bodies(
    module: &TerminalModule,
    roots: &[semantic_vocabulary::MachineId],
) -> Result<(), String> {
    let mut seen = vec![false; module.machines.len()];
    let mut pending = roots.to_vec();
    while let Some(id) = pending.pop() {
        // Index the actual roster, even when machine IDs are sparse.
        let index = module
            .machines
            .binary_search_by_key(&id, |machine| machine.id)
            .map_err(|_| "missing policy callee")?;
        if std::mem::replace(&mut seen[index], true) {
            continue;
        }
        let machine = &module.machines[index];
        if machine.blocks.is_empty()
            || machine.published_may_block
            || machine.published_may_suspend
            || machine.declared_must_block
            || machine.declared_must_suspend
            || module
                .interfaces
                .callback_applications
                .iter()
                .any(|application| {
                    application.registrar_machine == id
                        || machine.declaration.as_ref() == Some(&application.body)
                })
        {
            return Err(format!("unsafe package policy machine {}", id.get()));
        }
        for block in &machine.blocks {
            if block.assembly_exit.is_some()
                || !matches!(
                    block.terminator,
                    Terminator::Jump { .. }
                        | Terminator::Conditional { .. }
                        | Terminator::StructuralCase { .. }
                        | Terminator::Return { .. }
                        | Terminator::ReturnUnit { .. }
                        | Terminator::ReturnStructural { .. }
                        | Terminator::Crash { .. }
                        | Terminator::EliminateEmpty { .. }
                )
                || block.terminator.cleanup_rosters().any(|(_, actions)| {
                    actions
                        .iter()
                        .any(|action| action.invoked_machine().is_some())
                })
            {
                return Err(format!(
                    "unsupported package policy exit in machine {}",
                    id.get()
                ));
            }
            for instruction in &block.operations {
                if instruction.suspension_crossing.is_some() || !policy_operation(&instruction.kind)
                {
                    return Err(format!(
                        "unsupported package policy operation in machine {}",
                        id.get()
                    ));
                }
                if let Some(callee) = instruction.kind.direct_callee() {
                    pending.push(callee);
                }
            }
        }
    }
    Ok(())
}

// A positive list keeps new opcodes out of the policy evaluator even
// when they have been reviewed for other kinds of Psi execution.
fn policy_operation(kind: &OperationKind) -> bool {
    use OperationKind::*;
    operation(kind) == SynchronizationRow::Other(0)
        && matches!(
            kind,
            BooleanConstant { .. }
                | BooleanEqual { .. }
                | BooleanNot { .. }
                | Call { .. }
                | CallUnit { .. }
                | CallStructuralScalar { .. }
                | CallStructural { .. }
                | CallStructuralWithScalarArguments { .. }
                | EstablishByteSequenceLiteral { .. }
                | EstablishRecord { .. }
                | EstablishReference { .. }
                | EstablishScalarCase { .. }
                | EstablishStructuralCase { .. }
                | EstablishStructuralLocal { .. }
                | EstablishZeroedStructural { .. }
                | ExactIntegerAdd { .. }
                | ExactIntegerDivide { .. }
                | ExactIntegerMultiply { .. }
                | ExactIntegerRemainder { .. }
                | ExactIntegerSubtract { .. }
                | IntegerConstant { .. }
                | IntegerEqual { .. }
                | IntegerLessOrEqual { .. }
                | IntegerLessThan { .. }
                | MoveStructuralValue { .. }
                | PrimitiveScalarRead { .. }
                | ReleaseReference { .. }
                | StoreStructuralField { .. }
                | StructuralLeafCopy { .. }
                | StructuralScalarFieldStore { .. }
                | WriteOnlyPrimitiveStore { .. }
        )
}

fn review_inventory(module: &TerminalModule) -> Result<(), String> {
    if module.entry.is_some() {
        return Err("package review requires an entryless declaration inventory".into());
    }
    review_registrations(module)
        .map_err(|reason| format!("Psi package callback review refused tag 152: {reason}"))?;
    let root = module
        .machines
        .first()
        .map(|machine| TargetMachineCallable::Machine(machine.id));
    // Inventories cannot install a provider or supply an activation demand.
    // Check each fence against the same callable envelope as native preparation.
    // A suspending service additionally needs a nonempty, recomputed bijection
    // between the provider crossings, plans and sites.
    let has_fence = module.machines.iter().any(|body| {
        body.operations()
            .any(|instruction| matches!(instruction.kind, OperationKind::AtomicFence { .. }))
    });
    let prepared = std::cell::LazyCell::new(|| {
        !module.machines.is_empty()
            && module.execution.task_activation_demands.is_empty()
            && admit_psi_preparation(module).is_ok()
    });
    let provider_crossings = std::cell::LazyCell::new(|| {
        module.execution.suspension_call_plan_count > 0
            && *prepared
            && transfers::portable_provider_calls(module)
    });
    let inventory_row = |row| {
        // BorrowAt is a declaration of raw access here. Its body cannot
        // run under this decision. Only the global callback row above
        // has been accounted for by the registration check.
        // An entryless declaration-only package (for example only traits,
        // data declarations, or generic templates) has no concrete machines;
        // `visit_at` emits `Other(255)` only for the absent entry while still
        // checking every global obligation (121, 122, 152, 153).
        // Likewise, an entryless library package may invoke a caller-supplied
        // callable parameter (`CallMachine`) without constructing a local
        // descriptor itself; admit `Other(111)` only when `descriptors` is
        // empty (non-empty catalogs with foreign machine IDs still fail closed,
        // and executable publication still requires local descriptors).
        reviewed_for_publication(row)
            || (row == SynchronizationRow::Other(121) && *provider_crossings)
            || matches!(row, SynchronizationRow::Other(77 | 152))
            || (module.machines.is_empty() && row == SynchronizationRow::Other(255))
            || (module.execution.callables.descriptors.is_empty()
                && row == SynchronizationRow::Other(111))
    };
    let pending = |id| {
        // Inventory all declared synchronous service edges. No provider
        // has been chosen yet, so installation must settle them afresh.
        module.boundary_machine(id).is_some_and(|decl| {
            matches!(
                decl.declaration
                    .as_ref()
                    .map(|callable| &callable.execution),
                Some(terminal_psi::CheckedBoundaryExecution::Provider)
            ) && !decl.published_synchronous_entries.is_empty()
                && decl
                    .published_synchronous_entries
                    .iter()
                    .all(|&id| module.service(id).is_some())
        })
    };
    if let Some((machine, tag)) = first_unreviewed_with(
        module,
        root,
        inventory_row,
        pending,
        false,
        CallbackReview::Inventory(false),
        has_fence && *prepared,
    ) {
        return Err(format!(
            "Psi package review refused machine {machine}, tag {tag}"
        ));
    }
    Ok(())
}

fn has_callbacks(abi: &terminal_psi::CallingAbiDeclaration) -> bool {
    abi.formals.iter().any(|formal| formal.callback.is_some())
        || abi
            .storage
            .as_ref()
            .is_ok_and(|storage| !storage.telescope.binders.is_empty())
}

// A caller cannot erase the global obligation by dropping application
// rows. Only an actual call to the declaration instantiates a registrar.
fn has_registrar(module: &TerminalModule) -> bool {
    module
        .interfaces
        .calling_abi_signatures
        .iter()
        .any(has_callbacks)
        && module.machines.iter().any(|machine| {
            machine.operations().any(|instruction| {
                matches!(instruction.kind, OperationKind::BoundaryCall {boundary, ..}
                if module.boundary_calling_abi(boundary).is_ok_and(has_callbacks))
            })
        })
}

fn review_registrations(module: &TerminalModule) -> Result<(), &'static str> {
    // Derive sites from the calls, independently of the application list.
    // Matching each binder against a sorted flat table checks both directions,
    // even for an empty list, without BTreeMap node allocations.
    let mut applications: Vec<_> = module
        .interfaces
        .callback_applications
        .iter()
        .map(|app| {
            (
                (
                    app.registrar_machine,
                    app.registrar,
                    app.static_machine_ordinal,
                ),
                app,
            )
        })
        .collect();
    applications.sort_unstable_by_key(|(slot, _)| *slot);
    if applications.windows(2).any(|pair| pair[0].0 == pair[1].0) {
        return Err("duplicate callback registration");
    }
    let mut matched = vec![false; applications.len()];
    let mut remaining = applications.len();
    for machine in &module.machines {
        for instruction in machine.operations() {
            let OperationKind::BoundaryCall { boundary, .. } = instruction.kind else {
                continue;
            };
            let Ok(abi) = module.boundary_calling_abi(boundary) else {
                continue;
            };
            let Ok(storage) = &abi.storage else {
                if abi.formals.iter().any(|formal| formal.callback.is_some()) {
                    return Err("unresolved callback storage");
                }
                continue;
            };
            for binder in &storage.telescope.binders {
                if binder.invokes_synchronously {
                    return Err("synchronous callback");
                }
                let slot = (machine.id, instruction.id, binder.static_machine_ordinal);
                let Ok(app_index) = applications.binary_search_by_key(&slot, |(key, _)| *key)
                else {
                    return Err("missing callback registration");
                };
                if matched[app_index] {
                    return Err("missing callback registration");
                }
                matched[app_index] = true;
                remaining -= 1;
                let app = applications[app_index].1;
                let inbound = app
                    .boundary
                    .and_then(|id| module.boundary_machine(id))
                    .ok_or("missing inbound boundary")?;
                let callable = inbound
                    .declaration
                    .as_ref()
                    .ok_or("missing inbound declaration")?;
                if !app.entry_admitted
                    || app.requirement.is_empty()
                    || module.identities.text(binder.requirement_identity)
                        != Some(app.requirement.as_str())
                    || module.identities.text(inbound.identity) != Some(app.requirement.as_str())
                    || callable.source.contract != app.published_contract
                    || app.published_contract == [0; 32]
                {
                    return Err("callback requirement or contract differs");
                }
                let inbound_abi = module
                    .boundary_calling_abi(inbound.id)
                    .map_err(|_| "missing inbound calling application")?;
                if app.calling_owner_application.is_empty()
                    || module.identities.text(inbound_abi.declaring_application)
                        != Some(app.calling_owner_application.as_str())
                {
                    return Err("callback owner differs");
                }
                let mut bodies = module
                    .machines
                    .iter()
                    .filter(|candidate| candidate.declaration.as_ref() == Some(&app.body));
                let (Some(body), None) = (bodies.next(), bodies.next()) else {
                    return Err("missing or ambiguous checked callback body");
                };
                if app.body.contract == [0; 32]
                    || !module
                        .interfaces
                        .provider_candidates
                        .iter()
                        .any(|provider| {
                            provider.boundary == inbound.id && provider.candidate == body.id
                        })
                {
                    return Err("callback body lacks an exact provider candidate");
                }
            }
        }
    }
    if remaining != 0 {
        return Err("callback lacks a registrar binder");
    }
    Ok(())
}

/// Formation has no synchronization event. Require the exact unsafe reach
/// before separating a borrow from an unreviewed raw tag. Build grants and
/// host capability checks remain independent.
fn borrow_reach_matches(
    module: &TerminalModule,
    machine: &terminal_psi::TerminalMachine,
    operation: &terminal_psi::Operation,
) -> bool {
    let Some(envelope) = module.execution.callables.machine_envelope(machine.id) else {
        return false;
    };
    envelope.service_reach == machine.published_service_ceiling
        && terminal_semantics::storage::native_borrows::required_services(module, operation)
            .is_ok_and(|services| {
                !services.is_empty()
                    && services
                        .iter()
                        .all(|service| envelope.service_reach.contains(service))
            })
}

/// Visit the same ordered rows for publication, reload and pre-invocation
/// dispatch classification. No reachability pruning or observed effects.
pub fn visit(
    module: &TerminalModule,
    record: impl FnMut(Option<&terminal_psi::TerminalMachine>, SynchronizationRow),
) {
    visit_inventory(module, module.entry, false, record);
}

/// An installed serial entry cannot execute a registrar. Check the whole
/// registration inventory first, then close the entry over every possible
/// local target, including cleanup, descriptor and provider calls.
fn serial_closure(
    module: &TerminalModule,
    entry: Option<TargetMachineCallable>,
) -> Option<Vec<bool>> {
    let Some(TargetMachineCallable::Machine(root)) = entry else {
        return None;
    };
    let applications = &module.interfaces.callback_applications;
    if declared_policies(module).any(|policy| policy == root)
        || !module
            .interfaces
            .installed_interrupt_registrations
            .is_empty()
        || review_registrations(module).is_err()
    {
        return None;
    }
    let live = installation_closure(module, root)?;
    for application in applications {
        if live[module.machine_position(application.registrar_machine)?] {
            return None;
        }
    }
    Some(live)
}

/// Follow every possible local callee. An absent target or unmodeled
/// activation cannot establish dormancy.
fn installation_closure(
    module: &TerminalModule,
    root: semantic_vocabulary::MachineId,
) -> Option<Vec<bool>> {
    use terminal_psi::TerminalAffineCleanupAction as Cleanup;
    let mut seen = vec![false; module.machines.len()];
    let mut pending = vec![root];
    let mut catalog = false;
    while let Some(id) = pending.pop() {
        let index = module.machine_position(id)?;
        if std::mem::replace(&mut seen[index], true) {
            continue;
        }
        let body = &module.machines[index];
        pending.extend(body.module_invocations().map(|call| call.inputs.callee));
        for call in body.boundary_invocations() {
            if !module
                .boundary_machine(call.boundary)
                .is_some_and(|boundary| {
                    !matches!(
                        boundary.declaration.as_ref().map(|decl| decl.execution),
                        Some(terminal_psi::CheckedBoundaryExecution::OwnedActivation(_))
                    )
                })
            {
                return None;
            }
            pending.extend(
                module
                    .interfaces
                    .provider_candidates
                    .iter()
                    .filter(|candidate| candidate.boundary == call.boundary)
                    .map(|candidate| candidate.candidate),
            );
        }
        if !catalog
            && body
                .operations()
                .any(|instruction| instruction.kind.callable_invocation().is_some())
        {
            catalog = true;
            pending.extend(
                module
                    .execution
                    .callables
                    .descriptors
                    .iter()
                    .map(|descriptor| descriptor.machine),
            );
        }
        for block in &body.blocks {
            for (_, actions) in block.terminator.cleanup_rosters() {
                for action in actions {
                    match action {
                        Cleanup::InvokeOwned(call) => pending.push(call.cleanup_machine),
                        Cleanup::RetireHome(_)
                        | Cleanup::DiscardRoot(_)
                        | Cleanup::DiscardResidual(_) => {}
                    }
                }
            }
        }
    }
    Some(seen)
}

/// Recheck dormancy at the actual installed root. Publication and artifact
/// projections retain the global registration obligation.
pub fn visit_at(
    module: &TerminalModule,
    entry: Option<TargetMachineCallable>,
    record: impl FnMut(Option<&terminal_psi::TerminalMachine>, SynchronizationRow),
) {
    visit_inventory(module, entry, true, record);
}

fn visit_inventory(
    module: &TerminalModule,
    entry: Option<TargetMachineCallable>,
    serial: bool,
    mut record: impl FnMut(Option<&terminal_psi::TerminalMachine>, SynchronizationRow),
) {
    let closure = std::cell::LazyCell::new(|| serial_closure(module, entry));
    let caller = matches!(entry, Some(TargetMachineCallable::Machine(id)) if module.caller_owned_transfers(id));
    // Ordinary modules without claims or suspension rows need no second walk.
    let transfer = std::cell::LazyCell::new(|| caller || transfers::direct(module, &[]));
    emit_global_rows(
        module,
        entry,
        serial && closure.is_some(),
        caller,
        || *transfer,
        &mut |row| record(None, row),
    );
    // Compute the catalog obligation once, and only for modules with
    // indirect calls. Every possible descriptor must select a local body.
    let local = std::cell::LazyCell::new(|| {
        let mut ids: Vec<_> = module.machines.iter().map(|machine| machine.id).collect();
        ids.sort_unstable();
        let descriptors = &module.execution.callables.descriptors;
        !descriptors.is_empty()
            && descriptors
                .iter()
                .all(|descriptor| ids.binary_search(&descriptor.machine).is_ok())
    });
    for (index, machine) in module.machines.iter().enumerate() {
        let dormant = serial && closure.as_ref().is_some_and(|seen| !seen[index]);
        emit_machine_rows(
            module,
            machine,
            serial,
            dormant,
            || *local,
            || *transfer,
            &mut |owner, row| record(Some(owner), row),
        );
    }
}

fn emit_global_rows(
    module: &TerminalModule,
    entry: Option<TargetMachineCallable>,
    dormant_serial_closure: bool,
    caller: bool,
    transfer: impl FnOnce() -> bool,
    emit: &mut impl FnMut(SynchronizationRow),
) {
    use SynchronizationRow::*;
    let execution = &module.execution;
    let interfaces = &module.interfaces;
    match entry {
        Some(TargetMachineCallable::Boundary(_)) => emit(Other(38)),
        Some(TargetMachineCallable::Machine(id))
            if module.machines.iter().any(|machine| machine.id == id) => {}
        _ => emit(Other(255)),
    }
    if !caller && !execution.task_activation_demands.is_empty() {
        emit(Other(122));
    }
    if (execution.suspension_call_plan_count != 0
        || !execution.suspension_call_sites.is_empty()
        || !execution.suspension_call_plans.is_empty())
        && !transfer()
    {
        emit(Other(121));
    }
    if (!interfaces.callback_applications.is_empty() || has_registrar(module))
        && !dormant_serial_closure
    {
        emit(Other(152));
    }
    if !interfaces.installed_interrupt_registrations.is_empty() {
        emit(Other(153));
    }
}

fn emit_machine_rows<'a>(
    module: &'a TerminalModule,
    machine: &'a terminal_psi::TerminalMachine,
    serial: bool,
    dormant: bool,
    local: impl Fn() -> bool,
    transfer: impl Fn() -> bool,
    record: &mut impl FnMut(&'a terminal_psi::TerminalMachine, SynchronizationRow),
) {
    use SynchronizationRow::*;
    if machine.blocks.is_empty() {
        record(machine, Other(255));
    }
    for block in &machine.blocks {
        for instruction in &block.operations {
            let row = match operation(&instruction.kind) {
                Other(141) if serial && modeled_processor_effect(machine, instruction) => Other(0),
                Other(141)
                    if dormant
                        && matches!(
                            instruction.kind,
                            OperationKind::RegisterAccess {
                                service: None,
                                event: terminal_psi::RegisterAccessEvent::CpuPause
                                    | terminal_psi::RegisterAccessEvent::PrefetchRead { .. },
                            }
                        )
                        && instruction.result == terminal_psi::OperationResult::Unit =>
                {
                    Other(0)
                }
                Other(77) if borrow_reach_matches(module, machine, instruction) => AddressBorrow,
                Other(78) if borrow_reach_matches(module, machine, instruction) => {
                    MutabilityUpgrade
                }
                row @ (Other(_) | AddressBorrow | MutabilityUpgrade | MayBlock | CallerTransfer
                | Atomic(_) | Fence(_) | CatalogCall | BoundaryCall(_) | ProcessExit(_)) => row,
            };
            record(
                machine,
                if matches!(row, Other(125 | 126)) && transfer() {
                    CallerTransfer
                } else if row == CatalogCall && !local() {
                    Other(111)
                } else {
                    row
                },
            );
            if instruction.suspension_crossing.is_some() {
                record(
                    machine,
                    if transfer() {
                        CallerTransfer
                    } else {
                        Other(121)
                    },
                );
            }
        }
        record(
            machine,
            match block.terminator {
                Terminator::ExternalCompletion {
                    boundary,
                    kind: ExternalCompletionKind::ProcessExit,
                    ..
                } => ProcessExit(boundary),
                Terminator::PrivilegeExit { .. } => Other(142),
                Terminator::EliminateEmpty { .. }
                | Terminator::InvokeNoNormal { .. }
                | Terminator::Jump { .. }
                | Terminator::Conditional { .. }
                | Terminator::StructuralCase { .. }
                | Terminator::Return { .. }
                | Terminator::ReturnUnit { .. }
                | Terminator::ReturnStructural { .. }
                | Terminator::Crash { .. } => Other(0),
            },
        );
        if let Some(exit) = &block.assembly_exit {
            use terminal_psi::AssemblyExitConstraint;
            match exit {
                AssemblyExitConstraint::Adjacent { .. }
                | AssemblyExitConstraint::ScalarReturn(_) => record(machine, Other(0)),
                AssemblyExitConstraint::HardwareEntryExit(_) => record(machine, Other(142)),
            }
        }
    }
    if machine.published_may_suspend || machine.declared_must_block || machine.declared_must_suspend
    {
        record(
            machine,
            if transfer() {
                CallerTransfer
            } else {
                Other(121)
            },
        );
    } else if machine.published_may_block {
        record(machine, MayBlock);
    }
}

fn modeled_processor_effect(
    machine: &terminal_psi::TerminalMachine,
    operation: &terminal_psi::Operation,
) -> bool {
    use terminal_psi::{RegisterAccessEvent, RegisterTargetApplicability};
    if let OperationKind::RegisterAccess {
        service: None,
        event: RegisterAccessEvent::MemoryFence { kind },
    } = &operation.kind
    {
        return machine.assembly_target_requirement == kind.target()
            && operation.result == terminal_psi::OperationResult::Unit
            && operation.static_reach_binding.is_none()
            && operation.required_contract.is_none()
            && operation.suspension_crossing.is_none();
    }
    machine.assembly_target_requirement != RegisterTargetApplicability::Any
        && matches!(
            &operation.kind,
            OperationKind::GlobalDescriptorTable { .. }
                | OperationKind::RegisterAccess {
                    event: RegisterAccessEvent::Read { .. }
                        | RegisterAccessEvent::Write { .. }
                        | RegisterAccessEvent::ModelSpecificRead { .. }
                        | RegisterAccessEvent::ModelSpecificWrite { .. }
                        | RegisterAccessEvent::InterruptControl { .. },
                    ..
                }
        )
}

// Force a decision when either the operation or the atomic vocabulary
// grows. Direct calls stay inside the full module scan. An indirect call,
// provider or hardware boundary always needs a separate argument.
fn operation(kind: &OperationKind) -> SynchronizationRow {
    use OperationKind::*;
    SynchronizationRow::Other(match kind {
        AtomicAccess { event, .. } if event.ordering_is_legal() => {
            return SynchronizationRow::Atomic(*event);
        }
        AtomicAccess { .. } => 255,
        AtomicFence { ordering } => return SynchronizationRow::Fence(*ordering),
        EstablishActivationClaim { .. }
        | SplitActivationClaim { .. }
        | MergeActivationClaim { .. } => 125,
        ReleaseActivationClaim { .. } => 126,
        CallMachine { .. } => return SynchronizationRow::CatalogCall,
        BoundaryCall { boundary, .. } => return SynchronizationRow::BoundaryCall(*boundary),
        ActivateTaskRegister { .. }
        | ReadTaskRegister { .. }
        | ReloadSegmentDescriptors { .. }
        | ReadSegmentSelector { .. }
        | GlobalDescriptorTable { .. }
        | FxState { .. }
        | RegisterAccess { .. }
        | PortWrite { .. } => 141,
        BorrowAt { .. } => 77,
        UpgradeMutability { .. } => 78,
        CpuSupports { .. }
        | PackedIntegerUnary { .. }
        | PackedIntegerBinary { .. }
        | PackedIntegerTernary { .. }
        | PackedFloatUnary { .. }
        | PackedFloatBinary { .. }
        | PackedFloatTernary { .. }
        | ReadScalarApplication { .. }
        | EstablishNativeCodeLayout { .. }
        | MachineAddress { .. }
        | StorageAddress { .. }
        | StorageAlignment { .. }
        | FixedArrayLength { .. }
        | EstablishAccessReference { .. }
        | EstablishReference { .. }
        | ReleaseReference { .. }
        | EstablishScalarArray { .. }
        | EstablishStructuralArray { .. }
        | EstablishZeroedStructural { .. }
        | EstablishStructuralLocal { .. }
        | EstablishPrimitiveLocal { .. }
        | PrimitiveScalarRead { .. }
        | StructuralByteSequenceFieldLength { .. }
        | StructuralByteSequenceFieldByteStore { .. }
        | WriteOnlyPrimitiveStore { .. }
        | ByteSequenceStore { .. }
        | StructuralByteSequenceFieldStore { .. }
        | StructuralByteViewFieldStore { .. }
        | StructuralByteSequenceFieldRead { .. }
        | StructuralScalarFieldStore { .. }
        | MoveStructuralField { .. }
        | StoreStructuralField { .. }
        | EstablishScalarCase { .. }
        | EstablishStructuralCase { .. }
        | StructuralCaseMembership { .. }
        | MoveStructuralValue { .. }
        | DecomposeStructuralValue { .. }
        | TransformContent { .. }
        | StructuralLeafCopy { .. }
        | StructuralCaseLeafCopy { .. }
        | EstablishByteSequenceConcatenation { .. }
        | EstablishByteSequenceLiteral { .. }
        | ByteSequenceLength { .. }
        | ByteSequenceRead { .. }
        | ByteSequenceWrite { .. }
        | ByteSequenceSubslice { .. }
        | ByteSequencePredicate { .. }
        | ByteSequenceEqual { .. }
        | EstablishElementView { .. }
        | EstablishMutableElementView { .. }
        | ElementViewLength { .. }
        | ElementViewRead { .. }
        | ElementViewSubslice { .. }
        | ElementViewFixedArray { .. }
        | ElementViewWrite { .. }
        | EstablishTrivialAffineLocal { .. }
        | EstablishRecord { .. }
        | SelectMachine { .. }
        | Call { .. }
        | CallUnit { .. }
        | CallStructuralScalar { .. }
        | CallStructural { .. }
        | CallStructuralWithScalarArguments { .. }
        | IntegerConstant { .. }
        | BooleanConstant { .. }
        | IeeeFloatConstant { .. }
        | FloatResultPolicy { .. }
        | IeeeFloatCompare { .. }
        | ScalarRepresentationView { .. }
        | NearestIeeeFloatFusedMultiplyAdd { .. }
        | BooleanStructuralField { .. }
        | ScalarStructuralField { .. }
        | BooleanNot { .. }
        | BooleanEqual { .. }
        | IntegerEqual { .. }
        | IntegerLessThan { .. }
        | IntegerLessOrEqual { .. }
        | IntegerBitwiseNot { .. }
        | IntegerBitOp { .. }
        | IntegerWiden { .. }
        | IntegerExactCast { .. }
        | IntegerBitwiseAnd { .. }
        | IntegerBitwiseOr { .. }
        | IntegerBitwiseXor { .. }
        | WrappingIntegerShiftLeft { .. }
        | WrappingIntegerShiftRight { .. }
        | ExactIntegerShiftLeft { .. }
        | ExactIntegerShiftRight { .. }
        | ExactIntegerAdd { .. }
        | ExactIntegerSubtract { .. }
        | ExactIntegerMultiply { .. }
        | ExactIntegerDivide { .. }
        | ExactIntegerRemainder { .. }
        | WrappingIntegerDivide { .. }
        | WrappingIntegerRemainder { .. }
        | SaturatingIntegerDivide { .. }
        | SaturatingIntegerRemainder { .. }
        | WrappingIntegerAdd { .. }
        | SaturatingIntegerAdd { .. }
        | WrappingIntegerSubtract { .. }
        | SaturatingIntegerSubtract { .. }
        | WrappingIntegerMultiply { .. }
        | SaturatingIntegerMultiply { .. }
        | TrappingInteger { .. } => 0,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn declarations_do_not_authorize_suspension_or_unknown_tags() {
        assert!(reviewed(SynchronizationRow::MayBlock));
        for tag in u8::MIN..=u8::MAX {
            assert_eq!(reviewed(SynchronizationRow::Other(tag)), tag == 0);
            assert_eq!(
                reviewed_for_publication(SynchronizationRow::Other(tag)),
                matches!(tag, 0 | 141 | 142)
            );
        }
    }

    #[test]
    fn checked_assembly_publishes_for_native_checking_but_remains_refused_for_psi() {
        let bytes = include_bytes!(
            "../../../../../../tests/fixtures/calls/run/scalar_contract_route_exit/linux_x86_64.psi"
        );
        let artifact = crate::CanonicalTerminalArtifact::from_bytes(bytes).unwrap();
        let mut module = artifact.semantic_module().clone();
        let machine = &mut module.machines[0];
        let machine_id = machine.id.get();
        machine.blocks[0]
            .operations
            .push(terminal_psi::Operation::unsuspended(
                semantic_vocabulary::OperationId::new(999).unwrap(),
                terminal_psi::OperationResult::Unit,
                OperationKind::RegisterAccess {
                    service: None,
                    event: terminal_psi::RegisterAccessEvent::CpuPause,
                },
            ));
        assert!(admit_psi_publication(&module).is_ok());
        assert_eq!(
            first_unreviewed_publication_row(&module, module.entry),
            None
        );
        assert_eq!(
            first_unreviewed_row(&module, module.entry),
            Some((machine_id, 141))
        );
    }

    #[test]
    fn serial_assembly_fences_require_the_catalog_target_and_no_service() {
        use terminal_psi::{MemoryFenceKind, RegisterAccessEvent, RegisterTargetApplicability};
        let bytes = include_bytes!(
            "../../../../../../tests/fixtures/calls/run/scalar_contract_route_exit/linux_x86_64.psi"
        );
        let artifact = crate::CanonicalTerminalArtifact::from_bytes(bytes).unwrap();
        let mut module = artifact.semantic_module().clone();
        let machine_id = module.machines[0].id.get();
        for kind in [
            MemoryFenceKind::Load,
            MemoryFenceKind::Store,
            MemoryFenceKind::Full,
            MemoryFenceKind::Aarch64Load,
            MemoryFenceKind::Aarch64Store,
            MemoryFenceKind::Aarch64Full,
        ] {
            let fence = |service| {
                terminal_psi::Operation::unsuspended(
                    semantic_vocabulary::OperationId::new(999).unwrap(),
                    terminal_psi::OperationResult::Unit,
                    OperationKind::RegisterAccess {
                        service,
                        event: RegisterAccessEvent::MemoryFence { kind },
                    },
                )
            };
            module.machines[0].blocks[0].operations.push(fence(None));
            for target in [
                RegisterTargetApplicability::Any,
                RegisterTargetApplicability::X86_64,
                RegisterTargetApplicability::Aarch64,
            ] {
                module.machines[0].assembly_target_requirement = target;
                assert_eq!(
                    first_unreviewed_row(&module, module.entry),
                    (target != kind.target()).then_some((machine_id, 141))
                );
            }
            module.machines[0].assembly_target_requirement = kind.target();
            let operations = &mut module.machines[0].blocks[0].operations;
            *operations.last_mut().unwrap() = fence(semantic_vocabulary::ServiceId::new(1));
            assert_eq!(
                first_unreviewed_row(&module, module.entry),
                Some((machine_id, 141))
            );
            module.machines[0].blocks[0].operations.pop();
        }
    }

    #[test]
    fn package_fences_require_a_checked_envelope_and_cannot_be_published() {
        let bytes = include_bytes!(
            "../../../../../../tests/fixtures/calls/run/scalar_contract_route_exit/linux_x86_64.psi"
        );
        let artifact = crate::CanonicalTerminalArtifact::from_bytes(bytes).unwrap();
        let mut module = artifact.semantic_module().clone();
        module.entry = None;
        module.machines[0].blocks[0]
            .operations
            .push(terminal_psi::Operation::unsuspended(
                semantic_vocabulary::OperationId::new(999).unwrap(),
                terminal_psi::OperationResult::Unit,
                OperationKind::AtomicFence {
                    ordering: terminal_psi::FenceOrdering::Publish,
                },
            ));
        review_inventory(&module).unwrap();
        assert!(
            admit_psi_publication(&module)
                .unwrap_err()
                .contains("tag 76")
        );
        module.machines[0].declaration = None;
        assert!(review_inventory(&module).unwrap_err().contains("tag 76"));
    }

    #[test]
    fn report_retains_first_obligation_and_counts_later_rows() {
        let mut report = SynchronizationReport::default();
        for tag in [0, 71, 255, 0, 72] {
            report.observe(tag);
        }
        assert_eq!(report.rows, 5);
        assert_eq!(report.obligations, 3);
        assert_eq!(report.first, Some((2, 71)));
    }

    #[test]
    fn no_entry_never_means_no_obligations() {
        let module = crate::ClosedTerminalModule::new(TerminalModule::declarations()).unwrap();
        let decoded =
            crate::ClosedTerminalModule::from_semantic_bytes(module.semantic_bytes()).unwrap();
        let expected = "psisync-v6.1 report rows=1 obligations=1 first_row=1 first_tag=255 map=ff";
        assert_eq!(module.synchronization_projection(), expected);
        assert_eq!(decoded.synchronization_projection(), expected);
        assert!(!module.requires_host_trust());
        assert!(decoded.requires_host_trust());
    }

    fn callback_inventory() -> TerminalModule {
        use semantic_vocabulary::{
            CallingDeclarationOwner, CallingSignatureId, StaticMachineBinderId,
            callback_requirement_id,
        };
        use terminal_psi::{
            CallingAbiDeclaration, CallingAbiStorage, CallingCallbackBinder,
            CallingSignatureDeclaration, CallingSignatureTelescope, TerminalCallbackApplication,
        };

        // Exercise the review predicate on an in-memory registrar with
        // one checked body. The fixture provides the actual BoundaryCall.
        let bytes = include_bytes!(
            "../../../../../../tests/fixtures/providers/pass/source_provider_choices/reached_default.psi"
        );
        let artifact = crate::CanonicalTerminalArtifact::from_bytes(bytes).unwrap();
        let mut module = artifact.semantic_module().clone();
        module.entry = None;
        let inbound = &module.interfaces.boundary_machines[0];
        let name = inbound.identity;
        let requirement = module.identities.text(name).unwrap().to_owned();
        let body = module.machines[1].declaration.clone().unwrap();
        let owner = body.callable;
        let signature = CallingSignatureId::new(1).unwrap();
        module.interfaces.calling_signatures = vec![CallingSignatureDeclaration {
            boundary: inbound.id,
            application: Ok(signature),
        }];
        module.interfaces.calling_abi_signatures = vec![CallingAbiDeclaration {
            id: signature,
            requirement_identity: name,
            declaring_application: owner,
            operands: vec![],
            formals: vec![],
            default_eligible: true,
            physical_owner: Ok(CallingDeclarationOwner::TopLevelRequirement),
            storage: Ok(CallingAbiStorage {
                parameters: vec![],
                result: None,
                telescope: CallingSignatureTelescope {
                    parameters: vec![],
                    direct_callbacks: vec![],
                    binders: vec![CallingCallbackBinder {
                        binder: StaticMachineBinderId::new(1).unwrap(),
                        requirement: callback_requirement_id(&requirement),
                        requirement_identity: name,
                        static_machine_ordinal: 0,
                        invokes_synchronously: false,
                    }],
                },
            }),
        }];
        module.interfaces.callback_applications = vec![TerminalCallbackApplication {
            application_index: 0,
            registrar_machine: module.machines[0].id,
            registrar: module.machines[0].blocks[0].operations[0].id,
            static_machine_ordinal: 0,
            requirement,
            calling_owner_application: module.identities.text(owner).unwrap().into(),
            boundary: Some(inbound.id),
            published_contract: inbound.declaration.as_ref().unwrap().source.contract,
            entry_admitted: true,
            body,
        }];
        module
    }

    #[test]
    fn serial_entry_must_prove_reviewed_registrars_are_dormant() {
        let mut module = callback_inventory();
        let registrar = module.machines[0].id;
        let mut entry = module.machines[0].clone();
        entry.id = semantic_vocabulary::MachineId::new(3).unwrap();
        let root = Some(TargetMachineCallable::Machine(entry.id));
        entry.blocks[0].operations.clear();
        module.machines.push(entry);
        assert_eq!(first_unreviewed_row(&module, root), None);
        let registration_visible = |module: &TerminalModule| {
            let mut visible = false;
            visit_at(module, root, |_, row| {
                visible |= row == SynchronizationRow::Other(152)
            });
            visible
        };
        assert!(!registration_visible(&module));
        module.interfaces.callback_applications[0].entry_admitted = false;
        assert!(registration_visible(&module));
        assert_eq!(first_unreviewed_row(&module, root), Some((0, 152)));
        module.interfaces.callback_applications[0].entry_admitted = true;
        let mut call = module.machines[0].blocks[0].operations[0].clone();
        call.kind = OperationKind::CallUnit {
            callee: registrar,
            arguments: vec![],
            erased_arguments: vec![],
            erased_proof_arguments: vec![],
            structural_arguments: vec![],
            claim_transfers: vec![],
            requirement_obligations: vec![],
            crash_continuations: vec![],
        };
        module.machines[2].blocks[0].operations.push(call);
        assert!(registration_visible(&module));
        assert_eq!(first_unreviewed_row(&module, root), Some((0, 152)));
    }

    #[test]
    fn policy_review_is_closed_under_direct_calls_and_cannot_enter_callbacks() {
        use semantic_vocabulary::MachineId;
        use terminal_psi::{CallingPolicyInstance, CallingPolicyRequest, ProofDeclarationId};

        let mut module = callback_inventory();
        let registrar = module.machines[0].id;
        let callback = module.machines[1].id;
        let root = MachineId::new(3).unwrap();
        let leaf = MachineId::new(4).unwrap();
        let direct = |callee| OperationKind::CallUnit {
            callee,
            arguments: vec![],
            erased_arguments: vec![],
            erased_proof_arguments: vec![],
            structural_arguments: vec![],
            claim_transfers: vec![],
            requirement_obligations: vec![],
            crash_continuations: vec![],
        };
        let mut policy = module.machines[0].clone();
        policy.id = root;
        policy.blocks[0].operations[0].kind = direct(leaf);
        let mut helper = policy.clone();
        helper.id = leaf;
        helper.blocks[0].operations.clear();
        module.machines.extend([policy, helper]);
        let owner = module.interfaces.calling_abi_signatures[0].declaring_application;
        module.interfaces.calling_policy_requests = vec![CallingPolicyRequest {
            declaration: Ok(owner),
            display_name: "review".into(),
            instances: Ok(vec![CallingPolicyInstance {
                declaring_application: owner,
                policy_declaration: Ok(ProofDeclarationId(1)),
                policy: Ok(TargetMachineCallable::Machine(root)),
                signatures: Ok(vec![]),
            }]),
        }];
        // Only a declared root may run in the published program. Sharing
        // the same direct-call closure does not grant its helper an entry.
        let mut published = module.clone();
        published.entry = Some(TargetMachineCallable::Machine(registrar));
        published.interfaces.callback_applications.clear();
        published.interfaces.calling_abi_signatures.clear();
        published.machines[0].blocks[0].operations.clear();
        assert!(admits_published_policy_entry(&published, root));
        assert!(!admits_published_policy_entry(&published, leaf));
        assert!(!admits_published_policy_entry(&published, registrar));
        assert!(!admits_published_policy_entry(&module, root));
        let mut operation = module.machines[2].blocks[0].operations[0].clone();
        operation.kind = OperationKind::RegisterAccess {
            service: None,
            event: terminal_psi::RegisterAccessEvent::CpuPause,
        };
        published.machines[3].blocks[0].operations = vec![operation];
        assert!(admit_psi_publication(&published).is_ok());
        assert!(!admits_published_policy_entry(&published, root));

        // Raw access can be a pending declaration even without a callback.
        // Only the disjoint policy closure may run during package review.
        let mut raw = module.clone();
        raw.interfaces.callback_applications.clear();
        raw.machines[0].blocks[0].operations[0].kind = OperationKind::BorrowAt {
            address: semantic_vocabulary::ValueId::new(1).unwrap(),
            element_count: None,
        };
        assert_eq!(package_policies(&raw).unwrap(), vec![root]);
        assert_eq!(
            first_unreviewed_publication_row(&raw, Some(TargetMachineCallable::Machine(root))),
            Some((registrar.get(), 77))
        );
        raw.machines[2].blocks[0].operations[0].kind = direct(registrar);
        assert!(package_policies(&raw).is_err());

        assert_eq!(package_policies(&module).unwrap(), vec![root]);
        assert_eq!(
            first_unreviewed_row(&module, Some(TargetMachineCallable::Machine(root))),
            Some((0, 152))
        );
        let mut operation = module.machines[2].blocks[0].operations[0].clone();
        for target in [callback, registrar, MachineId::new(99).unwrap()] {
            operation.kind = direct(target);
            module.machines[3].blocks[0].operations = vec![operation.clone()];
            assert!(package_policies(&module).is_err());
        }
        operation.kind = OperationKind::WriteOnlyPrimitiveStore {
            destination: semantic_vocabulary::PlaceId::new(1).unwrap(),
            path: Vec::new(),
            value: semantic_vocabulary::ValueId::new(1).unwrap(),
            range_obligation: None,
        };
        module.machines[3].blocks[0].operations = vec![operation.clone()];
        assert_eq!(package_policies(&module).unwrap(), vec![root]);
        operation.kind = OperationKind::RegisterAccess {
            service: None,
            event: terminal_psi::RegisterAccessEvent::CpuPause,
        };
        module.machines[3].blocks[0].operations = vec![operation];
        assert!(package_policies(&module).is_err());
    }

    #[test]
    fn reviewing_exact_registrations_never_admits_portable_psi_or_implicit_root() {
        let mut module = callback_inventory();
        let root = Some(TargetMachineCallable::Machine(module.machines[0].id));
        review_inventory(&module).unwrap();
        // Entryless inventory never gains an implicit root even with valid callbacks.
        assert_eq!(
            first_unreviewed_publication_row(&module, None),
            Some((0, 255))
        );
        for entry in [None, root] {
            module.entry = entry;
            assert!(
                admit_psi_publication(&module)
                    .unwrap_err()
                    .contains("tag 152")
            );
            assert_eq!(first_unreviewed_row(&module, root), Some((0, 152)));
            // Native preparation and native lowering admit checked async callbacks.
            assert!(admit_psi_preparation(&module).is_ok());
            assert_eq!(first_unreviewed_publication_row(&module, root), None);
        }
        assert!(review_inventory(&module).is_err());

        // Negative twin: any tampered callback registration must be refused
        // across preparation and native lowering as well as publication.
        let mut tampered = callback_inventory();
        tampered.entry = root;
        tampered.interfaces.callback_applications[0].entry_admitted = false;
        assert!(
            admit_psi_preparation(&tampered)
                .unwrap_err()
                .contains("tag 152")
        );
        assert_eq!(
            first_unreviewed_publication_row(&tampered, root),
            Some((0, 152))
        );

        let mut synchronous = callback_inventory();
        synchronous.entry = root;
        synchronous.interfaces.calling_abi_signatures[0]
            .storage
            .as_mut()
            .unwrap()
            .telescope
            .binders[0]
            .invokes_synchronously = true;
        assert!(
            admit_psi_preparation(&synchronous)
                .unwrap_err()
                .contains("tag 152")
        );
        assert_eq!(
            first_unreviewed_publication_row(&synchronous, root),
            Some((0, 152))
        );
    }

    #[test]
    fn review_checks_both_sides_of_the_registrar_binding() {
        let original = callback_inventory();
        let reject = |change: fn(&mut terminal_psi::TerminalCallbackApplication)| {
            let mut module = original.clone();
            change(&mut module.interfaces.callback_applications[0]);
            assert!(review_inventory(&module).unwrap_err().contains("tag 152"));
        };
        reject(|a| a.registrar_machine = semantic_vocabulary::MachineId::new(2).unwrap());
        reject(|a| a.registrar = semantic_vocabulary::OperationId::new(2).unwrap());
        reject(|a| a.static_machine_ordinal += 1);
        reject(|a| a.requirement.push('x'));
        reject(|a| a.calling_owner_application.push('x'));
        reject(|a| a.entry_admitted = false);
        reject(|a| a.boundary = None);
        reject(|a| a.published_contract[0] ^= 1);
        reject(|a| a.body.contract[0] ^= 1);
        let mut module = original.clone();
        let mut duplicate = module.interfaces.callback_applications[0].clone();
        duplicate.application_index += 1;
        module.interfaces.callback_applications.push(duplicate);
        assert!(review_inventory(&module).is_err());
        module.interfaces.callback_applications.clear();
        assert!(review_inventory(&module).is_err());
        let root = Some(TargetMachineCallable::Machine(module.machines[0].id));
        assert_eq!(first_unreviewed_row(&module, root), Some((0, 152)));
        assert_eq!(
            first_unreviewed_publication_row(&module, root),
            Some((0, 152))
        );
        assert!(
            admit_psi_publication(&module)
                .unwrap_err()
                .contains("tag 152")
        );
        let mut module = original.clone();
        module.interfaces.provider_candidates.clear();
        assert!(review_inventory(&module).is_err());
        let mut module = original;
        module.interfaces.calling_abi_signatures[0]
            .storage
            .as_mut()
            .unwrap()
            .telescope
            .binders[0]
            .invokes_synchronously = true;
        assert!(review_inventory(&module).is_err());
    }

    #[test]
    fn callback_metadata_never_grants_execution_or_an_implicit_root() {
        let bytes = include_bytes!(
            "../../../../../../tests/fixtures/calls/run/scalar_contract_route_exit/linux_x86_64.psi"
        );
        let artifact = crate::CanonicalTerminalArtifact::from_bytes(bytes).unwrap();
        let mut module = artifact.semantic_module().clone();
        let machine = &module.machines[0];
        let root = Some(TargetMachineCallable::Machine(machine.id));
        let application = terminal_psi::TerminalCallbackApplication {
            application_index: 0,
            registrar_machine: machine.id,
            registrar: semantic_vocabulary::OperationId::new(1).unwrap(),
            static_machine_ordinal: 0,
            requirement: "Missing::entry".into(),
            calling_owner_application: "Missing".into(),
            boundary: None,
            published_contract: [1; 32],
            entry_admitted: true,
            body: machine.declaration.clone().unwrap(),
        };
        module.interfaces.callback_applications.push(application);
        for entry in [root, None] {
            module.entry = entry;
            assert!(
                admit_psi_publication(&module)
                    .unwrap_err()
                    .contains("tag 152")
            );
            assert_eq!(first_unreviewed_row(&module, root), Some((0, 152)));
            assert_eq!(
                first_unreviewed_publication_row(&module, root),
                Some((0, 152))
            );
        }
    }

    #[test]
    fn an_optional_suspension_needs_no_plan_until_a_call_can_suspend() {
        let bytes = include_bytes!(
            "../../../../../../tests/fixtures/calls/run/scalar_contract_route_exit/linux_x86_64.psi"
        );
        let artifact = crate::CanonicalTerminalArtifact::from_bytes(bytes).unwrap();
        // Isolate one returning body from the fixture's external dispatch.
        let mut module = TerminalModule::declarations();
        let mut leaf = artifact.semantic_module().machines[0].clone();
        let leaf_id = leaf.id;
        leaf.published_may_suspend = true;
        leaf.blocks = vec![terminal_psi::Block::plain(
            leaf.entry,
            vec![],
            Terminator::ReturnUnit {
                edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
                cleanup_actions: vec![],
            },
        )];
        module.machines.push(leaf);
        module.entry = Some(TargetMachineCallable::Machine(leaf_id));
        assert_eq!(first_unreviewed_row(&module, module.entry), None);
        module.machines[0].declared_must_suspend = true;
        assert_eq!(
            first_unreviewed_row(&module, module.entry),
            Some((leaf_id.get(), 121))
        );
        module.machines[0].declared_must_suspend = false;
        module.machines[0].blocks[0]
            .operations
            .push(terminal_psi::Operation::unsuspended(
                semantic_vocabulary::OperationId::new(999).unwrap(),
                terminal_psi::OperationResult::Unit,
                OperationKind::CallUnit {
                    callee: leaf_id,
                    arguments: vec![],
                    erased_arguments: vec![],
                    erased_proof_arguments: vec![],
                    structural_arguments: vec![],
                    claim_transfers: vec![],
                    requirement_obligations: vec![],
                    crash_continuations: vec![],
                },
            ));
        assert_eq!(
            first_unreviewed_row(&module, module.entry),
            Some((leaf_id.get(), 121))
        );
        assert!(admit_psi_publication(&module).is_err());
    }

    #[test]
    fn publication_checks_all_rows_even_without_a_default_entry() {
        assert!(admit_psi_publication(&TerminalModule::declarations()).is_err());
        let bytes = include_bytes!(
            "../../../../../../tests/fixtures/calls/run/scalar_contract_route_exit/linux_x86_64.psi"
        );
        let artifact = crate::CanonicalTerminalArtifact::from_bytes(bytes).unwrap();
        let mut module = artifact.semantic_module().clone();
        admit_psi_publication(&module).unwrap();
        module.entry = None;
        admit_psi_publication(&module).unwrap();
        module.execution.suspension_call_plan_count = 1;
        assert!(
            admit_psi_publication(&module)
                .unwrap_err()
                .contains("tag 121")
        );
        module.execution.suspension_call_plan_count = 0;
        module.machines.last_mut().unwrap().blocks.clear();
        assert!(
            admit_psi_publication(&module)
                .unwrap_err()
                .contains("tag 255")
        );
    }

    #[test]
    fn declaration_only_package_review_admits_empty_machines_but_checks_global_obligations() {
        let declarations = TerminalModule::declarations();
        assert_eq!(package_policies(&declarations).unwrap(), Vec::new());
        // Declaration-only package review must never admit executable publication or dispatch.
        assert!(
            admit_psi_publication(&declarations)
                .unwrap_err()
                .contains("tag 255")
        );
        assert_eq!(first_unreviewed_row(&declarations, None), Some((0, 255)));
        assert_eq!(
            first_unreviewed_publication_row(&declarations, None),
            Some((0, 255))
        );

        // Fail-closed negative twins: global obligations on a zero-machine inventory are refused.
        let mut with_suspension = declarations.clone();
        with_suspension.execution.suspension_call_plan_count = 1;
        assert!(
            review_inventory(&with_suspension)
                .unwrap_err()
                .contains("tag 121")
        );

        let bytes = include_bytes!(
            "../../../../../../tests/fixtures/calls/run/scalar_contract_route_exit/linux_x86_64.psi"
        );
        let artifact = crate::CanonicalTerminalArtifact::from_bytes(bytes).unwrap();
        let fixture_machine = &artifact.semantic_module().machines[0];

        let mut with_dangling_callback = declarations.clone();
        with_dangling_callback
            .interfaces
            .callback_applications
            .push(terminal_psi::TerminalCallbackApplication {
                application_index: 0,
                registrar_machine: fixture_machine.id,
                registrar: semantic_vocabulary::OperationId::new(1).unwrap(),
                static_machine_ordinal: 0,
                requirement: "Missing::entry".into(),
                calling_owner_application: "Missing".into(),
                boundary: None,
                published_contract: [1; 32],
                entry_admitted: true,
                body: fixture_machine.declaration.clone().unwrap(),
            });
        assert!(
            review_inventory(&with_dangling_callback)
                .unwrap_err()
                .contains("tag 152")
        );

        let mut with_entry = declarations.clone();
        with_entry.entry = Some(TargetMachineCallable::Machine(
            semantic_vocabulary::MachineId::new(1).unwrap(),
        ));
        assert!(review_inventory(&with_entry).is_err());

        // Non-empty module with an empty-block machine must still be refused with tag 255.
        let mut empty_block = artifact.semantic_module().clone();
        empty_block.entry = None;
        empty_block.machines.last_mut().unwrap().blocks.clear();
        assert!(
            review_inventory(&empty_block)
                .unwrap_err()
                .contains("tag 255")
        );
    }

    #[test]
    fn dormant_portable_provider_calls_requires_unreachable_bijection_and_entry() {
        let bytes = include_bytes!(
            "../../../../../../tests/fixtures/calls/run/scalar_contract_route_exit/linux_x86_64.psi"
        );
        let artifact = crate::CanonicalTerminalArtifact::from_bytes(bytes).unwrap();
        let mut module = TerminalModule::declarations();
        let mut live = artifact.semantic_module().machines[0].clone();
        let live_id = semantic_vocabulary::MachineId::new(1).unwrap();
        live.id = live_id;
        live.published_may_suspend = false;
        live.declared_must_block = false;
        live.declared_must_suspend = false;
        live.blocks = vec![terminal_psi::Block::plain(
            live.entry,
            vec![],
            Terminator::ReturnUnit {
                edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
                cleanup_actions: vec![],
            },
        )];
        let mut dormant = live.clone();
        let dormant_id = semantic_vocabulary::MachineId::new(2).unwrap();
        dormant.id = dormant_id;
        dormant.published_may_suspend = true;
        module.machines = vec![live, dormant];
        module.entry = Some(TargetMachineCallable::Machine(live_id));

        // No root cannot authorize dormant suspension crossings.
        assert!(!dormant_portable_provider_calls(&module, None));
        // Unreachable suspending body with empty crossings still fails `portable_provider_calls`.
        assert!(!dormant_portable_provider_calls(&module, module.entry));

        // Tampering with plan counts without matching sites/crossings must fail closed.
        module.execution.suspension_call_plan_count = 1;
        assert!(!dormant_portable_provider_calls(&module, module.entry));
        assert_eq!(
            first_unreviewed_publication_row(&module, module.entry),
            Some((0, 121))
        );
        assert_eq!(first_unreviewed_row(&module, module.entry), Some((0, 121)));
        module.execution.suspension_call_plan_count = 0;

        // Live body marked `published_may_suspend` must fail closed.
        module.machines[0].published_may_suspend = true;
        assert!(!dormant_portable_provider_calls(&module, module.entry));
        module.machines[0].published_may_suspend = false;

        // Calling the dormant machine from the entry must fail closed.
        module.machines[0].blocks[0]
            .operations
            .push(terminal_psi::Operation::unsuspended(
                semantic_vocabulary::OperationId::new(999).unwrap(),
                terminal_psi::OperationResult::Unit,
                OperationKind::CallUnit {
                    callee: dormant_id,
                    arguments: vec![],
                    erased_arguments: vec![],
                    erased_proof_arguments: vec![],
                    structural_arguments: vec![],
                    claim_transfers: vec![],
                    requirement_obligations: vec![],
                    crash_continuations: vec![],
                },
            ));
        assert!(!dormant_portable_provider_calls(&module, module.entry));

        // `declared_must_suspend` anywhere fails closed even when unreachable.
        module.machines[0].blocks[0].operations.clear();
        module.machines[1].declared_must_suspend = true;
        assert!(!dormant_portable_provider_calls(&module, module.entry));
    }

    #[test]
    fn closed_synchronization_admit_publication_matches_admit_psi_publication() {
        let bytes = include_bytes!(
            "../../../../../../tests/fixtures/calls/run/scalar_contract_route_exit/linux_x86_64.psi"
        );
        let artifact = crate::CanonicalTerminalArtifact::from_bytes(bytes).unwrap();
        let closed = artifact.closed_module();
        let module = closed.module();
        let summary = ClosedSynchronization::inspect(module);
        assert_eq!(
            summary.admit_publication().is_ok(),
            admit_psi_publication(module).is_ok()
        );
        assert_eq!(
            closed.admit_psi_preparation().is_ok(),
            admit_psi_publication(module).is_ok()
        );

        // Fail-closed twin: suspension plan mismatch must refuse publication.
        let mut tampered = module.clone();
        tampered.execution.suspension_call_plan_count = 1;
        let tampered_summary = ClosedSynchronization::inspect(&tampered);
        assert!(tampered_summary.admit_publication().is_err());
        assert!(admit_psi_publication(&tampered).is_err());
    }

    #[test]
    fn package_inventory_admits_open_callable_parameter_call_but_rejects_foreign_descriptor() {
        let bytes = include_bytes!(
            "../../../../../../tests/fixtures/calls/run/scalar_contract_route_exit/linux_x86_64.psi"
        );
        let artifact = crate::CanonicalTerminalArtifact::from_bytes(bytes).unwrap();
        let mut module = TerminalModule::declarations();
        let mut machine = artifact.semantic_module().machines[0].clone();
        let machine_id = semantic_vocabulary::MachineId::new(1).unwrap();
        machine.id = machine_id;
        machine.published_may_suspend = false;
        machine.declared_must_block = false;
        machine.declared_must_suspend = false;
        machine.blocks = vec![terminal_psi::Block::plain(
            machine.entry,
            vec![],
            Terminator::ReturnUnit {
                edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
                cleanup_actions: vec![],
            },
        )];
        machine.blocks[0]
            .operations
            .push(terminal_psi::Operation::unsuspended(
                semantic_vocabulary::OperationId::new(1).unwrap(),
                terminal_psi::OperationResult::Unit,
                OperationKind::CallMachine {
                    callee: semantic_vocabulary::ValueId::new(1).unwrap(),
                    contract: semantic_vocabulary::CallableContractId::new(1).unwrap(),
                    arguments: vec![],
                    erased_arguments: vec![],
                    erased_proof_arguments: vec![],
                    structural_arguments: vec![],
                    claim_transfers: vec![],
                    requirement_obligations: vec![],
                    crash_continuations: vec![],
                },
            ));
        module.machines.push(machine);

        // Library package invoking a caller-supplied callable parameter with no local descriptors:
        // package inventory review admits it, while closed executable publication still refuses tag 111.
        assert!(review_inventory(&module).is_ok());
        let mut closed_exec = module.clone();
        closed_exec.entry = Some(TargetMachineCallable::Machine(machine_id));
        assert!(
            admit_psi_publication(&closed_exec)
                .unwrap_err()
                .contains("tag 111")
        );
        assert_eq!(
            first_unreviewed_row(&closed_exec, closed_exec.entry),
            Some((machine_id.get(), 111))
        );

        // Fail-closed negative twin: a non-empty descriptor catalog pointing to a missing/foreign
        // machine ID must still be refused by package inventory review with tag 111.
        let mut foreign = module.clone();
        foreign
            .execution
            .callables
            .descriptors
            .push(terminal_psi::TerminalMachineDescriptor {
                id: semantic_vocabulary::MachineDescriptorId::new(1).unwrap(),
                contract: semantic_vocabulary::CallableContractId::new(1).unwrap(),
                machine: semantic_vocabulary::MachineId::new(999).unwrap(),
                origin: terminal_psi::TerminalMachineDescriptorOrigin {
                    application: terminal_psi::TerminalIdentityIndex(1),
                    conformance: None,
                    requirement: None,
                },
                refinement_obligations: vec![],
                refinement_evidence: vec![],
            });
        assert!(review_inventory(&foreign).unwrap_err().contains("tag 111"));
    }
}
