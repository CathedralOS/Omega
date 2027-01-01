// We verify the installed call graph and synchronization facts before stepping
// a Psi invocation so neither a retained projection nor guest approval can
// forge an unauthorized installation.

use super::TerminalRuntimeError;
use super::host_imports::InstalledAdapters;
use std::fmt::Write as _;
use terminal_interpreter::{TerminalExecutionStatus, TerminalInstance, TerminalInstanceError};

#[derive(Debug, PartialEq, Eq)]
struct Body {
    id: u64,             // Machine identity; sparse, never used directly as an index.
    calls: Vec<u64>,     // Direct callee IDs plus any installed local provider targets.
    rows: Vec<(u8, u8)>, // `(row_tag, fact_code)` pairs in traversal order.
    // A numeric fact alone cannot establish a fence. Keep its ordering
    // and exact row position for comparison with the requested module.
    fences: Vec<(usize, terminal_psi::FenceOrdering)>,
}

// A boundary call and a completion may have different resolutions. Keep
// the installed origin and exact local target (zero for host or absent),
// sorted by `(boundary_id, is_exit)` in a flat Vec without BTreeMap nodes.
type Bindings = Vec<((u64, bool), (u8, u64))>;

fn insert_binding(bindings: &mut Bindings, key: (u64, bool), value: (u8, u64)) -> bool {
    match bindings.binary_search_by_key(&key, |(existing_key, _)| *existing_key) {
        Ok(index) => bindings[index].1 == value,
        Err(index) => {
            bindings.insert(index, (key, value));
            true
        }
    }
}

struct Projection {
    bindings: Bindings,
    // Per occurrence, in traversal order, including dormant and repeated exits.
    exits: Vec<(u64, u64)>,
    entry: u64,                     // Installed entry machine ID; must appear in `bodies`.
    catalog: Vec<u64>,              // Populated iff any body contains a `(111, 10)` catalog call.
    runtime_provider_catalog: bool, // True iff module declares an authenticated `ProviderLoader` boundary.
    bodies: Vec<Body>,              // One entry per module machine, in exact module roster order.
    dormant_portable_crossings: bool, // Strictly verified by `dormant_portable_provider_calls`.
}

impl Projection {
    fn capture(
        instance: &TerminalInstance<'_, '_>,
        cohort: Option<semantic_vocabulary::MachineId>,
        adapters: &InstalledAdapters,
    ) -> Option<Self> {
        let mut bodies = Vec::<Body>::new();
        let mut complete = true;
        let mut computed = false;
        let mut bindings = Bindings::new();
        let mut exits = Vec::new();
        let module = instance.program().module();
        let dormant_portable_crossings = terminal_codec::dormant_portable_provider_calls(
            module,
            cohort
                .map(terminal_psi::TargetMachineCallable::Machine)
                .or(module.entry),
        );
        let entry = instance.visit_synchronization_bindings(
            cohort,
            &adapters.descriptors,
            &adapters.numeric,
            &adapters.timers,
            &adapters.synchronous,
            |owner, row, fact, provider| {
                capture_row(
                    module,
                    dormant_portable_crossings,
                    |boundary| instance.uses_local_storage(boundary, adapters.storage()),
                    RowCaptureEvent {
                        owner,
                        row,
                        fact,
                        provider,
                    },
                    RowCaptureState {
                        complete: &mut complete,
                        computed: &mut computed,
                        bindings: &mut bindings,
                    },
                    &mut exits,
                    &mut bodies,
                );
            },
        )?;
        finish_capture(
            module,
            entry,
            complete,
            computed,
            bindings,
            exits,
            bodies,
            dormant_portable_crossings,
        )
    }

    fn capture_component(
        binding: &terminal_interpreter::TerminalComponentBinding<'_, '_>,
        adapters: &InstalledAdapters,
    ) -> Option<Self> {
        let mut bodies = Vec::<Body>::new();
        let mut complete = true;
        let mut computed = false;
        let mut bindings = Bindings::new();
        let mut exits = Vec::new();
        let module = binding.program().module();
        let entry = binding.visit_synchronization_bindings(
            &adapters.descriptors,
            &adapters.numeric,
            &adapters.timers,
            &adapters.synchronous,
            |owner, row, fact, provider| {
                capture_row(
                    module,
                    false,
                    |boundary| binding.uses_local_storage(boundary, adapters.storage()),
                    RowCaptureEvent {
                        owner,
                        row,
                        fact,
                        provider,
                    },
                    RowCaptureState {
                        complete: &mut complete,
                        computed: &mut computed,
                        bindings: &mut bindings,
                    },
                    &mut exits,
                    &mut bodies,
                );
            },
        )?;
        finish_capture(
            module, entry, complete, computed, bindings, exits, bodies, false,
        )
    }

    // Reconstruct each installed body from the separately requested
    // executable. A direct edge cannot stand in for a provider, and the
    // same requirement must have one resolution throughout the image.
    fn matches(&self, module: &terminal_psi::TerminalModule) -> bool {
        use terminal_codec::SynchronizationRow as Row;
        let Some(entry) = semantic_vocabulary::MachineId::new(self.entry) else {
            return false;
        };
        // A substituted local callee could itself satisfy every row and
        // closure check. It must also implement this exact requirement in
        // the independently requested executable.
        let mut offers: Vec<_> = module
            .interfaces
            .provider_candidates
            .iter()
            .map(|row| (row.boundary.get(), row.candidate.get()))
            .collect();
        offers.sort_unstable();
        offers.dedup();
        let mut used = vec![false; self.bindings.len()];
        let mut used_count = 0usize;
        let mut exits = self.exits.iter();
        let mut expected = Vec::<Body>::new();
        let mut complete = true;
        let dormant_portable_crossings = self.dormant_portable_crossings;
        terminal_codec::visit_synchronization_rows_at(
            module,
            Some(terminal_psi::TargetMachineCallable::Machine(entry)),
            |owner, row| {
                let Some(machine) = owner else {
                    if !(dormant_portable_crossings && row == Row::Other(121)) {
                        complete = false;
                    }
                    return;
                };
                let id = machine.id.get();
                if !expected.last().is_some_and(|body| body.id == id) {
                    expected.push(Body {
                        id,
                        calls: machine
                            .module_invocations()
                            .map(|call| call.inputs.callee.get())
                            .collect(),
                        rows: Vec::new(),
                        fences: Vec::new(),
                    });
                }
                let body = expected.last_mut().expect("machine just established");
                let fact = match row {
                    Row::Other(0) => 0,
                    Row::MayBlock => 1,
                    Row::CallerTransfer => 14,
                    Row::Atomic(_) => 9,
                    Row::Fence(ordering) => {
                        body.fences.push((body.rows.len(), ordering));
                        15
                    }
                    Row::CatalogCall => 10,
                    Row::Other(_) => 255,
                    Row::AddressBorrow => 17,
                    Row::MutabilityUpgrade => 16,
                    Row::BoundaryCall(boundary_id) | Row::ProcessExit(boundary_id) => {
                        let key = row.boundary_slot().expect("boundary row");
                        let Ok(binding_index) = self
                            .bindings
                            .binary_search_by_key(&key, |(existing_key, _)| *existing_key)
                        else {
                            complete = false;
                            return;
                        };
                        let (fact, target) = self.bindings[binding_index].1;
                        if !std::mem::replace(&mut used[binding_index], true) {
                            used_count += 1;
                        }
                        if key.1 {
                            let Some(required) = row.exit_requirement(module) else {
                                complete = false;
                                return;
                            };
                            if exits.next() != Some(&(key.0, required.get()))
                                || (fact == 3 && required != boundary_id)
                            {
                                complete = false;
                                return;
                            }
                        }
                        if (fact == 13) != module.activation_operation(boundary_id).is_some() {
                            complete = false;
                        }
                        if fact == 12
                            && !module.boundary_machine(boundary_id).is_some_and(|boundary| {
                                match &boundary.declaration {
                                    Some(callable) => callable.execution.placement_operation().is_some()
                                        || TerminalInstance::is_sealed_storage_run(module, boundary),
                                    None => terminal_semantics::static_reach::is_generated_accessor_boundary(module, boundary_id),
                                }
                            })
                        {
                            complete = false;
                        }
                        if module
                            .boundary_machine(boundary_id)
                            .is_some_and(|declaration| {
                                !declaration.published_synchronous_entries.is_empty()
                            })
                            && (key.1
                                || fact != 2
                                || !terminal_codec::checked_synchronous_providers(
                                    module,
                                    boundary_id,
                                )
                                .is_some_and(|bodies| {
                                    bodies.iter().any(|machine| machine.get() == target)
                                }))
                        {
                            complete = false;
                        }
                        if !resolution(key.1, fact, target) {
                            complete = false;
                        }
                        if target != 0 {
                            if offers.binary_search(&(key.0, target)).is_err() {
                                complete = false;
                            }
                            body.calls.push(target);
                        }
                        fact
                    }
                };
                body.rows.push((row.tag(), fact));
            },
        );
        let computed = expected.iter().any(|body| body.rows.contains(&(111, 10)));
        let same_catalog = if computed {
            self.catalog.iter().copied().eq(module
                .execution
                .callables
                .descriptors
                .iter()
                .map(|descriptor| descriptor.machine.get()))
        } else {
            self.catalog.is_empty()
        };
        let expected_runtime_provider_catalog =
            module.interfaces.boundary_machines.iter().any(|boundary| {
                terminal_semantics::hosted_provider_loader(module, boundary).is_some()
            });
        complete
            && exits.next().is_none()
            && same_catalog
            && self.runtime_provider_catalog == expected_runtime_provider_catalog
            && used_count == self.bindings.len()
            && self.bodies == expected
    }

    fn check(&self) -> Result<(), TerminalRuntimeError> {
        let invalid = TerminalRuntimeError::InvalidProvision(
            "Psi synchronization admission refused an incomplete call graph",
        );
        // Machine identities can be sparse. Never use an untrusted number
        // as an allocation size or an array index.
        let mut ids: Vec<_> = self
            .bodies
            .iter()
            .enumerate()
            .map(|(slot, body)| (body.id, slot))
            .collect();
        ids.sort_unstable();
        if !ids.first().is_some_and(|(id, _)| *id != 0)
            || ids.windows(2).any(|pair| pair[0].0 == pair[1].0)
        {
            return Err(invalid);
        }
        let lookup = |id| {
            ids.binary_search_by_key(&id, |(key, _)| *key)
                .ok()
                .map(|index| ids[index].1)
        };
        let Some(entry) = lookup(self.entry) else {
            return Err(invalid);
        };
        let mut expanded = false;
        let mut live = vec![false; ids.len()];
        let mut pending = vec![entry];
        while let Some(slot) = pending.pop() {
            if std::mem::replace(&mut live[slot], true) {
                continue;
            }
            // Cover every local selection, including widened contracts,
            // without materializing a quadratic set of synthetic edges.
            if !expanded && self.bodies[slot].rows.contains(&(111, 10)) {
                pending.extend(self.catalog.iter().filter_map(|id| lookup(*id)));
                expanded = true;
            }
            pending.extend(
                self.bodies[slot]
                    .calls
                    .iter()
                    .filter_map(|target| lookup(*target)),
            );
        }

        // Independently check closure and every row, even if the search
        // above failed to follow an edge. An unresolved provider is legal
        // only outside the closed set containing the installed entry.
        if !live[entry] {
            return Err(invalid);
        }
        let mut present = false;
        let mut required = false;
        for (slot, body) in self.bodies.iter().enumerate() {
            if body.rows.contains(&(111, 10)) {
                present = true;
                required |= live[slot];
            }
            if body.rows.is_empty()
                || !body
                    .calls
                    .iter()
                    .all(|target| lookup(*target).is_some_and(|callee| !live[slot] || live[callee]))
                || body
                    .rows
                    .iter()
                    .filter(|row| matches!(row, (38, 2 | 3)))
                    .count()
                    > body.calls.len()
            {
                return Err(invalid);
            }
            let mut fences = body.fences.iter();
            for (position, &(tag, fact)) in body.rows.iter().enumerate() {
                if (tag, fact) == (76, 15)
                    && fences.next().is_some_and(|&(site, _)| site == position)
                {
                    continue;
                }
                if (tag, fact) == (121, 255) && !live[slot] && self.dormant_portable_crossings {
                    continue;
                }
                if !allowed(tag, fact, live[slot]) {
                    return Err(TerminalRuntimeError::UnsupportedSynchronization {
                        machine: body.id,
                        tag,
                        fact,
                    });
                }
            }
            if fences.next().is_some() {
                return Err(invalid);
            }
        }
        if (present && self.catalog.is_empty() && !self.runtime_provider_catalog)
            || (!present && !self.catalog.is_empty())
            || !self
                .catalog
                .iter()
                .all(|id| lookup(*id).is_some_and(|target| !required || live[target]))
        {
            return Err(invalid);
        }
        Ok(())
    }

    fn report(&self) -> String {
        let mut pairs = String::new();
        let mut graph = String::new();
        for body in &self.bodies {
            if !graph.is_empty() {
                graph.push(',');
            }
            write!(graph, "{}:{}", body.id, pairs.len() / 4).unwrap();
            for target in &body.calls {
                write!(graph, ":{target}").unwrap();
            }
            for (tag, fact) in &body.rows {
                write!(pairs, "{tag:02x}{fact:02x}").unwrap();
            }
        }
        let mut bindings = String::new();
        let mut sep = " bindings=";
        for &((id, exit), (fact, target)) in &self.bindings {
            write!(bindings, "{sep}{id}:{}:{fact}:{target}", u8::from(exit)).unwrap();
            sep = ",";
        }
        let mut sep = " exits=";
        for &(id, requirement) in &self.exits {
            write!(bindings, "{sep}{id}:{requirement}").unwrap();
            sep = ",";
        }
        let mut catalog = String::new();
        let mut sep = " catalog=";
        for id in &self.catalog {
            write!(catalog, "{sep}{id}").unwrap();
            sep = ",";
        }
        format!(
            "psisync-v6.4 dispatch entry={} graph={graph}{bindings}{catalog} pairs={pairs}\n",
            self.entry
        )
    }
}

// @Volatile: keep `resolution`, `allowed`, and the `psisync-v6.4` report
// format in sync with the Lean synchronization checker.
fn resolution(exit: bool, fact: u8, target: u64) -> bool {
    match (exit, fact) {
        (false, 2) | (true, 3) => target != 0,
        (false, 4 | 6 | 8 | 11 | 12 | 13 | 18 | 253) | (true, 5 | 253) => target == 0,
        _ => false,
    }
}

fn allowed(tag: u8, fact: u8, live: bool) -> bool {
    match (tag, fact) {
        (0, 0) => true,
        (121, 1) => true,
        (71, 9) => true,
        (72, 9) => true,
        (73, 9) => true,
        (74, 9) => true,
        (75, 9) => true,
        (111, 10) => true,
        (38, 2) => true,
        (38, 3) => true,
        (38, 4) => true,
        (38, 5) => true,
        (38, 6) => true,
        (38, 8) => true,
        (38, 11) => true,
        (38, 12) => true,
        (38, 13) => true,
        (38, 18) => true,
        (127, 14) => true,
        (78, 16) => true,
        (77, 17) => !live,
        (38, 253) => !live,
        _ => false,
    }
}

struct RowCaptureEvent<'a> {
    owner: Option<&'a terminal_psi::TerminalMachine>,
    row: terminal_codec::SynchronizationRow,
    fact: u8,
    provider: Option<semantic_vocabulary::MachineId>,
}

struct RowCaptureState<'a> {
    complete: &'a mut bool,
    computed: &'a mut bool,
    bindings: &'a mut Bindings,
}

fn capture_row(
    module: &terminal_psi::TerminalModule,
    dormant_portable_crossings: bool,
    uses_local_storage: impl FnOnce(semantic_vocabulary::BoundaryMachineId) -> bool,
    event: RowCaptureEvent<'_>,
    state: RowCaptureState<'_>,
    exits: &mut Vec<(u64, u64)>,
    bodies: &mut Vec<Body>,
) {
    let RowCaptureEvent {
        owner,
        row,
        fact,
        provider,
    } = event;
    let RowCaptureState {
        complete,
        computed,
        bindings,
    } = state;
    // An absent ordinary import alone (253) never authorizes a
    // call. Require the authenticated operation and the very
    // ledger resolver installed by this host before issuing 12.
    let fact = match row {
        terminal_codec::SynchronizationRow::BoundaryCall(boundary)
            if module
                .boundary_machine(boundary)
                .is_some_and(|declaration| {
                    TerminalInstance::is_sealed_storage_run(module, declaration)
                }) =>
        {
            if fact != 253 || provider.is_some() || !uses_local_storage(boundary) {
                *complete = false;
                return;
            }
            12
        }
        terminal_codec::SynchronizationRow::Other(_)
        | terminal_codec::SynchronizationRow::AddressBorrow
        | terminal_codec::SynchronizationRow::MutabilityUpgrade
        | terminal_codec::SynchronizationRow::MayBlock
        | terminal_codec::SynchronizationRow::CallerTransfer
        | terminal_codec::SynchronizationRow::Atomic(_)
        | terminal_codec::SynchronizationRow::Fence(_)
        | terminal_codec::SynchronizationRow::CatalogCall
        | terminal_codec::SynchronizationRow::BoundaryCall(_)
        | terminal_codec::SynchronizationRow::ProcessExit(_) => fact,
    };
    let tag = row.tag();
    if let terminal_codec::SynchronizationRow::ProcessExit(id) = row {
        let Some(required) = row.exit_requirement(module) else {
            *complete = false;
            return;
        };
        exits.push((id.get(), required.get()));
    }
    if let Some(key) = row.boundary_slot() {
        let value = (fact, provider.map_or(0, |machine| machine.get()));
        if !insert_binding(bindings, key, value) {
            *complete = false;
        }
    }
    let Some(machine) = owner else {
        // Global obligations have no body and cannot be discharged
        // by excluding a dormant machine unless every crossing in the
        // module was strictly recomputed and proved unreachable.
        if !(dormant_portable_crossings && row == terminal_codec::SynchronizationRow::Other(121)) {
            *complete = false;
        }
        return;
    };
    let id = machine.id.get();
    if !bodies.last().is_some_and(|body| body.id == id) {
        bodies.push(Body {
            id,
            calls: machine
                .module_invocations()
                .map(|call| call.inputs.callee.get())
                .collect(),
            rows: Vec::new(),
            fences: Vec::new(),
        });
    }
    let body = bodies.last_mut().expect("current machine just established");
    // A direct call in the same body cannot substitute for
    // a missing edge from an installed local provider.
    if matches!((tag, fact), (38, 2 | 3)) != provider.is_some() {
        *complete = false;
    }
    if let Some(target) = provider {
        body.calls.push(target.get());
    }
    *computed |= (tag, fact) == (111, 10);
    if let terminal_codec::SynchronizationRow::Fence(ordering) = row {
        body.fences.push((body.rows.len(), ordering));
    }
    body.rows.push((tag, fact));
}

fn finish_capture(
    module: &terminal_psi::TerminalModule,
    entry: semantic_vocabulary::MachineId,
    complete: bool,
    computed: bool,
    bindings: Bindings,
    exits: Vec<(u64, u64)>,
    bodies: Vec<Body>,
    dormant_portable_crossings: bool,
) -> Option<Projection> {
    // Compare the entire roster in order. Adjacent duplicate IDs
    // must not look like extra rows of a single machine.
    let machines = &module.machines;
    if !bodies
        .iter()
        .map(|body| body.id)
        .eq(machines.iter().map(|machine| machine.id.get()))
    {
        return None;
    }
    let catalog = if computed {
        module
            .execution
            .callables
            .descriptors
            .iter()
            .map(|descriptor| descriptor.machine.get())
            .collect()
    } else {
        Vec::new()
    };
    let runtime_provider_catalog = module
        .interfaces
        .boundary_machines
        .iter()
        .any(|boundary| terminal_semantics::hosted_provider_loader(module, boundary).is_some());
    complete.then_some(Projection {
        bindings,
        exits,
        catalog,
        runtime_provider_catalog,
        entry: entry.get(),
        bodies,
        dormant_portable_crossings,
    })
}

pub(super) fn verify_component(
    binding: &mut terminal_interpreter::TerminalComponentBinding<'_, '_>,
    adapters: &InstalledAdapters,
) -> Result<(), TerminalRuntimeError> {
    let closed = binding
        .program()
        .closed_module()
        .map_err(TerminalRuntimeError::Requirements)?;
    if !std::ptr::eq(binding.program().module(), closed.module()) {
        return Err(TerminalRuntimeError::InvalidProvision(
            "component synchronization admission requires the exact installed program",
        ));
    }
    let projection = Projection::capture_component(binding, adapters).ok_or(
        TerminalRuntimeError::InvalidProvision(
            "Psi synchronization admission refused an incomplete component installation",
        ),
    )?;
    projection.check()?;
    if !projection.matches(closed.module()) {
        return Err(TerminalRuntimeError::InvalidProvision(
            "Psi synchronization admission requires matching component calls and provider bindings",
        ));
    }
    binding.mark_synchronization_verified();
    Ok(())
}

pub(super) struct Invocation<'host, 'artifact> {
    instance: TerminalInstance<'host, 'artifact>,
    report: std::sync::Arc<str>, // Pre-formatted `psisync-v6.4` audit line captured at admission time.
}

impl<'host, 'artifact> Invocation<'host, 'artifact> {
    pub(super) fn prepare(
        instance: TerminalInstance<'host, 'artifact>,
        artifact: &terminal_codec::CanonicalTerminalArtifact,
        cohort: Option<semantic_vocabulary::MachineId>,
        adapters: &InstalledAdapters,
    ) -> Result<Self, TerminalRuntimeError> {
        let program = instance.program();
        let closed = program
            .closed_module()
            .map_err(TerminalRuntimeError::Requirements)?;
        if !std::ptr::eq(program.module(), closed.module())
            || closed.semantic_bytes() != artifact.semantic_bytes()
        {
            return Err(TerminalRuntimeError::InvalidProvision(
                "Psi synchronization admission requires the exact installed program",
            ));
        }
        let projection = Projection::capture(&instance, cohort, adapters).ok_or(
            TerminalRuntimeError::InvalidProvision(
                "Psi synchronization admission refused an incomplete installation",
            ),
        )?;
        projection.check()?;
        if !projection.matches(artifact.closed_module().module()) {
            return Err(TerminalRuntimeError::InvalidProvision(
                "Psi synchronization admission requires matching calls and provider bindings",
            ));
        }
        Ok(Self {
            instance,
            report: std::sync::Arc::from(projection.report()),
        })
    }

    pub(super) fn invoke(
        &mut self,
        work: &mut terminal_work::WorkMeter,
    ) -> Result<TerminalExecutionStatus, TerminalInstanceError> {
        self.instance.invoke(work)
    }

    pub(super) fn instance(&self) -> &TerminalInstance<'host, 'artifact> {
        &self.instance
    }

    pub(super) fn finish(self) -> String {
        self.report.as_ref().to_owned()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn provider_kind_and_target_are_both_mandatory() {
        for fact in u8::MIN..=u8::MAX {
            assert_eq!(
                resolution(false, fact, 0),
                matches!(fact, 4 | 6 | 8 | 11 | 12 | 13 | 18 | 253)
            );
            assert_eq!(resolution(true, fact, 0), matches!(fact, 5 | 253));
            assert_eq!(resolution(false, fact, u64::MAX), fact == 2);
            assert_eq!(resolution(true, fact, u64::MAX), fact == 3);
        }
        let mut graph = sample();
        graph.exits.extend([(11, 11), (12, 11), (12, 11)]);
        assert!(insert_binding(&mut graph.bindings, (11, true), (3, 42)));
        assert!(insert_binding(&mut graph.bindings, (12, true), (5, 0)));
        assert!(insert_binding(&mut graph.bindings, (7, false), (6, 0)));
        assert!(
            graph
                .report()
                .contains(" bindings=7:0:6:0,11:1:3:42,12:1:5:0 exits=11:11,12:11,12:11 pairs=")
        );
    }

    fn sample() -> Projection {
        Projection {
            bindings: Bindings::new(),
            exits: vec![],
            entry: 42,
            catalog: vec![],
            runtime_provider_catalog: false,
            dormant_portable_crossings: false,
            bodies: vec![
                Body {
                    id: 42,
                    calls: vec![7],
                    rows: vec![(0, 0), (121, 1), (38, 2)],
                    fences: Vec::new(),
                },
                Body {
                    id: 7,
                    calls: vec![42],
                    rows: vec![(38, 3), (38, 4), (38, 5)],
                    fences: Vec::new(),
                },
                Body {
                    id: u64::MAX,
                    calls: vec![],
                    rows: vec![(38, 253)],
                    fences: Vec::new(),
                },
            ],
        }
    }

    #[test]
    fn installed_graph_is_closed_even_for_sparse_cycles() {
        let mut graph = sample();
        graph.check().unwrap();
        assert_eq!(
            graph.report(),
            "psisync-v6.4 dispatch entry=42 graph=42:0:7,7:3:42,18446744073709551615:6 pairs=00007901260226032604260526fd\n"
        );
        graph.bodies[1].calls.push(u64::MAX);
        assert!(graph.check().is_err());
        graph.bodies[1].calls.pop();
        graph.entry = u64::MAX;
        assert!(graph.check().is_err());
        graph.entry = 42;
        graph.bodies[2].calls.push(9);
        assert!(graph.check().is_err());
    }

    #[test]
    fn no_partial_or_ambiguous_installation() {
        let mut graph = sample();
        graph.entry = 2;
        assert!(graph.check().is_err());
        graph.entry = 42;
        graph.bodies[2].id = 0;
        assert!(graph.check().is_err());
        graph.bodies[2].id = 7;
        assert!(graph.check().is_err());
        graph.bodies[2].id = 99;
        graph.bodies[2].rows.clear();
        assert!(graph.check().is_err());
        graph.bodies.pop();
        graph.check().unwrap();
        graph.bodies[0].calls.clear();
        assert!(graph.check().is_err());
        graph.bodies.clear();
        assert!(graph.check().is_err());
    }

    #[test]
    fn live_catalog_call_requires_every_descriptor_and_its_callees() {
        let mut graph = sample();
        graph.catalog = vec![7];
        assert!(graph.check().is_err());
        graph.bodies[2].rows.push((111, 10));
        graph.catalog.clear();
        assert!(graph.check().is_err());
        graph.catalog = vec![99];
        assert!(graph.check().is_err());
        graph.catalog = vec![u64::MAX];
        graph.check().unwrap();
        graph.bodies[1].rows.push((111, 10));
        graph.catalog = vec![42, 7, 42];
        graph.check().unwrap();
        assert!(graph.report().contains(" catalog=42,7,42 pairs="));
        graph.bodies.push(Body {
            id: 11,
            calls: vec![u64::MAX],
            rows: vec![(0, 0)],
            fences: Vec::new(),
        });
        graph.catalog.push(11);
        assert!(matches!(
            graph.check(),
            Err(TerminalRuntimeError::UnsupportedSynchronization {
                machine: u64::MAX,
                tag: 38,
                fact: 253,
            })
        ));
        graph.bodies[2].rows[0] = (0, 0);
        graph.check().unwrap();
        graph.bodies[0].calls.clear();
        assert!(graph.check().is_err());
        for fact in u8::MIN..=u8::MAX {
            assert_eq!(allowed(111, fact, true), fact == 10);
            assert_eq!(allowed(111, fact, false), fact == 10);
        }
    }

    #[test]
    fn arithmetic_timer_and_synchronous_adapters_need_no_guest_callee() {
        let mut graph = sample();
        graph.bodies[0].calls.clear();
        graph.bodies[0].rows = vec![(38, 6), (38, 8), (38, 11), (38, 12), (38, 18)];
        graph.check().unwrap();
        graph.bodies[0].rows = vec![(38, 250)];
        assert!(matches!(
            graph.check(),
            Err(TerminalRuntimeError::UnsupportedSynchronization {
                tag: 38,
                fact: 250,
                ..
            })
        ));
        graph.bodies[0].rows = vec![(38, 252)];
        assert!(matches!(
            graph.check(),
            Err(TerminalRuntimeError::UnsupportedSynchronization {
                tag: 38,
                fact: 252,
                ..
            })
        ));
    }

    #[test]
    fn a_fence_requires_its_exact_typed_occurrence() {
        let mut graph = sample();
        graph.bodies[0].rows.push((76, 15));
        assert!(graph.check().is_err());
        graph.bodies[0]
            .fences
            .push((2, terminal_psi::FenceOrdering::Receive));
        assert!(graph.check().is_err());
        graph.bodies[0].fences[0].0 = 3;
        graph.check().unwrap();
        graph.bodies[0].rows.pop();
        assert!(graph.check().is_err());
    }

    #[test]
    fn only_a_checked_upgrade_can_run_in_the_serial_interpreter() {
        for live in [false, true] {
            for fact in u8::MIN..=u8::MAX {
                assert_eq!(allowed(78, fact, live), fact == 16);
                if live {
                    assert!(!allowed(77, fact, live));
                }
            }
        }
    }

    #[test]
    fn atomic_access_requires_the_typed_fact_even_in_dormant_bodies() {
        for live in [false, true] {
            for tag in 71..=76 {
                for fact in u8::MIN..=u8::MAX {
                    assert_eq!(allowed(tag, fact, live), tag < 76 && fact == 9);
                }
            }
        }
    }

    #[test]
    fn only_an_uninstalled_import_can_be_dormant() {
        let mut graph = sample();
        for row in [
            (0, 1),
            (38, 0),
            (38, 7),
            (38, 252),
            (38, 254),
            (38, 255),
            (121, 255),
            (255, 0),
        ] {
            graph.bodies[2].rows[0] = row;
            assert!(graph.check().is_err());
        }
        for tag in (71..=76).chain(121..=126).chain(147..=148).chain(170..=176) {
            graph.bodies[2].rows[0] = (tag, 0);
            assert!(graph.check().is_err());
        }
        graph.bodies[2].rows[0] = (0, 0);
        graph.check().unwrap();
    }

    #[test]
    fn every_body_rejects_unreviewed_effects_before_invocation() {
        for tag in [
            38, 76, 77, 111, 121, 122, 125, 141, 142, 152, 153, 170, 176, 255,
        ] {
            for index in [0, 2] {
                let mut graph = sample();
                graph.bodies[index].rows.push((tag, 255));
                assert!(matches!(
                    graph.check(),
                    Err(TerminalRuntimeError::UnsupportedSynchronization {
                        tag: rejected,
                        fact: 255,
                        ..
                    }) if rejected == tag
                ));
            }
        }
    }
}
