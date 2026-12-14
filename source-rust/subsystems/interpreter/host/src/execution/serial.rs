//! The host owns the final installation. Neither a retained projection nor
//! an approval supplied by the guest can be used to construct an invocation.

use super::TerminalRuntimeError;
use super::host_imports::InstalledAdapters;
use std::fmt::Write as _;
use terminal_interpreter::{TerminalExecutionStatus, TerminalInstance, TerminalInstanceError};

#[derive(Debug, PartialEq, Eq)]
struct Body {
    id: u64,
    calls: Vec<u64>,
    rows: Vec<(u8, u8)>,
}

// A boundary call and a completion may have different resolutions. Keep
// the installed origin and exact local target (zero for host or absent).
type Bindings = std::collections::BTreeMap<(u64, bool), (u8, u64)>;

struct Projection {
    bindings: Bindings,
    entry: u64,
    catalog: Vec<u64>,
    bodies: Vec<Body>,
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
        let entry = instance.visit_synchronization_bindings(
            cohort,
            &adapters.descriptors,
            &adapters.numeric,
            &adapters.timers,
            |owner, row, fact, provider| {
                let tag = row.tag();
                if let Some(key) = row.boundary_slot() {
                    let value = (fact, provider.map_or(0, |machine| machine.get()));
                    if bindings.insert(key, value).is_some_and(|old| old != value) {
                        complete = false;
                    }
                }
                let Some(machine) = owner else {
                    // Global obligations have no body and cannot be discharged
                    // by excluding a dormant machine.
                    complete = false;
                    return;
                };
                let id = machine.id.get();
                if bodies.last().is_none_or(|body| body.id != id) {
                    bodies.push(Body {
                        id,
                        calls: machine
                            .module_invocations()
                            .map(|call| call.inputs.callee.get())
                            .collect(),
                        rows: Vec::new(),
                    });
                }
                let body = bodies.last_mut().expect("current machine just established");
                // A direct call in the same body cannot substitute for
                // a missing edge from an installed local provider.
                if matches!((tag, fact), (38, 2 | 3)) != provider.is_some() {
                    complete = false;
                }
                if let Some(target) = provider {
                    body.calls.push(target.get());
                }
                computed |= (tag, fact) == (111, 10);
                body.rows.push((tag, fact));
            },
        )?;
        // Compare the entire roster in order. Adjacent duplicate IDs
        // must not look like extra rows of a single machine.
        let module = instance.program().module();
        let machines = &module.machines;
        if !bodies
            .iter()
            .map(|body| body.id)
            .eq(machines.iter().map(|m| m.id.get()))
        {
            return None;
        }
        let catalog = if computed {
            module
                .execution
                .callables
                .descriptors
                .iter()
                .map(|d| d.machine.get())
                .collect()
        } else {
            Vec::new()
        };
        complete.then_some(Self {
            bindings,
            catalog,
            entry: entry.get(),
            bodies,
        })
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
        let offers: std::collections::BTreeSet<_> = module
            .interfaces
            .provider_candidates
            .iter()
            .map(|row| (row.boundary.get(), row.candidate.get()))
            .collect();
        let mut used = std::collections::BTreeSet::new();
        let mut expected = Vec::<Body>::new();
        let mut complete = true;
        terminal_codec::visit_synchronization_rows_at(
            module,
            Some(terminal_psi::TargetMachineCallable::Machine(entry)),
            |owner, row| {
                let Some(machine) = owner else {
                    complete = false;
                    return;
                };
                let id = machine.id.get();
                if expected.last().is_none_or(|b| b.id != id) {
                    expected.push(Body {
                        id,
                        calls: machine
                            .module_invocations()
                            .map(|call| call.inputs.callee.get())
                            .collect(),
                        rows: Vec::new(),
                    });
                }
                let body = expected.last_mut().expect("machine just established");
                let fact = match row {
                    Row::Other(0) => 0,
                    Row::MayBlock => 1,
                    Row::Atomic(_) => 9,
                    Row::CatalogCall => 10,
                    Row::Other(_) => 255,
                    Row::BoundaryCall(_) | Row::ProcessExit(_) => {
                        let key = row.boundary_slot().expect("boundary row");
                        let Some(&(fact, target)) = self.bindings.get(&key) else {
                            complete = false;
                            return;
                        };
                        used.insert(key);
                        if !resolution(key.1, fact, target) {
                            complete = false;
                        }
                        if target != 0 {
                            if !offers.contains(&(key.0, target)) {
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
                .map(|d| d.machine.get()))
        } else {
            self.catalog.is_empty()
        };
        complete && same_catalog && used.len() == self.bindings.len() && self.bodies == expected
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
        if ids.first().is_none_or(|(id, _)| *id == 0)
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
            for &(tag, fact) in &body.rows {
                if !allowed(tag, fact, live[slot]) {
                    return Err(TerminalRuntimeError::UnsupportedSynchronization {
                        machine: body.id,
                        tag,
                        fact,
                    });
                }
            }
        }
        if present == self.catalog.is_empty()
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
        for (&(id, exit), &(fact, target)) in &self.bindings {
            write!(bindings, "{sep}{id}:{}:{fact}:{target}", u8::from(exit)).unwrap();
            sep = ",";
        }
        let mut catalog = String::new();
        let mut sep = " catalog=";
        for id in &self.catalog {
            write!(catalog, "{sep}{id}").unwrap();
            sep = ",";
        }
        format!(
            "psisync-v6.2 dispatch entry={} graph={graph}{bindings}{catalog} pairs={pairs}\n",
            self.entry
        )
    }
}

// Keep this finite decision in the fragment reviewed by the Lean checker.
fn resolution(exit: bool, fact: u8, target: u64) -> bool {
    match (exit, fact) {
        (false, 2) | (true, 3) => target != 0,
        (false, 4 | 6 | 8 | 253) | (true, 5) => target == 0,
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
        (38, 253) => !live,
        _ => false,
    }
}

pub(super) struct Invocation<'host, 'artifact> {
    instance: TerminalInstance<'host, 'artifact>,
    report: String,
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
            report: projection.report(),
        })
    }

    pub(super) fn prepare_hosted(
        instance: TerminalInstance<'host, 'artifact>,
        artifact: &terminal_codec::CanonicalTerminalArtifact,
        cohort: Option<semantic_vocabulary::MachineId>,
        installed_entry: semantic_vocabulary::MachineId,
        adapters: &InstalledAdapters,
        strict_serial: bool,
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
        let closed_module = artifact.closed_module().module();
        let ordinary_root = Some(terminal_psi::TargetMachineCallable::Machine(
            installed_entry,
        ));
        if strict_serial || module_requires_serial_admission(closed_module, ordinary_root) {
            return Self::prepare(instance, artifact, cohort, adapters);
        }
        let Some(projection) = Projection::capture(&instance, cohort, adapters) else {
            return Ok(Self {
                instance,
                report: String::new(),
            });
        };
        if projection.check().is_err() {
            return Ok(Self {
                instance,
                report: String::new(),
            });
        }
        if !projection.matches(closed_module) {
            return Err(TerminalRuntimeError::InvalidProvision(
                "Psi synchronization admission requires matching calls and provider bindings",
            ));
        }
        Ok(Self {
            instance,
            report: projection.report(),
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
        self.report
    }
}

/// Structural invalidity (`255`: missing/unknown entry, empty body, illegal
/// atomic ordering) and closed-worker synchronization tags (`170..=176`) always
/// force strict closed serial admission (which fails closed). Ordinary hosted
/// programs outside the Lean-checked `PSISYNC-V6.2` closed-serial fragment
/// require strict admission only when requested by the host (`strict_serial`).
pub(super) fn module_requires_serial_admission(
    module: &terminal_psi::TerminalModule,
    root: Option<terminal_psi::TargetMachineCallable>,
) -> bool {
    terminal_codec::first_disallowed_ordinary_row(module, root).is_some()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn provider_kind_and_target_are_both_mandatory() {
        for fact in u8::MIN..=u8::MAX {
            assert_eq!(resolution(false, fact, 0), matches!(fact, 4 | 6 | 8 | 253));
            assert_eq!(resolution(true, fact, 0), fact == 5);
            assert_eq!(resolution(false, fact, u64::MAX), fact == 2);
            assert_eq!(resolution(true, fact, u64::MAX), fact == 3);
        }
        let mut graph = sample();
        graph.bindings.insert((11, true), (3, 42));
        graph.bindings.insert((7, false), (6, 0));
        assert!(
            graph
                .report()
                .contains(" bindings=7:0:6:0,11:1:3:42 pairs=")
        );
    }

    fn sample() -> Projection {
        Projection {
            bindings: Bindings::new(),
            entry: 42,
            catalog: vec![],
            bodies: vec![
                Body {
                    id: 42,
                    calls: vec![7],
                    rows: vec![(0, 0), (121, 1), (38, 2)],
                },
                Body {
                    id: 7,
                    calls: vec![42],
                    rows: vec![(38, 3), (38, 4), (38, 5)],
                },
                Body {
                    id: u64::MAX,
                    calls: vec![],
                    rows: vec![(38, 253)],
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
            "psisync-v6.2 dispatch entry=42 graph=42:0:7,7:3:42,18446744073709551615:6 pairs=00007901260226032604260526fd\n"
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
    fn arithmetic_and_timer_adapters_need_no_guest_callee() {
        let mut graph = sample();
        graph.bodies[0].calls.clear();
        graph.bodies[0].rows = vec![(38, 6), (38, 8)];
        graph.check().unwrap();
        graph.bodies[0].rows = vec![(38, 252)];
        assert!(graph.check().is_err());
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
    fn serial_admission_gate_triggers_for_disallowed_ordinary_rows_only() {
        let fixture_bytes = include_bytes!(
            "../../../../../../tests/fixtures/calls/run/scalar_contract_route_exit/linux_x86_64.psi"
        );
        let artifact = terminal_codec::CanonicalTerminalArtifact::from_bytes(fixture_bytes)
            .expect("decode scalar fixture");
        let base_module = artifact.semantic_module().clone();
        assert!(!module_requires_serial_admission(
            &base_module,
            base_module.entry
        ));

        // Ordinary Omega features outside PSISYNC-V6.2 (atomic fences,
        // suspension plans) do not force strict serial refusal on ordinary
        // hosted runs; explicit strict-serial invocations still refuse them
        // through `allowed`/`Projection::check`.
        let mut fence_module = base_module.clone();
        fence_module.machines[0].blocks[0]
            .operations
            .push(terminal_psi::Operation::unsuspended(
                semantic_vocabulary::OperationId::new(9001).unwrap(),
                terminal_psi::OperationResult::Unit,
                terminal_psi::OperationKind::AtomicFence {
                    ordering: language_core::atomic::FenceOrdering::ReceivePublish,
                },
            ));
        assert!(!module_requires_serial_admission(
            &fence_module,
            fence_module.entry
        ));
        assert!(!allowed(76, 255, true));

        let mut suspension_module = base_module.clone();
        suspension_module.execution.suspension_call_plan_count = 1;
        assert!(!module_requires_serial_admission(
            &suspension_module,
            suspension_module.entry
        ));

        // Structural invalidity (missing entry, empty machine, illegal atomic
        // ordering -> tag 255) always triggers fail-closed serial admission.
        assert!(module_requires_serial_admission(&base_module, None));
        let mut illegal_atomic_module = base_module;
        illegal_atomic_module.machines[0].blocks[0].operations.push(
            terminal_psi::Operation::unsuspended(
                semantic_vocabulary::OperationId::new(9002).unwrap(),
                terminal_psi::OperationResult::Unit,
                terminal_psi::OperationKind::AtomicAccess {
                    place: semantic_vocabulary::PlaceId::new(1).unwrap(),
                    path: Vec::new(),
                    event: terminal_psi::AtomicAccessEvent::Load {
                        ordering: terminal_psi::MemoryOrdering::Publish,
                    },
                    resident_obligation: None,
                },
            ),
        );
        assert!(module_requires_serial_admission(
            &illegal_atomic_module,
            illegal_atomic_module.entry
        ));
    }
}
