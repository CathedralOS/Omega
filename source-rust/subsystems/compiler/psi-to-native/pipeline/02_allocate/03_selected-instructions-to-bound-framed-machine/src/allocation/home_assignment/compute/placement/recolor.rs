//! Repair a single unplaced domain after greedy assignment. Waiting until the
//! end keeps the queue, pruned candidates and partner votes out of the repair.

use super::super::prepared_conflicts::DomainPair;
use super::{AllocationDomain, PreparedConflicts, RegisterHomeError, RegisterViewId};

pub(super) struct Unplaced<'errors> {
    first: Option<usize>,
    errors: Option<&'errors mut Vec<RegisterHomeError>>,
}

impl<'errors> Unplaced<'errors> {
    pub(super) fn new(errors: Option<&'errors mut Vec<RegisterHomeError>>) -> Self {
        Self {
            first: None,
            errors,
        }
    }

    pub(super) fn record(
        &mut self,
        function: usize,
        domains: &[AllocationDomain<'_>],
        domain: usize,
    ) -> Result<(), RegisterHomeError> {
        let failure = |index: usize| RegisterHomeError::NoCompatibleHome {
            function,
            register: domains[index].leader().0,
        };
        // Callers collecting pressure need every failure in its original order.
        // Others can stop as soon as a second missing home rules out repair.
        #[cfg(feature = "allocation-research")]
        if self.errors.is_none() && std::env::var_os("OMEGA_RESEARCH_BASELINE").is_some() {
            return Err(failure(domain));
        }
        if let Some(errors) = &mut self.errors {
            errors.push(failure(domain));
        } else if let Some(first) = self.first {
            return Err(failure(first));
        }
        self.first.get_or_insert(domain);
        Ok(())
    }

    pub(super) fn resolve(
        self,
        function: usize,
        domains: &[AllocationDomain<'_>],
        conflicts: &PreparedConflicts,
        homes: &mut [Option<RegisterViewId>],
    ) -> Result<(), RegisterHomeError> {
        let Some(missing) = self.first else {
            return Ok(());
        };
        if self
            .errors
            .as_deref()
            .is_none_or(|errors| errors.len() == 1)
            && let Some((wanted, blocker, replacement)) =
                find_recoloring(missing, domains, conflicts, homes)
        {
            for (index, view) in [(blocker, replacement), (missing, wanted)] {
                let domain = &domains[index];
                homes[domain.leader().0 as usize] = Some(view);
                for member in &domain.extra_members {
                    homes[member.virtual_register.0 as usize] = Some(view);
                }
            }
            if let Some(errors) = self.errors {
                errors.pop();
            }
            return Ok(());
        }
        Err(RegisterHomeError::NoCompatibleHome {
            function,
            register: domains[missing].leader().0,
        })
    }
}

fn candidates<'domain>(
    domain: &'domain AllocationDomain<'_>,
) -> impl Iterator<Item = RegisterViewId> + 'domain {
    let mut mask = domain.candidates_mask;
    std::iter::from_fn(move || {
        if mask == 0 {
            return None;
        }
        let view = RegisterViewId(mask.trailing_zeros() as u16);
        mask &= mask - 1;
        Some(view)
    })
    .chain(domain.candidates.iter().copied())
}

#[cold]
fn find_recoloring(
    missing: usize,
    domains: &[AllocationDomain<'_>],
    conflicts: &PreparedConflicts,
    homes: &[Option<RegisterViewId>],
) -> Option<(RegisterViewId, usize, RegisterViewId)> {
    #[cfg(feature = "allocation-research")]
    if std::env::var_os("OMEGA_RESEARCH_BASELINE").is_some() {
        return None;
    }
    // Bound work even for large cliques and wide physical models. Treat an
    // exhausted budget or incomplete neighbor as ordinary unresolved pressure.
    let mut remaining = 4096usize;
    let mut collides = |pair: DomainPair, view: RegisterViewId, other: RegisterViewId| {
        remaining = remaining.checked_sub(1)?;
        Some(if conflicts.uses_bitmasks() {
            conflicts.conflict_mask(pair, other) & (1u128 << view.0) != 0
        } else {
            conflicts.conflicts_with_pair(pair, view, other)
        })
    };
    let assigned = |index: usize| homes[domains[index].leader().0 as usize];
    'wanted: for wanted in candidates(&domains[missing]) {
        let mut blocker = None;
        for (neighbor, pair) in conflicts.get_constrained_neighbors_with_pair(missing) {
            if collides(pair, wanted, assigned(neighbor)?)? {
                if blocker.is_some() {
                    continue 'wanted;
                }
                blocker = Some(neighbor);
            }
        }
        let blocker = blocker?;
        // Check the moved domain against every neighbor, including the new
        // assignment. Its own row gives the correct direction for early defs.
        'replacement: for replacement in candidates(&domains[blocker]) {
            for (neighbor, pair) in conflicts.get_constrained_neighbors_with_pair(blocker) {
                let other = if neighbor == missing {
                    wanted
                } else {
                    assigned(neighbor)?
                };
                if collides(pair, replacement, other)? {
                    continue 'replacement;
                }
            }
            return Some((wanted, blocker, replacement));
        }
    }
    None
}

#[cfg(test)]
mod tests {
    use super::super::compute_function;
    use super::*;
    use register_environment::baseline_target_register_environment;
    use register_homes::{
        FunctionAllocationLegality, VirtualLegalitySpan, VirtualRegisterAllocationLegality,
    };
    use selected_instructions::{
        DistinctUseDefTie, FunctionLiveRanges, LiveRangeFragment, LiveRangePoint, LivenessPosition,
        SelectedBlockId, SelectedInstructionId, VirtualInterference, VirtualLiveRange,
        VirtualRegisterId,
    };
    use semantic_vocabulary::MachineId;
    use target::NativeTarget;

    // A, B and C form a clique. A is tied to a later result. Greedy chooses
    // the first view for A and leaves B and C competing for the same view.
    fn check_triangle(target: NativeTarget, names: [&str; 4], feasible: bool) {
        let environment = baseline_target_register_environment(target).unwrap();
        let physical = environment.physical();
        let [first, spare, alias, other] =
            names.map(|name| physical.model().view_named(name).unwrap().id);
        let machine = MachineId::new(1).unwrap();
        let block = SelectedBlockId(0);
        let mut legality = FunctionAllocationLegality {
            machine,
            virtual_registers: Vec::new(),
        };
        let mut ranges = FunctionLiveRanges {
            machine,
            block_domains: Vec::new(),
            virtual_registers: Vec::new(),
            architectural_units: Vec::new(),
            interference: [(0, 1), (0, 2), (1, 2)]
                .map(|(lower, higher)| VirtualInterference {
                    lower: VirtualRegisterId(lower),
                    higher: VirtualRegisterId(higher),
                })
                .to_vec()
                .into(),
            tied_pairs: Vec::new(),
            edge_transfers: Vec::new(),
            copy_affinities: Vec::new(),
            consecutive_tuples: Vec::new(),
            early_clobbers: Vec::new(),
        };
        for (index, candidates) in [
            [first, spare],
            [alias, other],
            [alias, other],
            [first, spare],
        ]
        .into_iter()
        .enumerate()
        {
            let virtual_register = VirtualRegisterId(index as u32);
            let class = physical.model().views[usize::from(candidates[0].0)].class;
            let (start, end) = if index == 3 {
                (LiveRangePoint(7), LiveRangePoint(9))
            } else {
                (LiveRangePoint(index as u32), LiveRangePoint(7))
            };
            legality
                .virtual_registers
                .push(VirtualRegisterAllocationLegality {
                    virtual_register,
                    class,
                    spans: vec![VirtualLegalitySpan {
                        block,
                        start,
                        end,
                        candidates: candidates.into(),
                    }],
                    early_clobber_points: Vec::new(),
                    entry_transitions: Vec::new(),
                });
            ranges.virtual_registers.push(VirtualLiveRange {
                virtual_register,
                class,
                occurrences: Vec::new(),
                fixed_constraints: Vec::new(),
                fragments: vec![LiveRangeFragment { block, start, end }],
                edge_connectors: Vec::new(),
            });
        }
        ranges.tied_pairs.push(DistinctUseDefTie {
            block,
            position: LivenessPosition(3),
            instruction: SelectedInstructionId(3),
            use_operand: 0,
            use_virtual_register: VirtualRegisterId(0),
            use_point: LiveRangePoint(6),
            def_operand: 1,
            def_virtual_register: VirtualRegisterId(3),
            def_point: LiveRangePoint(7),
            class: ranges.virtual_registers[0].class,
        });
        for collect in [false, true] {
            let mut errors = Vec::new();
            let result = compute_function(
                0,
                &legality,
                &ranges,
                None,
                physical,
                collect.then_some(&mut errors),
            );
            if feasible {
                let views: Vec<_> = result
                    .unwrap()
                    .assignments
                    .iter()
                    .map(|home| home.view)
                    .collect();
                assert_eq!(views, [spare, other, alias, spare]);
                assert!(errors.is_empty());
            } else {
                assert!(matches!(
                    result,
                    Err(RegisterHomeError::NoCompatibleHome {
                        function: 0,
                        register: 2
                    })
                ));
                assert_eq!(errors.len(), usize::from(collect));
            }
        }
    }

    #[test]
    fn recolor_moves_tied_members_across_narrow_and_wide_view_sets() {
        check_triangle(
            NativeTarget::linux_x64(),
            ["rax", "rcx", "eax", "edx"],
            true,
        );
        check_triangle(NativeTarget::linux_arm64(), ["x0", "x1", "w0", "w2"], true);
        check_triangle(
            NativeTarget::linux_arm64(),
            ["q22", "q23", "q22", "q24"],
            true,
        );
    }

    #[test]
    fn recolor_refuses_replacements_aliasing_a_live_neighbor() {
        check_triangle(
            NativeTarget::linux_x64(),
            ["rax", "rcx", "eax", "ecx"],
            false,
        );
        check_triangle(NativeTarget::linux_arm64(), ["x0", "x1", "w0", "w1"], false);
    }
}
