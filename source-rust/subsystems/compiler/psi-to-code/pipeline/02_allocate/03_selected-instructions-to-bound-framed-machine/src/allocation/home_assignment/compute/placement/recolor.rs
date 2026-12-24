// Bounded single-neighbor pressure repair and post-coloring fan-out copy
// coalescing run after greedy MRV placement.

pub(super) mod exchange;
use super::super::prepared_conflicts::DomainPair;
use super::{AllocationDomain, PreparedConflicts, RegisterHomeError, RegisterViewId};

pub(super) struct Unplaced<'errors> {
    first: Option<usize>, // First unplaced domain index; single-neighbor repair only runs if no second domain failed.
    errors: Option<&'errors mut Vec<RegisterHomeError>>, // When `Some`, collects every unplaced domain in original order for recovery.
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
            && repair(missing, domains, conflicts, homes)
        {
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
    domain
        .candidates_mask
        .iter_ones()
        .map(RegisterViewId)
        .chain(domain.candidates.iter().copied())
}

fn assign(
    domain: &AllocationDomain<'_>,
    view: RegisterViewId,
    homes: &mut [Option<RegisterViewId>],
) {
    homes[domain.leader().0 as usize] = Some(view);
    for member in &domain.extra_members {
        homes[member.virtual_register.0 as usize] = Some(view);
    }
}

// Both pressure repair and coalescing can move one neighbor. Never mutate a
// partial solution until both directed conflict rows have passed.
struct Exchange<'data, 'rows> {
    domains: &'data [AllocationDomain<'rows>],
    conflicts: &'data PreparedConflicts,
    homes: &'data mut [Option<RegisterViewId>],
    remaining: usize,
}

impl Exchange<'_, '_> {
    fn collides(
        &mut self,
        pair: DomainPair,
        view: RegisterViewId,
        other: RegisterViewId,
    ) -> Option<bool> {
        self.remaining = self.remaining.checked_sub(1)?;
        Some(if self.conflicts.uses_bitmasks() {
            self.conflicts
                .conflict_mask(pair, other)
                .contains(usize::from(view.0))
        } else {
            self.conflicts.conflicts_with_pair(pair, view, other)
        })
    }

    fn assigned(&self, index: usize) -> Option<RegisterViewId> {
        self.homes[self.domains[index].leader().0 as usize]
    }

    fn try_view(
        &mut self,
        index: usize,
        wanted: RegisterViewId,
        allow: impl Fn(usize, RegisterViewId, RegisterViewId, &[Option<RegisterViewId>]) -> bool,
    ) -> Option<()> {
        let mut blocker = None;
        for (neighbor, pair) in self.conflicts.get_constrained_neighbors_with_pair(index) {
            if self.collides(pair, wanted, self.assigned(neighbor)?)?
                && blocker.replace(neighbor).is_some()
            {
                return None;
            }
        }
        if let Some(blocker) = blocker {
            let old = self.assigned(blocker)?;
            let mut replacement = None;
            'search: for candidate in candidates(&self.domains[blocker]) {
                if candidate == old || !allow(blocker, old, candidate, self.homes) {
                    continue;
                }
                for (neighbor, pair) in self.conflicts.get_constrained_neighbors_with_pair(blocker)
                {
                    let other = if neighbor == index {
                        wanted
                    } else {
                        self.assigned(neighbor)?
                    };
                    if self.collides(pair, candidate, other)? {
                        continue 'search;
                    }
                }
                replacement = Some(candidate);
                break;
            }
            assign(&self.domains[blocker], replacement?, self.homes);
        }
        assign(&self.domains[index], wanted, self.homes);
        Some(())
    }
}

#[cold]
fn repair(
    missing: usize,
    domains: &[AllocationDomain<'_>],
    conflicts: &PreparedConflicts,
    homes: &mut [Option<RegisterViewId>],
) -> bool {
    #[cfg(feature = "allocation-research")]
    if std::env::var_os("OMEGA_RESEARCH_BASELINE").is_some() {
        return false;
    }
    let mut exchange = Exchange {
        domains,
        conflicts,
        homes,
        remaining: 4096,
    };
    candidates(&domains[missing]).any(|wanted| {
        exchange
            .try_view(missing, wanted, |_, _, _, _| true)
            .is_some()
    })
}

/// A single early copy can block a whole fan-out of later copies to the
/// same view. Revisit small fan-outs once all partners have a home. Debit
/// every vote the displaced neighbor could lose, even if it gets a new one.
pub(super) fn coalesce(
    domains: &[AllocationDomain<'_>],
    conflicts: &PreparedConflicts,
    homes: &mut [Option<RegisterViewId>],
    affinities: &super::PreparedAffinities,
    preference: &super::PreservationPreference,
    exchange_scratch: &mut exchange::ExchangeScratch,
) {
    if affinities.is_empty() {
        return;
    }
    #[cfg(feature = "allocation-research")]
    if std::env::var_os("OMEGA_RESEARCH_BASELINE").is_some() {
        return;
    }
    let max_view = homes
        .iter()
        .flatten()
        .map(|view| usize::from(view.0))
        .max()
        .unwrap_or(0);
    let mut inline_preserved = [false; crate::register_mask::RegisterMask::CAPACITY];
    let mut overflow_preserved = Vec::new();
    let used_preserved: &mut [bool] = if max_view < inline_preserved.len() {
        &mut inline_preserved[..max_view + 1]
    } else {
        overflow_preserved.resize(max_view + 1, false);
        &mut overflow_preserved
    };
    for view in homes.iter().flatten().copied() {
        preference.mark_used(view, used_preserved);
    }
    let introduces_no_new_save =
        |view: RegisterViewId| preference.slice_cost(view, used_preserved) <= 2;

    let mut exchange = Exchange {
        domains,
        conflicts,
        homes,
        remaining: 4096,
    };
    for (index, domain) in domains.iter().enumerate() {
        if exchange.remaining == 0 {
            break;
        }
        let partners = affinities.get_domain_affinities(index);
        if !(3..=16).contains(&partners.len())
            || (domain.candidates.len() < 2 && domain.candidates_mask.count_ones() < 2)
        {
            continue;
        }
        let Some(current) = exchange.assigned(index) else {
            continue;
        };
        let weight = |view: RegisterViewId| {
            partners
                .iter()
                .filter(|partner| {
                    partner.partner_domain_index() != Some(index)
                        && exchange
                            .homes
                            .get(partner.partner.0 as usize)
                            .copied()
                            .flatten()
                            == Some(view)
                })
                .map(|partner| usize::from(partner.weight))
                .sum::<usize>()
        };
        let previous = weight(current);
        let mut best = previous;
        let mut wanted = current;
        for partner in partners {
            let Some(view) = exchange
                .homes
                .get(partner.partner.0 as usize)
                .copied()
                .flatten()
            else {
                continue;
            };
            if view == current || view == wanted || !introduces_no_new_save(view) {
                continue;
            }
            let votes = weight(view);
            if votes > best && candidates(domain).any(|candidate| candidate == view) {
                wanted = view;
                best = votes;
            }
        }
        if best == previous {
            continue;
        }
        // Counting lost votes and all shared edges also covers affinities between the
        // two moving domains. The strict gain pays for any lost matches.
        let _ = exchange.try_view(index, wanted, |blocker, old, replacement, assigned| {
            introduces_no_new_save(replacement)
                && affinities.get_domain_affinities(blocker).len() <= 16
                && affinities
                    .get_domain_affinities(blocker)
                    .iter()
                    .filter(|peer| {
                        peer.partner_domain_index() == Some(index)
                            || assigned.get(peer.partner.0 as usize).copied().flatten() == Some(old)
                    })
                    .map(|partner| usize::from(partner.weight))
                    .sum::<usize>()
                    < best - previous
        });
    }
    exchange::improve_reusing(
        domains,
        conflicts,
        homes,
        affinities,
        preference,
        exchange_scratch,
    );
}

#[cfg(test)]
mod tests {
    use super::super::compute_function;
    use super::*;
    use register_environment::baseline_target_register_environment;
    use register_homes::{FunctionAllocationLegality, VirtualRegisterAllocationLegality};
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
        let mut legality_rows = Vec::new();
        let mut ranges = FunctionLiveRanges {
            machine,
            block_domains: Vec::new(),
            virtual_occurrences: Box::new([]),
            virtual_fixed_constraints: Box::new([]),
            virtual_fragments: Box::new([]),
            virtual_edge_connectors: Box::new([]),
            arch_actions: Box::new([]),
            arch_fragments: Box::new([]),
            arch_edge_connectors: Box::new([]),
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
        let mut virtual_fragments = Vec::new();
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
            legality_rows.push((
                virtual_register,
                class,
                vec![(block, start, end, candidates.into())],
                Vec::new(),
                Vec::new(),
            ));
            let frag_start = virtual_fragments.len();
            virtual_fragments.push(LiveRangeFragment { block, start, end });
            ranges.virtual_registers.push(VirtualLiveRange {
                virtual_register,
                class,
                occurrences: selected_instructions::LiveRangeSlice::EMPTY,
                fixed_constraints: selected_instructions::LiveRangeSlice::EMPTY,
                fragments: selected_instructions::LiveRangeSlice::from_parts(frag_start, 1),
                edge_connectors: selected_instructions::LiveRangeSlice::EMPTY,
            });
        }
        ranges.virtual_fragments = virtual_fragments.into_boxed_slice();
        let legality = FunctionAllocationLegality::from_register_spans(machine, legality_rows);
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

    #[test]
    fn recolor_coalesces_fanout_into_already_saved_callee_saved_view() {
        use super::super::{PreparedAffinities, PreservationPreference};
        use crate::register_mask::RegisterMask;
        use selected_instructions::CopyAffinity;

        let environment = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
        let physical = environment.physical();
        let rax = physical.model().view_named("rax").unwrap().id;
        let rcx = physical.model().view_named("rcx").unwrap().id;
        let rbx = physical.model().view_named("rbx").unwrap().id;
        let class = physical.model().view(rax).unwrap().class;
        let machine = MachineId::new(1).unwrap();
        let block = SelectedBlockId(0);

        let all_candidates = RegisterMask::bit(usize::from(rax.0))
            | RegisterMask::bit(usize::from(rcx.0))
            | RegisterMask::bit(usize::from(rbx.0));
        let leg: Vec<_> = (0..5)
            .map(|reg_id| VirtualRegisterAllocationLegality {
                virtual_register: VirtualRegisterId(reg_id),
                class,
                spans: register_homes::LegalitySpanSlice::EMPTY,
                early_clobber_points: Vec::new(),
                entry_transitions: Vec::new(),
            })
            .collect();
        let domains: Vec<_> = leg
            .iter()
            .enumerate()
            .map(|(index, register)| AllocationDomain {
                leader_member: register,
                extra_members: Vec::new(),
                first_point: LiveRangePoint(index as u32),
                candidates_mask: if index == 1 {
                    RegisterMask::bit(usize::from(rbx.0))
                } else {
                    all_candidates
                },
                candidates: Vec::new(),
            })
            .collect();
        let domain_of = [0u32, 1, 2, 3, 4];
        // Domain 0 has a 3-copy fan-out to domains 1, 2, 3 (all already in callee-saved `rbx`).
        // Domain 4 blocks `rbx` for domain 0, but can move to `rcx` (call-clobbered).
        let ranges = FunctionLiveRanges {
            machine,
            block_domains: Vec::new(),
            virtual_occurrences: Box::new([]),
            virtual_fixed_constraints: Box::new([]),
            virtual_fragments: Box::new([]),
            virtual_edge_connectors: Box::new([]),
            arch_actions: Box::new([]),
            arch_fragments: Box::new([]),
            arch_edge_connectors: Box::new([]),
            virtual_registers: Vec::new(),
            architectural_units: Vec::new(),
            interference: vec![VirtualInterference {
                lower: VirtualRegisterId(0),
                higher: VirtualRegisterId(4),
            }]
            .into(),
            tied_pairs: Vec::new(),
            edge_transfers: Vec::new(),
            copy_affinities: vec![
                CopyAffinity {
                    block,
                    instruction: SelectedInstructionId(0),
                    source: VirtualRegisterId(1),
                    destination: VirtualRegisterId(0),
                },
                CopyAffinity {
                    block,
                    instruction: SelectedInstructionId(1),
                    source: VirtualRegisterId(2),
                    destination: VirtualRegisterId(0),
                },
                CopyAffinity {
                    block,
                    instruction: SelectedInstructionId(2),
                    source: VirtualRegisterId(3),
                    destination: VirtualRegisterId(0),
                },
            ],
            consecutive_tuples: Vec::new(),
            early_clobbers: Vec::new(),
        };
        let affinities =
            PreparedAffinities::new(domains.len(), &domain_of, &ranges.copy_affinities);
        let conflicts =
            PreparedConflicts::new(0, &domains, &domain_of, &ranges, physical, &affinities)
                .unwrap();
        let preference =
            PreservationPreference::with_avoided_views(physical, RegisterMask::EMPTY, &[]);

        let mut homes = [Some(rax), Some(rbx), Some(rbx), Some(rbx), Some(rbx)];
        let mut exchange_scratch = exchange::ExchangeScratch::default();
        coalesce(
            &domains,
            &conflicts,
            &mut homes,
            &affinities,
            &preference,
            &mut exchange_scratch,
        );
        assert_eq!(
            homes[0],
            Some(rbx),
            "fan-out domain should coalesce into already-saved callee-saved rbx"
        );
        assert_ne!(
            homes[4],
            Some(rbx),
            "interfering blocker must be displaced out of rbx"
        );
    }
}
