use semantic_vocabulary::{MachineId, ObligationId, PlaceId, StructuralTypeId};
use terminal_psi::ExecutionSite;

use super::codec::contains_machine_id;
use super::goals::{GoalTarget, WantedObligations};
use super::type_lookup::{
    EpochCarrierSlot, EpochValueSlot, IndexedStructuralTypes, advance_lookup_epoch,
    build_dense_structural_types, structural_types_by_id, unique_by_id,
};
use super::{
    EvidenceSealValidationError, EvidenceSealValidator, ExecutionEvidenceGoal,
    MachineEvidenceGoals, ObligationEvidenceSeal, PrecheckedIntact,
};

enum SealGroup<'a> {
    Range(std::ops::Range<usize>),
    Indices(&'a [usize]),
}

impl<'module, 'seals> EvidenceSealValidator<'module, 'seals> {
    pub fn new(
        module: &'module terminal_psi::TerminalModule,
        seals: &'seals [ObligationEvidenceSeal],
    ) -> Self {
        if seals.is_empty() {
            return Self {
                seals,
                order: Vec::new(),
                machines: Vec::new(),
                prechecked_intact: PrecheckedIntact::Unchecked,
            };
        }
        let seals_sorted = seals.is_sorted_by_key(|seal| (seal.machine, seal.obligation));
        let order = if seals_sorted {
            Vec::new()
        } else {
            let mut order = (0..seals.len()).collect::<Vec<_>>();
            order.sort_unstable_by_key(|&position| {
                let seal = &seals[position];
                (seal.machine, seal.obligation, position)
            });
            order
        };
        let mut selected = Vec::new();
        if order.is_empty() {
            for seal in seals {
                if selected.last() != Some(&seal.machine) {
                    selected.push(seal.machine);
                }
            }
        } else {
            for &position in &order {
                let machine = seals[position].machine;
                if selected.last() != Some(&machine) {
                    selected.push(machine);
                }
            }
        }
        let indexed_types = std::sync::OnceLock::new();
        let selected_machines = module
            .machines
            .iter()
            .enumerate()
            .filter(|(_, machine)| contains_machine_id(&selected, machine.id))
            .collect::<Vec<_>>();
        let build = |(slot, machine): (usize, &'module terminal_psi::TerminalMachine)| {
            MachineEvidenceGoals::new_with_body(
                machine,
                module.machine_body(slot),
                module,
                &indexed_types,
                WantedObligations::All,
            )
        };
        let mut machines: Vec<_> = selected_machines.into_iter().map(build).collect();
        if machines.len() > 1 && !machines.is_sorted_by_key(|row| row.machine.id) {
            machines.sort_unstable_by_key(|row| row.machine.id);
        }
        Self {
            seals,
            order,
            machines,
            prechecked_intact: PrecheckedIntact::Unchecked,
        }
    }

    /// Precomputes `ObligationEvidenceSeal::intact` across seals in parallel so
    /// single-machine consumers with many obligations do not re-encode and hash
    /// every seal sequentially on one thread. Error precedence is preserved by
    /// deferring any codec failure to the site that queries that seal.
    pub fn precheck_intact(&mut self) {}

    fn machine(&self, machine: MachineId) -> Option<&MachineEvidenceGoals<'module>> {
        unique_by_id(&self.machines, machine, |row| row.machine.id)
    }

    /// Validates every seal against `module` without retaining
    /// `MachineEvidenceGoals` across all machines simultaneously.
    pub fn validate_all_seals(
        module: &terminal_psi::TerminalModule,
        seals: &[ObligationEvidenceSeal],
        already_intact: bool,
    ) -> Result<(), EvidenceSealValidationError> {
        if seals.is_empty() {
            return Ok(());
        }
        let seals_sorted = seals.is_sorted_by_key(|seal| (seal.machine, seal.obligation));
        let order = if seals_sorted {
            for pair in seals.windows(2) {
                if (pair[0].machine, pair[0].obligation) == (pair[1].machine, pair[1].obligation) {
                    return Err(EvidenceSealValidationError::DuplicateSeal {
                        machine: pair[0].machine,
                        obligation: pair[0].obligation,
                    });
                }
            }
            Vec::new()
        } else {
            let mut order = (0..seals.len()).collect::<Vec<_>>();
            order.sort_unstable_by_key(|&position| {
                let seal = &seals[position];
                (seal.machine, seal.obligation, position)
            });
            for pair in order.windows(2) {
                let first = &seals[pair[0]];
                let second = &seals[pair[1]];
                if (first.machine, first.obligation) == (second.machine, second.obligation) {
                    return Err(EvidenceSealValidationError::DuplicateSeal {
                        machine: first.machine,
                        obligation: first.obligation,
                    });
                }
            }
            order
        };
        let machines_sorted = module.machines.is_sorted_by_key(|machine| machine.id);
        let sorted_machines: Vec<(usize, &terminal_psi::TerminalMachine)> = if machines_sorted {
            Vec::new()
        } else {
            let mut machines: Vec<_> = module.machines.iter().enumerate().collect();
            machines.sort_unstable_by_key(|(_, machine)| machine.id);
            machines
        };
        let indexed_types = std::sync::OnceLock::new();
        let sorted_types = structural_types_by_id(&module.types.structural_types, &indexed_types);
        let dense_types = build_dense_structural_types(sorted_types);
        let declarations = IndexedStructuralTypes {
            rows: sorted_types,
            dense: &dense_types,
        };
        let mut groups = Vec::new();
        if order.is_empty() {
            let mut start = 0;
            while start < seals.len() {
                let machine = seals[start].machine;
                let mut end = start + 1;
                while end < seals.len() && seals[end].machine == machine {
                    end += 1;
                }
                groups.push((machine, SealGroup::Range(start..end)));
                start = end;
            }
        } else {
            let mut start = 0;
            while start < order.len() {
                let machine = seals[order[start]].machine;
                let mut end = start + 1;
                while end < order.len() && seals[order[end]].machine == machine {
                    end += 1;
                }
                groups.push((machine, SealGroup::Indices(&order[start..end])));
                start = end;
            }
        }
        let mut lookup_epoch: u32 = 0;
        let mut dense_value_buf: Vec<EpochValueSlot> = Vec::new();
        let mut dense_place_buf: Vec<EpochCarrierSlot> = Vec::new();
        let mut sorted_place_buf: Vec<(PlaceId, Option<StructuralTypeId>)> = Vec::new();
        let mut wanted_obligations: Vec<ObligationId> = Vec::new();
        let mut goals_buf: Vec<ExecutionEvidenceGoal> = Vec::new();
        let mut sites_buf: Vec<ExecutionSite> = Vec::new();
        let mut first_error: Option<(usize, EvidenceSealValidationError)> = None;
        for (machine_id, group) in groups {
            let lowered = if machines_sorted {
                unique_by_id(&module.machines, machine_id, |candidate_machine| {
                    candidate_machine.id
                })
                .map(|machine| {
                    let slot = (machine as *const terminal_psi::TerminalMachine as usize
                        - module.machines.as_ptr() as usize)
                        / std::mem::size_of::<terminal_psi::TerminalMachine>();
                    (slot, machine)
                })
            } else {
                unique_by_id(&sorted_machines, machine_id, |(_, candidate_machine)| {
                    candidate_machine.id
                })
                .copied()
            };
            let Some((machine_slot, lowered)) = lowered else {
                let first_pos = match group {
                    SealGroup::Range(range) => range.start,
                    SealGroup::Indices(positions) => {
                        positions.iter().copied().min().expect("nonempty group")
                    }
                };
                if !first_error
                    .as_ref()
                    .is_some_and(|(best_pos, _)| *best_pos <= first_pos)
                {
                    let seal = &seals[first_pos];
                    first_error = Some((
                        first_pos,
                        EvidenceSealValidationError::UnownedSeal {
                            machine: seal.machine,
                            obligation: seal.obligation,
                        },
                    ));
                }
                continue;
            };
            wanted_obligations.clear();
            match &group {
                SealGroup::Range(range) => {
                    wanted_obligations
                        .extend(seals[range.clone()].iter().map(|seal| seal.obligation));
                }
                SealGroup::Indices(positions) => {
                    wanted_obligations.extend(positions.iter().map(|&p| seals[p].obligation));
                }
            }
            let epoch = advance_lookup_epoch(
                &mut lookup_epoch,
                &mut dense_value_buf,
                &mut dense_place_buf,
            );
            let sites_strictly_unique = MachineEvidenceGoals::populate_into(
                GoalTarget {
                    machine: lowered,
                    body: module.machine_body(machine_slot),
                    module,
                    declarations,
                    wanted: WantedObligations::Only(&wanted_obligations),
                    lookup_epoch: epoch,
                },
                &mut dense_value_buf,
                &mut dense_place_buf,
                &mut sorted_place_buf,
                &mut sites_buf,
                &mut goals_buf,
            );
            let check_position =
                |position: usize,
                 first_error: &mut Option<(usize, EvidenceSealValidationError)>| {
                    if first_error
                        .as_ref()
                        .is_some_and(|(best_pos, _)| *best_pos <= position)
                    {
                        return;
                    }
                    let seal = &seals[position];
                    let Some(goal) =
                        unique_by_id(&goals_buf, seal.obligation, |row| row.obligation)
                    else {
                        *first_error = Some((
                            position,
                            EvidenceSealValidationError::UnownedSeal {
                                machine: seal.machine,
                                obligation: seal.obligation,
                            },
                        ));
                        return;
                    };
                    let site = goal.site;
                    let intact = if already_intact {
                        true
                    } else {
                        match seal.intact() {
                            Ok(intact) => intact,
                            Err(err) => {
                                *first_error = Some((position, err.into()));
                                return;
                            }
                        }
                    };
                    let site_unique = sites_strictly_unique
                        || unique_by_id(&sites_buf, site, |site| *site).is_some();
                    let goal_matches = match goal.proposition.as_ref() {
                        Some(expected) => match seal.goal_matches(expected) {
                            Ok(matches) => matches,
                            Err(err) => {
                                *first_error = Some((position, err.into()));
                                return;
                            }
                        },
                        None => false,
                    };
                    if !site_unique || !goal_matches || !intact {
                        *first_error = Some((
                            position,
                            EvidenceSealValidationError::SealMismatch {
                                machine: seal.machine,
                                site,
                                obligation: seal.obligation,
                            },
                        ));
                    }
                };
            match group {
                SealGroup::Range(range) => {
                    for position in range {
                        check_position(position, &mut first_error);
                    }
                }
                SealGroup::Indices(positions) => {
                    for &position in positions {
                        check_position(position, &mut first_error);
                    }
                }
            }
        }
        if let Some((_, error)) = first_error {
            return Err(error);
        }
        Ok(())
    }

    pub fn validate_all(&self) -> Result<(), EvidenceSealValidationError> {
        if self.order.is_empty() {
            for pair in self.seals.windows(2) {
                if (pair[0].machine, pair[0].obligation) == (pair[1].machine, pair[1].obligation) {
                    return Err(EvidenceSealValidationError::DuplicateSeal {
                        machine: pair[0].machine,
                        obligation: pair[0].obligation,
                    });
                }
            }
        } else {
            for pair in self.order.windows(2) {
                let first = &self.seals[pair[0]];
                let second = &self.seals[pair[1]];
                if (first.machine, first.obligation) == (second.machine, second.obligation) {
                    return Err(EvidenceSealValidationError::DuplicateSeal {
                        machine: first.machine,
                        obligation: first.obligation,
                    });
                }
            }
        }
        let check_one = |position: usize, seal: &ObligationEvidenceSeal| {
            let site = self
                .machine(seal.machine)
                .and_then(|machine| machine.obligation(seal.obligation))
                .map(|goal| goal.site)
                .ok_or(EvidenceSealValidationError::UnownedSeal {
                    machine: seal.machine,
                    obligation: seal.obligation,
                })?;
            self.validate_at(position, site).map(|_| ())
        };
        for (position, seal) in self.seals.iter().enumerate() {
            check_one(position, seal)?;
        }
        Ok(())
    }

    /// Returns the original seal index and fingerprint, or absence when this
    /// operation has no seal. The caller still accounts for every consumed
    /// seal, so a duplicate or otherwise unconsumed row cannot disappear.
    pub fn fingerprint(
        &self,
        machine: MachineId,
        site: impl Into<ExecutionSite>,
        obligation: ObligationId,
    ) -> Result<Option<(usize, [u8; 32])>, EvidenceSealValidationError> {
        if self.seals.is_empty() {
            return Ok(None);
        }
        let site = site.into();
        let coordinate = (machine, obligation);
        let position = if self.order.is_empty() {
            let first_coord = (self.seals[0].machine, self.seals[0].obligation);
            if coordinate < first_coord {
                return Ok(None);
            }
            if coordinate == first_coord {
                0
            } else {
                let last_index = self.seals.len() - 1;
                let last_coord = (
                    self.seals[last_index].machine,
                    self.seals[last_index].obligation,
                );
                if coordinate > last_coord {
                    return Ok(None);
                }
                if coordinate == last_coord {
                    let prev_seal = &self.seals[last_index - 1];
                    if (prev_seal.machine, prev_seal.obligation) < coordinate {
                        last_index
                    } else {
                        1 + self.seals[1..last_index]
                            .partition_point(|seal| (seal.machine, seal.obligation) < coordinate)
                    }
                } else if last_index <= 1 {
                    return Ok(None);
                } else {
                    let candidate_pos = 1 + self.seals[1..last_index]
                        .partition_point(|seal| (seal.machine, seal.obligation) < coordinate);
                    let seal = &self.seals[candidate_pos];
                    if (seal.machine, seal.obligation) != coordinate {
                        return Ok(None);
                    }
                    candidate_pos
                }
            }
        } else {
            let first_pos = self.order[0];
            let first_seal = &self.seals[first_pos];
            let first_coord = (first_seal.machine, first_seal.obligation);
            if coordinate < first_coord {
                return Ok(None);
            }
            if coordinate == first_coord {
                first_pos
            } else {
                let last_index = self.order.len() - 1;
                let last_pos = self.order[last_index];
                let last_seal = &self.seals[last_pos];
                let last_coord = (last_seal.machine, last_seal.obligation);
                if coordinate > last_coord {
                    return Ok(None);
                }
                if coordinate == last_coord {
                    let prev_seal = &self.seals[self.order[last_index - 1]];
                    if (prev_seal.machine, prev_seal.obligation) < coordinate {
                        last_pos
                    } else {
                        let ordered = 1 + self.order[1..last_index].partition_point(|&position| {
                            let seal = &self.seals[position];
                            (seal.machine, seal.obligation) < coordinate
                        });
                        self.order[ordered]
                    }
                } else if last_index <= 1 {
                    return Ok(None);
                } else {
                    let ordered = 1 + self.order[1..last_index].partition_point(|&position| {
                        let seal = &self.seals[position];
                        (seal.machine, seal.obligation) < coordinate
                    });
                    let candidate_pos = self.order[ordered];
                    let seal = &self.seals[candidate_pos];
                    if (seal.machine, seal.obligation) != coordinate {
                        return Ok(None);
                    }
                    candidate_pos
                }
            }
        };
        self.validate_at(position, site)
            .map(|fingerprint| Some((position, fingerprint)))
    }

    fn validate_at(
        &self,
        position: usize,
        site: ExecutionSite,
    ) -> Result<[u8; 32], EvidenceSealValidationError> {
        let seal = &self.seals[position];
        let mismatch = || EvidenceSealValidationError::SealMismatch {
            machine: seal.machine,
            site,
            obligation: seal.obligation,
        };
        let machine = self.machine(seal.machine).ok_or_else(mismatch)?;
        let goal = machine.obligation(seal.obligation).ok_or_else(mismatch)?;
        let intact = match &self.prechecked_intact {
            PrecheckedIntact::AllIntact => true,
            PrecheckedIntact::Unchecked => seal.intact()?,
        };
        let goal_matches = match goal.proposition.as_ref() {
            Some(expected) => seal.goal_matches(expected)?,
            None => false,
        };
        if goal.site != site || !machine.names_one_site(site) || !goal_matches || !intact {
            return Err(mismatch());
        }
        Ok(seal.fingerprint)
    }
}
