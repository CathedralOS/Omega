use crate::domain_issuance::{excludes_machine, issuer_route_authorizes};
use semantic_vocabulary::{
    EdgeId, MachineId, Proposition, PropositionContext, ScalarDomainId, ValueId,
};
use terminal_psi::{
    ScalarDomainEstablishmentRoute, ScalarReturnOrigin, ScalarReturnSite, TerminalMachine,
    TerminalModule, Terminator, ValueDeclaration,
};

use super::*;

impl<'a> MachineValidationView<'a> {
    fn build(machine: &'a TerminalMachine) -> Self {
        let mut values_by_id: Vec<&'a ValueDeclaration> = values(machine).collect();
        let mut has_duplicate_value_ids = false;
        if values_by_id.len() > 1 && !values_by_id.windows(2).all(|pair| pair[0].id < pair[1].id) {
            values_by_id.sort_by_key(|value| value.id);
            let before_dedup = values_by_id.len();
            values_by_id.dedup_by_key(|value| value.id);
            has_duplicate_value_ids = values_by_id.len() != before_dedup;
        }
        let blocks_sorted = machine
            .blocks
            .windows(2)
            .all(|pair| pair[0].id < pair[1].id);
        let blocks_by_id = if blocks_sorted {
            Vec::new()
        } else {
            let mut pairs: Vec<_> = machine
                .blocks
                .iter()
                .enumerate()
                .map(|(block_index, block)| (block.id, block_index))
                .collect();
            pairs.sort_by_key(|(block_id, _)| *block_id);
            pairs.dedup_by_key(|(block_id, _)| *block_id);
            pairs
        };
        let mut jump_edges = Vec::new();
        let mut return_edges = Vec::new();
        let mut param_blocks = Vec::new();
        for (block_index, block) in machine.blocks.iter().enumerate() {
            for parameter in &block.parameters {
                param_blocks.push((parameter.id, block.id));
            }
            match &block.terminator {
                Terminator::Jump { edge, .. } => jump_edges.push((*edge, block_index)),
                Terminator::Return { edge, value, .. } => return_edges.push((*edge, *value)),
                Terminator::EliminateEmpty { .. }
                | Terminator::InvokeNoNormal { .. }
                | Terminator::ExternalCompletion { .. }
                | Terminator::Conditional { .. }
                | Terminator::StructuralCase { .. }
                | Terminator::ReturnUnit { .. }
                | Terminator::ReturnStructural { .. }
                | Terminator::Crash { .. }
                | Terminator::PrivilegeExit { .. } => {}
            }
        }
        if jump_edges.len() > 1 && !jump_edges.is_sorted() {
            jump_edges.sort_unstable();
        }
        if return_edges.len() > 1 && !return_edges.is_sorted() {
            return_edges.sort_unstable();
        }
        if param_blocks.len() > 1 && !param_blocks.is_sorted() {
            param_blocks.sort_unstable();
            param_blocks.dedup();
        }
        Self {
            values_by_id,
            has_duplicate_value_ids,
            blocks_sorted,
            blocks_by_id,
            jump_edges,
            return_edges,
            param_blocks,
        }
    }

    fn value(&self, id: ValueId) -> Option<&'a ValueDeclaration> {
        sorted_index_by_u64_id(&self.values_by_id, id.get(), |value| value.id.get())
            .map(|value_index| self.values_by_id[value_index])
    }

    fn value_with_carrier(
        &self,
        machine: &'a TerminalMachine,
        id: ValueId,
        carrier: semantic_vocabulary::ScalarType,
    ) -> Option<&'a ValueDeclaration> {
        if !self.has_duplicate_value_ids {
            self.value(id)
                .filter(|candidate| candidate.scalar_type == carrier)
        } else {
            values(machine).find(|candidate| candidate.id == id && candidate.scalar_type == carrier)
        }
    }

    fn block(
        &self,
        machine: &'a TerminalMachine,
        id: semantic_vocabulary::BlockId,
    ) -> Option<&'a terminal_psi::Block> {
        if self.blocks_sorted {
            sorted_index_by_u64_id(&machine.blocks, id.get(), |block| block.id.get())
                .map(|block_index| &machine.blocks[block_index])
        } else {
            self.blocks_by_id
                .binary_search_by_key(&id, |(block_id, _)| *block_id)
                .ok()
                .map(|entry_index| &machine.blocks[self.blocks_by_id[entry_index].1])
        }
    }

    fn jump_target_for(
        &self,
        machine: &'a TerminalMachine,
        edge: EdgeId,
        argument_ordinal: u32,
        source_id: ValueId,
    ) -> Option<semantic_vocabulary::BlockId> {
        let start = self
            .jump_edges
            .partition_point(|(recorded_edge, _)| *recorded_edge < edge);
        for &(recorded_edge, block_index) in &self.jump_edges[start..] {
            if recorded_edge != edge {
                break;
            }
            if let Terminator::Jump {
                target, arguments, ..
            } = &machine.blocks[block_index].terminator
                && arguments.get(argument_ordinal as usize) == Some(&source_id)
            {
                return Some(*target);
            }
        }
        None
    }

    fn has_completion_jump(
        &self,
        machine: &'a TerminalMachine,
        edge: EdgeId,
        argument_ordinal: u32,
        source_id: ValueId,
        result_id: ValueId,
    ) -> bool {
        let start = self
            .jump_edges
            .partition_point(|(recorded_edge, _)| *recorded_edge < edge);
        for &(recorded_edge, block_index) in &self.jump_edges[start..] {
            if recorded_edge != edge {
                break;
            }
            if let Terminator::Jump {
                target, arguments, ..
            } = &machine.blocks[block_index].terminator
                && arguments.get(argument_ordinal as usize) == Some(&source_id)
                && self
                    .block(machine, *target)
                    .and_then(|dest_block| dest_block.parameters.get(argument_ordinal as usize))
                    .is_some_and(|destination| {
                        destination.id == result_id && destination.id != source_id
                    })
            {
                return true;
            }
        }
        false
    }

    fn has_return_edge(&self, edge: EdgeId, source_id: ValueId) -> bool {
        self.return_edges.binary_search(&(edge, source_id)).is_ok()
    }

    fn blocks_owning_param(&self, param_id: ValueId) -> &[(ValueId, semantic_vocabulary::BlockId)] {
        let start = self
            .param_blocks
            .partition_point(|(recorded_id, _)| *recorded_id < param_id);
        let tail = &self.param_blocks[start..];
        let end = tail.partition_point(|(recorded_id, _)| *recorded_id == param_id);
        &tail[..end]
    }
}

pub(super) fn validate_bodies_into(
    module: &TerminalModule,
    bodies: &[MachineId],
    kept: &mut Option<crate::membership_facts::MembershipFacts>,
) -> Result<(), ScalarQualificationError> {
    let types =
        crate::descriptor_lifetimes::StructuralTypeIndex::new(&module.types.structural_types);
    validate_bodies_into_indexed(module, &types, bodies, kept)
}

pub(super) fn validate_bodies_into_indexed(
    module: &TerminalModule,
    types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    bodies: &[MachineId],
    kept: &mut Option<crate::membership_facts::MembershipFacts>,
) -> Result<(), ScalarQualificationError> {
    let catalog = &module.types.scalar_qualifications;
    if catalog
        .domains
        .windows(2)
        .any(|pair| pair[0].id >= pair[1].id)
        || catalog.sets.windows(2).any(|pair| pair[0].id >= pair[1].id)
        || catalog
            .fields
            .windows(2)
            .any(|pair| pair[0].field >= pair[1].field)
        || catalog
            .primitives
            .windows(2)
            .any(|pair| pair[0].structural_type >= pair[1].structural_type)
        || catalog.coercions.windows(2).any(|pair| {
            (pair[0].machine, pair[0].edge, pair[0].argument_ordinal)
                >= (pair[1].machine, pair[1].edge, pair[1].argument_ordinal)
        })
        || catalog.returns.windows(2).any(|pair| {
            (pair[0].machine, pair[0].edge, pair[0].domain)
                >= (pair[1].machine, pair[1].edge, pair[1].domain)
        })
        || catalog.sets.iter().any(|set| {
            set.id.is_empty()
                || set.domains.is_empty()
                || set.domains.windows(2).any(|pair| pair[0] >= pair[1])
        })
        || catalog.returns.iter().any(|row| {
            row.origins.is_empty() || row.origins.windows(2).any(|pair| pair[0] >= pair[1])
        })
    {
        return malformed("scalar qualification catalog is not canonical");
    }
    let mut sets: Vec<_> = catalog
        .sets
        .iter()
        .map(|set| set.domains.as_slice())
        .collect();
    if sets.len() > 1 && !sets.windows(2).all(|pair| pair[0] < pair[1]) {
        if !sets.is_sorted() {
            sets.sort_unstable();
        }
        if sets.windows(2).any(|pair| pair[0] == pair[1]) {
            return malformed("scalar qualification catalog repeats an equivalent set");
        }
    }
    validate_transfers(module, types)?;
    for domain in &catalog.domains {
        if !domain.required_memberships_are_well_formed(&catalog.domains) {
            return malformed("scalar domain has ambiguous, cyclic or wrong-carrier prerequisites");
        }
        if !module
            .identities
            .text(domain.identity)
            .is_some_and(|value| !str::is_empty(value))
        {
            return malformed("scalar domain has no retained identity");
        }
        if domain
            .establishment_routes
            .as_deref()
            .is_some_and(|routes| !routes.is_empty())
            && domain.predicate.is_none()
        {
            return malformed("routed scalar domain lost its predicate component");
        }
        if let Some(predicate) = &domain.predicate {
            PropositionContext::from_value_types([(predicate.subject, domain.carrier)])
                .and_then(|context| context.validate(&predicate.proposition))
                .map_err(ScalarQualificationError::MalformedProposition)?;
            let mut exact = predicate.subject.get() == 1;
            exact &= predicate.proposition.visit_value_ids(|value| {
                exact &= value == predicate.subject;
            });
            if !exact {
                return malformed("scalar domain predicate escapes its formal subject");
            }
        }
        if domain
            .establishment_routes
            .as_deref()
            .unwrap_or_default()
            .iter()
            .any(|route| {
                !module
                    .identities
                    .text(route.identity())
                    .is_some_and(|value| !str::is_empty(value))
                    || !module
                        .identities
                        .text(route.declaration().identity())
                        .is_some_and(|value| !str::is_empty(value))
            })
        {
            return malformed("scalar domain lost an issuer identity");
        }
        crate::structural_qualifications::validate_scalar_access_policy(module, domain).map_err(
            |error| ScalarQualificationError::MalformedStructuralFoundation(error.detail),
        )?;
    }
    for set in &catalog.sets {
        if set
            .domains
            .iter()
            .any(|id| scalar_domain(module, *id).is_none())
        {
            return malformed("scalar qualification set names an absent domain");
        }
    }
    let membership_facts = &*kept.insert(
        crate::membership_facts::analyze_bodies(module, bodies).map_err(|error| {
            use crate::membership_facts::MembershipFailure;
            match error.failure {
                MembershipFailure::UnmetInput { machine, site } => {
                    ScalarQualificationError::UnmetInputMembership {
                        machine,
                        site,
                        detail: error.detail,
                    }
                }
                MembershipFailure::Unavailable(machine) => {
                    ScalarQualificationError::NormalResultMembership {
                        machine,
                        detail: error.detail,
                    }
                }
                MembershipFailure::UnmetResult { machine } => {
                    ScalarQualificationError::UnmetResultMembership {
                        machine,
                        detail: error.detail,
                    }
                }
            }
        })?,
    );

    let machines_sorted = module
        .machines
        .windows(2)
        .all(|pair| pair[0].id < pair[1].id);
    let machines_by_id: Vec<(MachineId, usize)> =
        if machines_sorted || (catalog.coercions.is_empty() && catalog.returns.is_empty()) {
            Vec::new()
        } else {
            let mut pairs: Vec<_> = module
                .machines
                .iter()
                .enumerate()
                .map(|(machine_index, machine)| (machine.id, machine_index))
                .collect();
            pairs.sort_by_key(|(machine_id, _)| *machine_id);
            pairs.dedup_by_key(|(machine_id, _)| *machine_id);
            pairs
        };
    let lookup_machine = |target_id: MachineId| -> Option<(usize, &TerminalMachine)> {
        let machine_index = if machines_sorted {
            sorted_index_by_u64_id(&module.machines, target_id.get(), |machine| {
                machine.id.get()
            })?
        } else {
            let entry_index = machines_by_id
                .binary_search_by_key(&target_id, |(machine_id, _)| *machine_id)
                .ok()?;
            machines_by_id[entry_index].1
        };
        Some((machine_index, &module.machines[machine_index]))
    };
    let mut machine_views: Vec<Option<MachineValidationView<'_>>> =
        if catalog.coercions.is_empty() && catalog.returns.is_empty() {
            Vec::new()
        } else {
            (0..module.machines.len()).map(|_| None).collect()
        };
    let mut invariants_by_header: Option<Vec<((MachineId, semantic_vocabulary::BlockId), usize)>> =
        None;
    let header_retains_predicate =
        |index: &mut Option<Vec<((MachineId, semantic_vocabulary::BlockId), usize)>>,
         machine_id: MachineId,
         header: semantic_vocabulary::BlockId,
         expected: &Proposition|
         -> bool {
            let rows = index.get_or_insert_with(|| {
                let mut pairs: Vec<_> = module
                    .proofs
                    .scalar_block_invariants
                    .iter()
                    .enumerate()
                    .map(|(inv_index, inv)| ((inv.machine, inv.header), inv_index))
                    .collect();
                if pairs.len() > 1 && !pairs.is_sorted() {
                    pairs.sort_unstable();
                }
                pairs
            });
            let key = (machine_id, header);
            let start = rows.partition_point(|(entry_key, _)| *entry_key < key);
            for &(entry_key, inv_index) in &rows[start..] {
                if entry_key != key {
                    break;
                }
                let invariant = &module.proofs.scalar_block_invariants[inv_index];
                if retains_predicate(expected, std::iter::once(&invariant.predicate)) {
                    return true;
                }
            }
            false
        };
    let lookup_set_domains = |set_id: ScalarQualificationSetId| -> Option<&[ScalarDomainId]> {
        sorted_index_by_u64_id(&catalog.sets, set_id.get(), |row| row.id.get())
            .map(|set_index| catalog.sets[set_index].domains.as_slice())
    };
    let sorted_bodies: std::borrow::Cow<'_, [MachineId]> =
        if bodies.windows(2).all(|pair| pair[0] < pair[1]) {
            std::borrow::Cow::Borrowed(bodies)
        } else {
            let mut copy = bodies.to_vec();
            copy.sort_unstable();
            copy.dedup();
            std::borrow::Cow::Owned(copy)
        };
    let body_selected = |machine_id: MachineId| sorted_bodies.binary_search(&machine_id).is_ok();
    for coercion in &catalog.coercions {
        let (machine_index, machine) = lookup_machine(coercion.machine).ok_or(
            ScalarQualificationError::MalformedStructuralFoundation(
                "scalar coercion lost its machine",
            ),
        )?;
        if !body_selected(machine.id) {
            continue;
        }
        let view = machine_views[machine_index]
            .get_or_insert_with(|| MachineValidationView::build(machine));
        let source = view.value(coercion.source).ok_or(
            ScalarQualificationError::MalformedStructuralFoundation(
                "scalar coercion lost its source",
            ),
        )?;
        let destination = view.value(coercion.destination).ok_or(
            ScalarQualificationError::MalformedStructuralFoundation(
                "scalar coercion lost its destination",
            ),
        )?;
        let source_domains = qualification_domains(module, source.qualifications).ok_or(
            ScalarQualificationError::MalformedStructuralFoundation(
                "scalar coercion lost its source set",
            ),
        )?;
        let destination_domains = qualification_domains(module, destination.qualifications).ok_or(
            ScalarQualificationError::MalformedStructuralFoundation(
                "scalar coercion lost its destination set",
            ),
        )?;
        let target = view
            .jump_target_for(machine, coercion.edge, coercion.argument_ordinal, source.id)
            .and_then(|target_id| view.block(machine, target_id))
            .filter(|block| {
                block
                    .parameters
                    .get(coercion.argument_ordinal as usize)
                    .is_some_and(|parameter| parameter.id == destination.id)
            });
        let Some(target) = target else {
            return malformed("scalar coercion is not bound to its exact successor argument");
        };
        if source.scalar_type != destination.scalar_type
            || source.id == destination.id
            || source_domains == destination_domains
        {
            return malformed("scalar coercion must change memberships on the same carrier");
        }
        let erases = source_domains
            .iter()
            .any(|id| destination_domains.binary_search(id).is_err());
        for id in source_domains
            .iter()
            .filter(|id| destination_domains.binary_search(id).is_err())
        {
            if let Some(plan) =
                scalar_domain(module, *id).and_then(|row| row.access_policy.as_ref())
            {
                if plan.has_operation_rules() {
                    return malformed("removing this domain would lose its memory access rules");
                }
                if !plan.consumers.is_empty() {
                    let authorized = plan.consumers.iter().all(|row| {
                        row.iter().any(|caller| {
                            crate::structural_qualifications::caller_matches_machine(
                                module, machine.id, caller,
                            )
                            .unwrap_or(false)
                        })
                    });
                    if !authorized {
                        return malformed("removing this domain requires an authorized consumer");
                    }
                }
            }
        }
        for id in destination_domains {
            let domain = scalar_domain(module, *id).ok_or(
                ScalarQualificationError::MalformedStructuralFoundation(
                    "scalar coercion domain is absent",
                ),
            )?;
            if source_domains.binary_search(id).is_ok() {
                continue;
            }
            if domain
                .access_policy
                .as_ref()
                .is_some_and(|plan| plan.reach.services().len() != 0)
            {
                return malformed(
                    "cannot establish a scalar domain requiring boundary reach without backing supply",
                );
            }
            if let Some(predicate) = &domain.predicate {
                let expected = predicate
                    .proposition
                    .clone()
                    .remapped_value_ids(|_| destination.id)
                    .map_err(ScalarQualificationError::MalformedStructuralFoundation)?;
                if !header_retains_predicate(
                    &mut invariants_by_header,
                    machine.id,
                    target.id,
                    &expected,
                ) {
                    return malformed(
                        "scalar coercion lost its declared predicate arrival obligation",
                    );
                }
            }
            // An unrestricted leaf tag can be added directly. A replacement
            // or an addition with prerequisites retains its exact completion.
            if !erases
                && domain.establishment_routes.is_none()
                && domain.predicate.is_none()
                && domain.has_no_required_memberships()
            {
                continue;
            }
            let completion = catalog
                .returns
                .binary_search_by_key(&(machine.id, coercion.edge, *id), |returned| {
                    (returned.machine, returned.edge, returned.domain)
                })
                .ok()
                .map(|return_index| &catalog.returns[return_index])
                .filter(|returned| {
                    returned.source == source.id
                        && returned.result == destination.id
                        && !returned.origins.is_empty()
                        && matches!(returned.site, ScalarReturnSite::Completion { argument_ordinal }
                            if argument_ordinal == coercion.argument_ordinal)
                });
            let Some(completion) = completion else {
                return malformed(
                    "scalar coercion has no retained checked establishment completion",
                );
            };
            if destination.scalar_type == domain.carrier
                && completion.origins.as_slice() == [ScalarReturnOrigin::Forwarded]
                && membership_facts.scalar_on_edge(
                    module,
                    machine.id,
                    coercion.edge,
                    source.id,
                    *id,
                ) == Some(false)
                && domain
                    .establishment_routes
                    .as_deref()
                    .is_some_and(|routes| excludes_machine(module, machine, routes))
                && domain
                    .missing_membership_requirements(&catalog.domains, source_domains)
                    .is_some_and(
                        |missing| matches!(missing.as_slice(), [only] if only.id == domain.id),
                    )
            {
                return Err(ScalarQualificationError::DeniedEstablishment(
                    DeniedEstablishment {
                        machine: machine.id,
                        edge: coercion.edge,
                        domain: domain.semantic_domain,
                    },
                ));
            }
        }
    }
    for returned in &catalog.returns {
        let (machine_index, machine) = lookup_machine(returned.machine).ok_or(
            ScalarQualificationError::MalformedStructuralFoundation(
                "scalar return lost its machine",
            ),
        )?;
        if !body_selected(machine.id) {
            continue;
        }
        let view = machine_views[machine_index]
            .get_or_insert_with(|| MachineValidationView::build(machine));
        let result = machine
            .result
            .scalar_ref()
            .filter(|result| result.id == returned.result)
            .or_else(|| view.value(returned.result))
            .ok_or(ScalarQualificationError::MalformedStructuralFoundation(
                "scalar return lost its result",
            ))?;
        let domain = scalar_domain(module, returned.domain).ok_or(
            ScalarQualificationError::MalformedStructuralFoundation(
                "scalar return lost its domain",
            ),
        )?;
        let bound = match returned.site {
            ScalarReturnSite::NormalExit => {
                machine
                    .result
                    .scalar_ref()
                    .is_some_and(|result| result.id == returned.result)
                    && view.has_return_edge(returned.edge, returned.source)
            }
            ScalarReturnSite::Completion { argument_ordinal } => view.has_completion_jump(
                machine,
                returned.edge,
                argument_ordinal,
                returned.source,
                returned.result,
            ),
        };
        if result.scalar_type != domain.carrier
            || !lookup_set_domains(result.qualifications)
                .is_some_and(|domains| domains.binary_search(&domain.id).is_ok())
            || !bound
        {
            return malformed("scalar membership is not bound to its exact normal result");
        }
        if let Some(predicate) = &domain.predicate
            && returned.site == ScalarReturnSite::NormalExit
        {
            let expected = predicate
                .proposition
                .clone()
                .remapped_value_ids(|_| result.id)
                .map_err(ScalarQualificationError::MalformedStructuralFoundation)?;
            let complete = retains_predicate(
                &expected,
                machine
                    .contract
                    .ensures
                    .iter()
                    .map(|clause| &clause.proposition),
            );
            if !complete {
                return malformed("scalar result contract lost its domain predicate");
            }
        }
        if let Some(predicate) = &domain.predicate
            && matches!(returned.site, ScalarReturnSite::Completion { .. })
        {
            let expected = predicate
                .proposition
                .clone()
                .remapped_value_ids(|_| result.id)
                .map_err(ScalarQualificationError::MalformedStructuralFoundation)?;
            if !view
                .blocks_owning_param(result.id)
                .iter()
                .any(|&(_, header_id)| {
                    header_retains_predicate(
                        &mut invariants_by_header,
                        machine.id,
                        header_id,
                        &expected,
                    )
                })
            {
                return malformed(
                    "scalar establishment completion lost its declared predicate obligation",
                );
            }
        }
        let source = view
            .value_with_carrier(machine, returned.source, result.scalar_type)
            .ok_or(ScalarQualificationError::MalformedStructuralFoundation(
                "scalar return lost its same-carrier source",
            ))?;
        if matches!(returned.site, ScalarReturnSite::Completion { .. })
            && lookup_set_domains(source.qualifications)
                .is_some_and(|domains| domains.binary_search(&domain.id).is_ok())
        {
            return malformed("scalar return completion does not add its named membership");
        }
        for origin in &returned.origins {
            let authorized = match origin {
                ScalarReturnOrigin::Vacuous => {
                    matches!(returned.site, ScalarReturnSite::Completion { .. })
                        && domain.predicate.is_none()
                        && domain.establishment_routes.is_none()
                        && domain.required_memberships.is_some()
                }
                ScalarReturnOrigin::Proved => {
                    matches!(returned.site, ScalarReturnSite::Completion { .. })
                        && domain.predicate.is_some()
                        && domain.establishment_routes.is_none()
                        && domain.required_memberships.is_some()
                }
                ScalarReturnOrigin::Forwarded => {
                    lookup_set_domains(source.qualifications).is_some_and(|domains| {
                        domain
                            .missing_membership_requirements(&catalog.domains, domains)
                            .is_some_and(|missing| missing.is_empty())
                    }) || (matches!(returned.site, ScalarReturnSite::Completion { .. })
                        && membership_facts.scalar_on_edge(
                            module,
                            machine.id,
                            returned.edge,
                            source.id,
                            domain.id,
                        ) == Some(true))
                }
                ScalarReturnOrigin::Established { route } => {
                    let declaration = machine.declaration.as_ref().ok_or(
                        ScalarQualificationError::MalformedStructuralFoundation(
                            "scalar issuer lost its checked declaration",
                        ),
                    )?;
                    domain
                        .establishment_routes
                        .as_deref()
                        .and_then(|routes| routes.get(*route as usize))
                        .is_some_and(|route| {
                            issuer_route_authorizes(module, machine, declaration, route)
                        })
                }
            };
            let prerequisites = if returned.site == ScalarReturnSite::NormalExit
                && matches!(origin, ScalarReturnOrigin::Established { .. })
            {
                let supplied = qualification_domains(module, source.qualifications).ok_or(
                    ScalarQualificationError::MalformedStructuralFoundation(
                        "scalar issuer lost its source qualification set",
                    ),
                )?;
                domain
                    .missing_membership_requirements(&catalog.domains, supplied)
                    .is_some_and(|missing| {
                        missing
                            .iter()
                            .all(|node| node.id == domain.id || node.establishment_routes.is_none())
                    })
            } else {
                true
            };
            if !authorized || !prerequisites {
                let machine_identity = machine
                    .declaration
                    .as_ref()
                    .and_then(|declaration| module.identities.text(declaration.callable))
                    .map(str::to_owned)
                    .unwrap_or_else(|| format!("machine:{}", machine.id.get()));
                let source_memberships: Option<Vec<String>> =
                    qualification_domains(module, source.qualifications).map(|memberships| {
                        memberships
                            .iter()
                            .map(|membership| {
                                scalar_domain(module, *membership)
                                    .and_then(|domain| module.identities.text(domain.identity))
                                    .map(str::to_owned)
                                    .unwrap_or_else(|| format!("domain:{}", membership.get()))
                            })
                            .collect()
                    });
                let issuer = match origin {
                    ScalarReturnOrigin::Established { route } => domain
                        .establishment_routes
                        .as_deref()
                        .unwrap_or_default()
                        .get(*route as usize)
                        .map(|route| {
                            let callable = match route {
                                ScalarDomainEstablishmentRoute::ExactMachine {
                                    machine_identity,
                                    ..
                                } => module.identities.text(*machine_identity),
                                _ => None,
                            };
                            (
                                callable,
                                module.identities.text(route.declaration().identity()),
                            )
                        }),
                    _ => None,
                };
                let returned_declaration = machine
                    .declaration
                    .as_ref()
                    .map(|declaration| module.identities.text(declaration.semantic_declaration));
                return Err(ScalarQualificationError::MalformedScalarReturnFoundation {
                    machine: machine_identity.into(),
                    domain: module
                        .identities
                        .text(domain.identity)
                        .unwrap_or("<missing domain identity>")
                        .into(),
                    edge: returned.edge,
                    source: returned.source,
                    result: returned.result,
                    reason: format!(
                        "scalar return origin does not match its source or authorized issuer: site={:?}, origin={origin:?}, source memberships={source_memberships:?}, origin authorized={authorized}, prerequisites satisfied={prerequisites}, issuer={issuer:?}, returned declaration={returned_declaration:?}",
                        returned.site,
                    )
                    .into(),
                });
            }
        }
    }
    for machine in &module.machines {
        if !body_selected(machine.id) {
            continue;
        }
        let declared_values = std::cell::OnceCell::new();
        for block in &machine.blocks {
            let successors: [Option<(EdgeId, semantic_vocabulary::BlockId, &[ValueId])>; 2] =
                match &block.terminator {
                    Terminator::Jump {
                        edge,
                        target,
                        arguments,
                        ..
                    } => [Some((*edge, *target, arguments.as_slice())), None],
                    Terminator::Conditional {
                        when_true,
                        when_false,
                        ..
                    } => [
                        Some((
                            when_true.edge,
                            when_true.target,
                            when_true.arguments.as_slice(),
                        )),
                        Some((
                            when_false.edge,
                            when_false.target,
                            when_false.arguments.as_slice(),
                        )),
                    ],
                    _ => [None, None],
                };
            for (edge, target, arguments) in successors.into_iter().flatten() {
                let target = machine.block(&target).ok_or(
                    ScalarQualificationError::MalformedStructuralFoundation(
                        "scalar successor target is absent",
                    ),
                )?;
                if arguments.is_empty() || target.parameters.is_empty() {
                    continue;
                }
                let declared = match declared_values.get() {
                    Some(declared) => declared,
                    None => {
                        let built = ScalarValues::new(machine)?;
                        declared_values.get_or_init(|| built)
                    }
                };
                for (ordinal, (argument, destination)) in
                    arguments.iter().zip(&target.parameters).enumerate()
                {
                    let source = declared.get(*argument).map_err(|_| {
                        ScalarQualificationError::MalformedStructuralFoundation(
                            "scalar successor source is absent",
                        )
                    })?;
                    if source.scalar_type != destination.scalar_type {
                        return malformed("scalar successor changes its payload carrier");
                    }
                    if source.qualifications == destination.qualifications {
                        continue;
                    }
                    check_successor_prerequisites(module, source, destination, |id| {
                        membership_facts.scalar_on_edge(module, machine.id, edge, source.id, id)
                            == Some(true)
                    })?;
                    let has_coercion = u32::try_from(ordinal).ok().is_some_and(|arg_ordinal| {
                        catalog
                            .coercions
                            .binary_search_by_key(&(machine.id, edge, arg_ordinal), |row| {
                                (row.machine, row.edge, row.argument_ordinal)
                            })
                            .ok()
                            .is_some_and(|coercion_index| {
                                let row = &catalog.coercions[coercion_index];
                                row.source == source.id && row.destination == destination.id
                            })
                    });
                    if !has_coercion
                        && !checked_introduction(
                            module,
                            machine.id,
                            edge,
                            source,
                            destination,
                            ScalarReturnSite::Completion {
                                argument_ordinal: ordinal as u32,
                            },
                        )?
                    {
                        return malformed(
                            "scalar successor changes membership without its explicit cast or checked completion",
                        );
                    }
                    if !has_coercion
                        && let Some(dst_domains) =
                            qualification_domains(module, destination.qualifications)
                    {
                        let src_domains = qualification_domains(module, source.qualifications)
                            .unwrap_or_default();
                        for &domain_id in dst_domains {
                            if src_domains.binary_search(&domain_id).is_err()
                                && !catalog
                                    .returns
                                    .binary_search_by_key(
                                        &(machine.id, edge, domain_id),
                                        |row| (row.machine, row.edge, row.domain),
                                    )
                                    .ok()
                                    .is_some_and(|return_index| {
                                        let row = &catalog.returns[return_index];
                                        row.source == source.id
                                            && row.result == destination.id
                                            && matches!(row.site, ScalarReturnSite::Completion { argument_ordinal } if argument_ordinal as usize == ordinal)
                                    })
                            {
                                return malformed(
                                    "scalar successor introduces membership without its checked return completion",
                                );
                            }
                        }
                    }
                }
            }
        }
        let Some(result) = machine.result.scalar() else {
            continue;
        };
        let Some(set_domains) = qualification_domains(module, result.qualifications) else {
            continue;
        };
        for &domain_id in set_domains.iter().filter(|&&id| {
            scalar_domain(module, id).is_some_and(|domain| {
                !domain
                    .required_domain_closure(&catalog.domains)
                    .is_some_and(|required| !{
                        required
                            .iter()
                            .any(|node| node.establishment_routes.is_some())
                    })
            })
        }) {
            for block in &machine.blocks {
                if let Terminator::Return { edge, .. } = block.terminator
                    && !contains_sorted_key(
                        &catalog.returns,
                        &(machine.id, edge, domain_id),
                        |row| (row.machine, row.edge, row.domain),
                    )
                {
                    return malformed(
                        "routed scalar return has no establishment or forwarding row",
                    );
                }
            }
        }
    }
    Ok(())
}

pub(super) fn retains_conjunct(actual: &Proposition, expected: &Proposition) -> bool {
    // The caller splits the required conjunction. Walk only conjunctions in
    // the evidence, so a clause inside a disjunction cannot satisfy it alone.
    match actual {
        Proposition::Conjunction(children) => children
            .iter()
            .any(|child| retains_conjunct(child, expected)),
        _ => actual == expected || reordered_predicate(actual) == reordered_predicate(expected),
    }
}

/// Substituting a field for a scalar subject changes the wire ordering of
/// otherwise identical clauses. Compare only the order-insensitive logical
/// structure; no arithmetic rewriting or new predicate premise is admitted.
fn reorder_predicate_in_place(proposition: &mut Proposition) {
    match proposition {
        Proposition::Equal(left, right) => {
            if *left > *right {
                std::mem::swap(left, right);
            }
        }
        Proposition::Conjunction(parts) | Proposition::Disjunction(parts) => {
            for part in parts.iter_mut() {
                reorder_predicate_in_place(part);
            }
            if parts.len() > 1 && !parts.is_sorted() {
                parts.sort_unstable();
            }
        }
        Proposition::Implication {
            premise,
            conclusion,
        } => {
            reorder_predicate_in_place(premise);
            reorder_predicate_in_place(conclusion);
        }
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::LessThan(..)
        | Proposition::LessOrEqual(..)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IntegerMathLessThan(..)
        | Proposition::IntegerMathLessOrEqual(..)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::ContentConservation(_)
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::DeclarationIdentity(_)
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::Universal { .. }
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => {}
    }
}

fn reordered_predicate(proposition: &Proposition) -> Proposition {
    let mut proposition = proposition.clone();
    reorder_predicate_in_place(&mut proposition);
    proposition
}
