// Validates per-machine structural qualification edges, casts, byte establishments, operation
// domain preservation, and provisional zero-initialization uses.

use super::default_bindings::DisplayedSubject;
use super::*;

pub(super) fn validate_change(
    module: &TerminalModule,
    places: &Declared<'_>,
    change: &StructuralQualificationChange,
    source: &StructuralArgument,
    destination: &Memberships,
    target: BlockId,
    facts: &crate::membership_facts::MembershipFacts,
) -> Judged<()> {
    let machine = places.machine();
    if !source.path.is_empty() || change.source != source.place {
        return malformed(
            machine,
            "a structural qualification change names another source",
        );
    }
    let before = places.argument(source);
    let (held, held_beneath) = displayed(&before);
    let (shown, shown_beneath) = displayed(destination);
    if held_beneath != shown_beneath {
        return malformed(
            machine,
            "a structural qualification change alters a projected membership",
        );
    }
    // A whole value, its referent, and a slice's elements are distinct
    // subjects. Each known carrier prerequisite must be displayed on the
    // same one, even when both domains are added on this edge.
    for &(id, subject) in &shown {
        let Some(declared) = domain(module, id) else {
            return malformed(
                machine,
                "a structural qualification change displays an absent domain",
            );
        };
        let satisfied = match declared.required_memberships.as_deref() {
            Some([]) => true,
            Some(required) => {
                declared.required_memberships_are_well_formed(&module.types.structural_domains)
                    && required.iter().all(|semantic| {
                        shown.iter().any(|&(other, other_subject)| {
                            other_subject == subject
                                && domain(module, other).is_some_and(|row| {
                                    row.carrier == declared.carrier
                                        && row.semantic_domain == *semantic
                                })
                        })
                    })
            }
            None => {
                held.contains(&(id, subject))
                    || match subject {
                        DisplayedSubject::Whole => {
                            facts.structural_on_edge(module, change, false, id) == Some(true)
                        }
                        DisplayedSubject::Referent => {
                            facts.structural_on_edge(module, change, true, id) == Some(true)
                        }
                        DisplayedSubject::AllElements => false,
                    }
            }
        };
        if !satisfied {
            return malformed(
                machine,
                "a structural cast result lacks its required memberships",
            );
        }
    }
    let added: Vec<_> = shown
        .iter()
        .filter(|id| !held.contains(id))
        .copied()
        .collect();
    let removed = held.iter().any(|id| !shown.contains(id));
    if added.is_empty() == !removed {
        return malformed(
            machine,
            "a structural qualification change must strictly add or strictly erase domains",
        );
    }
    if removed {
        for id in held.iter().filter(|id| !shown.contains(id)) {
            if let Some(plan) = domain(module, id.0).and_then(|row| row.access_policy.as_ref()) {
                if plan.has_operation_rules() {
                    return malformed(
                        machine,
                        "removing this domain would lose its memory access rules",
                    );
                }
                if !plan.consumers.is_empty() {
                    let authorized = plan.consumers.iter().all(|row| {
                        row.iter().any(|caller| {
                            caller_matching::caller_matches_machine(
                                module,
                                places.machine.id,
                                caller,
                            )
                            .unwrap_or(false)
                        })
                    });
                    if !authorized {
                        return malformed(
                            machine,
                            "removing this domain requires an authorized consumer",
                        );
                    }
                }
            }
        }
        if !change.establishments.is_empty() {
            return malformed(machine, "a structural erasure cannot establish a domain");
        }
        return Ok(());
    }
    let declaration = places.machine.declaration.as_ref();
    for &(id, subject) in &added {
        let Some(declared) = domain(module, id) else {
            return malformed(
                machine,
                "a structural qualification change adds an absent domain",
            );
        };
        let membership = match subject {
            DisplayedSubject::Whole => facts.structural_on_edge(module, change, false, id),
            DisplayedSubject::Referent => facts.structural_on_edge(module, change, true, id),
            DisplayedSubject::AllElements => Some(false),
        };
        if membership != Some(true)
            && declared.access_policy.as_ref().is_some_and(|plan| {
                plan.reach.services().len() != 0
                    || plan.observations.iter().any(|(_, demand)| {
                        matches!(
                            demand,
                            Some((access_vocabulary::ObservationDemand::External { .. }, _))
                                | Some((_, access_vocabulary::AccessExposure::BindingPrivate))
                        )
                    })
            })
            && !module.structural_type(declared.carrier).is_some_and(|row| {
                matches!(
                    row.shape,
                    terminal_psi::StructuralTypeShape::Record {
                        storage: terminal_psi::StructuralRecordStorage::AccessView(_),
                        ..
                    }
                )
            })
        {
            return malformed(
                machine,
                "cannot establish a structural domain requiring external observation, binding-private exposure, or boundary reach without an access view",
            );
        }
        let conserved = declared.content_projection.is_some();
        // A value or its borrowed view can reuse the exact current membership.
        // Only a new owned value can receive content from a partition.
        let forwarded = if conserved
            && subject == DisplayedSubject::Whole
            && membership != Some(true)
        {
            places
                .partition_casts
                .get_or_init(|| {
                    crate::content_transformations::partition::checked_casts(module, places.machine)
                })
                .as_ref()
                .map_err(|failure| StructuralQualificationError {
                    machine,
                    detail: failure.detail,
                    violation: failure.unproved.map(|obligation| {
                        QualificationViolation::Conservation {
                            machine: places.machine.id,
                            obligation,
                        }
                    }),
                })?
                .contains(&(change.edge, change.destination, id))
        } else {
            membership == Some(true)
        };
        // `value as +D` proves the predicates of `D` of the operand on the
        // edge into the block the cast continues in: that block's invariant
        // states them of its parameter, as a scalar coercion's does
        // (`scalar_qualifications`).
        if let Some(predicate) = &declared.predicate
            && declared.byte_predicate.is_none()
        {
            let referent = match subject {
                DisplayedSubject::Whole => false,
                DisplayedSubject::Referent => true,
                DisplayedSubject::AllElements => {
                    if predicate.proposition != Proposition::Truth && !forwarded {
                        return malformed(
                            machine,
                            "a slice element cast leaves an element predicate unproved",
                        );
                    }
                    false
                }
            };
            if subject != DisplayedSubject::AllElements {
                let Ok(expected) = crate::substitution::clauses::substitute_clause(
                    &predicate.proposition,
                    &mut Rerooted {
                        subject: predicate.subject,
                        root: change.destination,
                        referent,
                    },
                ) else {
                    return malformed(
                        machine,
                        "a structural cast's domain predicate cannot be restated",
                    );
                };
                let retained = module
                    .proofs
                    .scalar_block_invariants
                    .iter()
                    .any(|invariant| {
                        Some(invariant.machine) == machine
                            && invariant.header == target
                            && crate::scalar_qualifications::retains_predicate(
                                &expected,
                                std::iter::once(&invariant.predicate),
                            )
                    });
                if !retained {
                    return malformed(
                        machine,
                        "a structural cast lost its declared predicate arrival obligation",
                    );
                }
            }
        }
        let establishment = change.establishments.iter().find(|row| row.domain == id);
        // A cast never mints content (authority.md, "External roots and
        // issuance"). When no conservation law of this machine names the
        // projection, the cast can only be an attempt to introduce it: a
        // verdict, not a gap in the checker.
        let fresh = || -> Judged<()> {
            Err(StructuralQualificationError {
                machine,
                detail: "fresh content needs an authorized introduction",
                violation: Some(QualificationViolation::FreshContent(DeniedEstablishment {
                    machine: places.machine.id,
                    edge: change.edge,
                    domain: declared.semantic_domain,
                })),
            })
        };
        let names_projection = || {
            declared.content_projection.as_ref().is_some_and(|owner| {
                places.machine.ensures.iter().any(|clause| {
                    let Proposition::ContentConservation(law) = &clause.proposition else {
                        return false;
                    };
                    let mut named = false;
                    let _ = law.try_for_each_projection(|projection, _| {
                        named |= projection == owner.identity;
                        Ok::<(), ()>(())
                    });
                    named
                })
            })
        };
        let boundary_provider_introduction = conserved
            && subject == DisplayedSubject::Whole
            && !forwarded
            && !names_projection()
            && declared
                .establishment_routes
                .as_ref()
                .zip(establishment)
                .zip(declaration)
                .is_some_and(|((routes, row), declaration)| {
                    routes.get(row.route as usize).is_some_and(|route| {
                        boundary_provider_authorizes_introduction(
                            module,
                            places.machine,
                            declaration,
                            route,
                        )
                    })
                });
        if conserved && establishment.is_some() && !boundary_provider_introduction {
            if !names_projection() {
                return fresh();
            }
            return malformed(
                machine,
                "transferring conserved content cannot also introduce it",
            );
        }
        if conserved && !forwarded && !boundary_provider_introduction {
            if membership != Some(true) && !names_projection() {
                return fresh();
            }
            return malformed(
                machine,
                "a structural cast needs a proved transfer of this exact content projection",
            );
        }
        match (&declared.establishment_routes, establishment) {
            (None, None) => {}
            (None, Some(_)) => {
                return malformed(machine, "a structural cast names a route its domain lacks");
            }
            (Some(_), None) if forwarded => {}
            (Some(routes), None) => {
                let mut error = StructuralQualificationError {
                    machine,
                    detail: "a structural cast lacks both an existing membership and an authorized issuer route",
                    violation: None,
                };
                // An unrun access plan leaves an empty issuer placeholder.
                // Only its checked, explicitly empty plan establishes that
                // nobody may issue. An allowed issuer missing its emitted
                // row remains a malformed product.
                let explicitly_empty = declared
                    .access_policy
                    .as_ref()
                    .is_some_and(|plan| plan.issuance.as_ref().is_some_and(Vec::is_empty));
                if (membership == Some(false)
                    || (membership.is_none() && subject == DisplayedSubject::Referent))
                    && (!routes.is_empty() || explicitly_empty)
                    && excludes_machine(module, places.machine, routes)
                {
                    error.violation =
                        Some(QualificationViolation::Establishment(DeniedEstablishment {
                            machine: places.machine.id,
                            edge: change.edge,
                            domain: declared.semantic_domain,
                        }));
                }
                return Err(error);
            }
            (Some(routes), Some(row)) => {
                let Some(declaration) = declaration else {
                    return malformed(machine, "a structural issuer lost its checked declaration");
                };
                let authorized = routes.get(row.route as usize).is_some_and(|route| {
                    issuer_route_authorizes(module, places.machine, declaration, route)
                });
                if !authorized {
                    return malformed(
                        machine,
                        "a structural cast is not an authorized issuer of its domain",
                    );
                }
            }
        }
    }
    if change
        .establishments
        .iter()
        .any(|row| !added.iter().any(|(id, _)| *id == row.domain))
    {
        return malformed(
            machine,
            "a structural cast establishes a domain it does not add",
        );
    }
    Ok(())
}

pub(super) fn byte_change_judgment(
    module: &TerminalModule,
    types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    places: &Declared<'_>,
    change: &StructuralQualificationChange,
    source: &StructuralArgument,
    destination: &Memberships,
    transfer_position: crate::descriptor_results::DescriptorPosition,
    mut incoming: Option<&mut crate::descriptor_results::DescriptorAnalysis<'_>>,
) -> Judged<Option<bool>> {
    let machine = places.machine();
    if !source.path.is_empty() || change.source != source.place {
        return malformed(machine, "a byte qualification change names another source");
    }
    let (held, _) = displayed(&places.argument(source));
    let (shown, _) = displayed(destination);
    let mut byte_domain = false;
    let mut established = true;
    for &(id, subject) in shown.iter().filter(|domain| !held.contains(domain)) {
        let declared = domain(module, id).ok_or(StructuralQualificationError {
            violation: None,
            machine,
            detail: "a structural qualification change adds an absent domain",
        })?;
        if declared.byte_predicate.is_none() {
            continue;
        }
        let root = places
            .machine
            .structural_place_type(change.destination)
            .ok_or(StructuralQualificationError {
                violation: None,
                machine,
                detail: "a byte qualification change has no declared destination carrier",
            })?;
        let path = match subject {
            DisplayedSubject::Whole => &[][..],
            DisplayedSubject::Referent => &[StructuralPathSegment::Referent][..],
            DisplayedSubject::AllElements => &[StructuralPathSegment::AllElements][..],
        };
        let carrier = crate::runtime_structural_path_tip(types, root, path)
            .ok_or(StructuralQualificationError {
                violation: None,
                machine,
                detail: "a byte qualification change has no declared displayed carrier",
            })?
            .id;
        if !crate::byte_predicate_carrier(types, carrier) {
            return malformed(
                machine,
                "a byte qualification change has a non-byte carrier",
            );
        }
        let predicates = crate::byte_qualification_predicates_in(
            module.types.structural_domains.iter(),
            carrier,
            std::slice::from_ref(&id),
        )
        .ok_or(StructuralQualificationError {
            violation: None,
            machine,
            detail: "a byte qualification change is not a complete primitive byte domain",
        })?;
        let mut argument = source.clone();
        argument.path.extend_from_slice(path);
        let mut supplied =
            crate::byte_sequence_argument_predicates(module, places.machine, &argument).ok_or(
                StructuralQualificationError {
                    violation: None,
                    machine,
                    detail: "a byte qualification change has no reconstructed source predicates",
                },
            )?;
        if let Some(facts) = crate::scalars::bytes::fixed_arrays::immediate_argument_predicates(
            module,
            places.machine,
            transfer_position.0,
            transfer_position.1,
            &argument,
        ) {
            for predicate in facts.predicates() {
                supplied.insert(predicate);
            }
        }
        if let Some(analysis) = incoming.as_mut()
            && let Some(facts) = crate::incoming_byte_sequence_argument_predicates(
                module,
                places.machine,
                analysis,
                transfer_position,
                &argument,
            )
        {
            for predicate in facts.predicates() {
                supplied.insert(predicate);
            }
        }
        byte_domain = true;
        established &= supplied.implies(predicates);
    }
    Ok(byte_domain.then_some(established))
}

/// Pre-sorted per-machine slice view over `module.types.structural_qualification_changes`.
#[derive(Clone, Copy)]
pub(crate) struct MachineChanges<'a> {
    all: &'a [terminal_psi::StructuralQualificationChange],
    indices: &'a [u32],
}

impl<'a> MachineChanges<'a> {
    pub(crate) const fn empty() -> Self {
        Self {
            all: &[],
            indices: &[],
        }
    }

    #[inline]
    pub(crate) fn len(self) -> usize {
        self.indices.len()
    }

    #[inline]
    pub(crate) fn is_empty(self) -> bool {
        self.indices.is_empty()
    }

    #[inline]
    pub(crate) fn get(
        self,
        index: usize,
    ) -> Option<&'a terminal_psi::StructuralQualificationChange> {
        let slot = *self.indices.get(index)? as usize;
        self.all.get(slot)
    }

    #[cfg(test)]
    pub(crate) fn iter(
        self,
    ) -> impl Iterator<Item = &'a terminal_psi::StructuralQualificationChange> {
        self.indices
            .iter()
            .map(move |&slot| &self.all[slot as usize])
    }
}

impl std::ops::Index<usize> for MachineChanges<'_> {
    type Output = terminal_psi::StructuralQualificationChange;

    #[inline]
    fn index(&self, index: usize) -> &Self::Output {
        &self.all[self.indices[index] as usize]
    }
}

/// Pre-sorted per-machine index over `module.types.structural_qualification_changes`
/// built once per module validation pass (zero allocation when empty, lifetime-free
/// so `ModuleAnalyses<'m>` stays covariant in `'m`).
pub(crate) struct MachineChangesIndex {
    sorted: Vec<u32>, // Indices into `changes`, stably sorted by `(machine, edge, argument_ordinal)`.
}

impl MachineChangesIndex {
    pub(crate) fn new(changes: &[terminal_psi::StructuralQualificationChange]) -> Self {
        if changes.is_empty() {
            return Self { sorted: Vec::new() };
        }
        let mut sorted: Vec<u32> =
            (0..u32::try_from(changes.len()).expect("change index overflow")).collect();
        if sorted.len() > 1
            && !changes
                .is_sorted_by_key(|change| (change.machine, change.edge, change.argument_ordinal))
        {
            // Stable sort preserves first-match order when duplicate `(edge, ordinal)` exist.
            sorted.sort_by_key(|&slot| {
                let change = &changes[slot as usize];
                (change.machine, change.edge, change.argument_ordinal)
            });
        }
        Self { sorted }
    }

    pub(crate) fn for_machine<'a>(
        &'a self,
        changes: &'a [terminal_psi::StructuralQualificationChange],
        machine: MachineId,
    ) -> MachineChanges<'a> {
        if self.sorted.is_empty() {
            return MachineChanges::empty();
        }
        let start = self
            .sorted
            .partition_point(|&slot| changes[slot as usize].machine < machine);
        let tail = &self.sorted[start..];
        let end = tail.partition_point(|&slot| changes[slot as usize].machine == machine);
        MachineChanges {
            all: changes,
            indices: &tail[..end],
        }
    }
}

/// Primitive locals and scalar arrays can reference many values in the
/// same machine. Index the declarations only if a lookup is needed.
fn scalar_lookup<'a>(
    machine: &'a TerminalMachine,
) -> impl Fn(ValueId) -> Option<&'a terminal_psi::ValueDeclaration> {
    let declarations = std::cell::LazyCell::new(move || {
        let mut values: Vec<_> = crate::scalar_qualifications::values(machine).collect();
        // Keep the first declaration in traversal order even on malformed
        // input with duplicate IDs, exactly as the linear search did.
        if !values.is_sorted_by_key(|value| value.id) {
            values.sort_by_key(|value| value.id);
        }
        values
    });
    move |id| {
        let slot = declarations.partition_point(|value| value.id < id);
        declarations
            .get(slot)
            .copied()
            .filter(|value| value.id == id)
    }
}

pub(super) fn validate_machine(
    rows: &DescriptorRowSource<'_, '_>,
    places: &Declared<'_>,
    changes: MachineChanges<'_>,
    facts: &crate::membership_facts::MembershipFacts,
    inhabitation: &std::sync::OnceLock<Option<crate::inhabitation::Inhabitation>>,
    mut incoming: Option<&mut crate::descriptor_results::DescriptorAnalysis<'_>>,
) -> Judged<Vec<(EdgeId, bool)>> {
    let module = rows.module();
    let machine = places.machine;
    let field_keeps_domains = |operation: &terminal_psi::Operation,
                               field: Option<StructuralFieldId>,
                               public: &Memberships,
                               actual: &Memberships| {
        public == actual
            || !module.execution.packages.sites.is_empty()
                && rows
                    .analyses()
                    .ok()
                    .and_then(|analyses| analyses.package_sites().ok())
                    .is_some_and(|sites| {
                        field
                            .or_else(|| sites.projected_field(machine.id, operation.id))
                            .is_some_and(|field| {
                                sites.field_memberships(
                                    module, machine.id, operation, field, public, actual,
                                )
                            })
                    })
    };
    let scalar = scalar_lookup(machine);
    let types = rows.type_index();
    let id = Some(machine.id);
    validate_declared(module, types, places)?;
    let mut used = vec![false; changes.len()];
    let mut byte_establishments = Vec::new();
    let mut provisional = Vec::new();
    let return_sources = std::cell::OnceCell::new();
    for block in &machine.blocks {
        for (edge, target, arguments) in block.terminator.successor_edge_transfers() {
            let Some(target) = machine.block(&target) else {
                return malformed(id, "a structural successor names an absent block");
            };
            if target.structural_parameters.len() != arguments.len() {
                return malformed(
                    id,
                    "a structural successor has a different parameter roster",
                );
            }
            for (ordinal, (argument, parameter)) in arguments
                .iter()
                .zip(&target.structural_parameters)
                .enumerate()
            {
                let expected = Memberships::of(
                    &parameter.qualifications,
                    &parameter.projected_qualifications,
                );
                let change = if changes.is_empty() {
                    None
                } else {
                    u32::try_from(ordinal)
                        .ok()
                        .and_then(|arg_ordinal| find_change_index(changes, (edge, arg_ordinal)))
                };
                match change {
                    Some(index) => {
                        used[index] = true;
                        if changes[index].destination != parameter.place {
                            return malformed(
                                id,
                                "a structural qualification change names another destination",
                            );
                        }
                        let position = u32::try_from(block.operations.len()).map_err(|_| {
                            StructuralQualificationError {
                                violation: None,
                                machine: id,
                                detail: "a byte qualification use exceeds its descriptor graph",
                            }
                        })?;
                        validate_change(
                            module,
                            places,
                            &changes[index],
                            argument,
                            &expected,
                            target.id,
                            facts,
                        )?;
                        if let Some(established) = byte_change_judgment(
                            module,
                            types,
                            places,
                            &changes[index],
                            argument,
                            &expected,
                            (block.id, position),
                            incoming.as_deref_mut(),
                        )? {
                            byte_establishments.push((edge, established));
                        }
                    }
                    None => {
                        let actual = argument_memberships(
                            module,
                            types,
                            places,
                            argument,
                            parameter.structural_type,
                        )?;
                        require_exact(
                            places,
                            &actual,
                            &expected,
                            "a structural successor does not deliver its parameter's exact domains",
                        )?;
                    }
                }
            }
        }
        // A structural return of an owned `ProvedEmpty` value along a no-normal
        // path (`inhabitation`) delivers no result, whether or not the machine
        // declares a structural result of another type, so it owes no result's
        // domains.
        if let Terminator::ReturnStructural { source, .. } = &block.terminator
            && let Some(result) = machine.result.structural()
        {
            let uninhabited_other = machine.structural_place_type(*source)
                != Some(result.structural_type)
                && inhabitation
                    .get_or_init(|| {
                        #[cfg(test)]
                        operation_permissions::qualification_benchmark::record_preparation();
                        crate::inhabitation::Inhabitation::prepare(
                            &crate::inhabitation::TerminalContracts::from_slice(
                                &module.types.structural_types,
                            ),
                        )
                        .ok()
                    })
                    .as_ref()
                    .zip(
                        return_sources
                            .get_or_init(|| {
                                crate::normal_completion::ReturnSources::new(machine).ok()
                            })
                            .as_ref(),
                    )
                    .is_some_and(|(types, sources)| {
                        sources.is_uninhabited_return(&block.terminator, types) == Ok(true)
                    });
            if !uninhabited_other {
                require_exact(
                    places,
                    &places.root(*source),
                    &Memberships::of(&result.qualifications, &result.projected_qualifications),
                    "a structural return does not deliver its result's exact domains",
                )?;
            }
        }
        if let Some((_, inputs)) = block.terminator.declared_invocation() {
            validate_arguments(module, types, places, inputs, None)?;
        }
        for operation in &block.operations {
            let result = operation.result.structural();
            // Ordinary record casts establish membership at a checked edge.
            // A provider may establish membership when its boundary completes.
            if result.is_some_and(|result| !result.qualification_establishments.is_empty())
                && !matches!(operation.kind, OperationKind::BoundaryCall { .. })
            {
                return malformed(
                    id,
                    "a structural issuer claim on an operation requires a boundary completion",
                );
            }
            let produced = result.map(|result| {
                Memberships::of(&result.qualifications, &result.projected_qualifications)
            });
            if let Some(inputs) = operation.declared_invocation() {
                validate_arguments(module, types, places, inputs, produced.as_ref())?;
                continue;
            }
            if let Some(call) = operation.kind.callable_invocation()
                && !module.execution.packages.sites.is_empty()
                && let Some(expected) = rows
                    .analyses()
                    .ok()
                    .and_then(|analyses| analyses.package_sites().ok())
                    .and_then(|sites| sites.invocation_contract(machine.id, operation.id))
            {
                let Some(contract) = module
                    .execution
                    .callables
                    .contract(call.contract)
                    .filter(|contract| contract.id == expected)
                else {
                    return malformed(id, "a package call lost its opened contract");
                };
                let result = contract.proof_result.structural().map(|result| {
                    Memberships::of(&result.qualifications, &result.projected_qualifications)
                });
                validate_call_memberships(
                    module,
                    types,
                    places,
                    call.structural_arguments,
                    &contract.structural_parameters,
                    result,
                    produced.as_ref(),
                )?;
                continue;
            }
            let Some(produced) = produced else {
                if let OperationKind::StoreStructuralField {
                    destination,
                    path,
                    field,
                    value,
                    ..
                } = &operation.kind
                {
                    let target = match field {
                        Some(field) => {
                            selected_field(module, types, machine, *destination, path, *field)?
                        }
                        None => path.clone(),
                    };
                    require_exact(
                        places,
                        &places.argument(value),
                        &places.at(*destination, &target),
                        "a structural store does not deliver its destination's exact domains",
                    )?;
                }
                continue;
            };
            let result_type = result.map(|result| result.structural_type);
            match &operation.kind {
                OperationKind::MoveStructuralField {
                    source,
                    path,
                    field: Some(field),
                } => {
                    let selected = selected_field(module, types, machine, *source, path, *field)?;
                    if !field_keeps_domains(
                        operation,
                        Some(*field),
                        &places.at(*source, &selected),
                        &produced,
                    ) {
                        return malformed(
                            id,
                            "a structural move does not keep its source's exact domains",
                        );
                    }
                }
                OperationKind::StructuralLeafCopy { source, path }
                | OperationKind::MoveStructuralField {
                    source,
                    path,
                    field: None,
                } => require_exact(
                    places,
                    &places.at(*source, path),
                    &produced,
                    "a structural copy does not keep its source's exact domains",
                )?,
                OperationKind::MoveStructuralValue { source } => {
                    if !field_keeps_domains(operation, None, &places.argument(source), &produced) {
                        return malformed(
                            id,
                            "a structural move does not keep its source's exact domains",
                        );
                    }
                }
                OperationKind::EstablishRecord { fields }
                | OperationKind::EstablishStructuralCase { fields, .. } => {
                    let case = match &operation.kind {
                        OperationKind::EstablishStructuralCase { result_case, .. } => {
                            Some(*result_case)
                        }
                        _ => None,
                    };
                    if !produced.whole.is_empty() {
                        return malformed(id, "a structural literal cannot establish a domain");
                    }
                    let mut covered = Vec::new();
                    for initializer in fields {
                        let Some(segments) = result_type
                            .and_then(|ty| field_segments(module, ty, case, initializer.field))
                        else {
                            return malformed(id, "a structural literal names an absent field");
                        };
                        // The result declares the domains that later stores must deliver.
                        // Affine replay keeps a vacant member unavailable until its store.
                        if initializer.value == terminal_psi::RecordFieldValue::Uninitialized {
                            covered.push(segments);
                            continue;
                        }
                        let expected = produced.beneath(&segments);
                        let actual = match initializer.value.as_structural() {
                            Some(argument) => places.argument(argument),
                            None => Memberships::default(),
                        };
                        if !field_keeps_domains(
                            operation,
                            Some(initializer.field),
                            &expected,
                            &actual,
                        ) {
                            return malformed(
                                id,
                                "a structural literal's field does not deliver its declared domains",
                            );
                        }
                        covered.push(segments);
                    }
                    if produced.projected.iter().any(|row| {
                        // Other cases retain their conditional field domains
                        // in the result type, but supply no storage in this
                        // literal. validate_declared checked their full paths.
                        let inactive_case = matches!(
                            (case, row.path.first()),
                            (Some(active), Some(StructuralPathSegment::Case(declared)))
                                if active != *declared
                        );
                        !inactive_case
                            && !covered
                                .iter()
                                .any(|segments| row.path.starts_with(segments))
                    }) {
                        return malformed(
                            id,
                            "a structural literal declares a domain no field initializer supplies",
                        );
                    }
                }
                OperationKind::EstablishScalarCase { result_case, .. } => {
                    if !produced.whole.is_empty() {
                        return malformed(id, "a structural literal cannot establish a domain");
                    }
                    // A scalar or unit case carries no structural fields; only
                    // inactive cases may retain conditional structural domains.
                    if produced.projected.iter().any(|row| {
                        !matches!(
                            row.path.first(),
                            Some(StructuralPathSegment::Case(declared)) if *declared != *result_case
                        )
                    }) {
                        return malformed(
                            id,
                            "a structural literal declares a domain no field initializer supplies",
                        );
                    }
                }
                OperationKind::EstablishStructuralArray { elements } => {
                    if !produced.whole.is_empty()
                        || produced.projected.iter().any(|row| {
                            row.path.first() != Some(&StructuralPathSegment::AllElements)
                        })
                    {
                        return malformed(
                            id,
                            "a collection literal can declare only the domains of its elements",
                        );
                    }
                    let expected = produced.beneath(&[StructuralPathSegment::AllElements]);
                    for element in elements {
                        require_exact(
                            places,
                            &places.argument(element),
                            &expected,
                            "a collection element does not deliver its declared domains",
                        )?;
                    }
                }
                OperationKind::EstablishElementView {
                    source,
                    region: terminal_psi::ElementViewRegion::WholeCollection,
                    ..
                }
                | OperationKind::EstablishMutableElementView {
                    source,
                    region: terminal_psi::ElementViewRegion::WholeCollection,
                    ..
                }
                | OperationKind::ElementViewSubslice { source, .. } => {
                    let mut expected = Memberships::default();
                    if let Some((_, root, memberships)) = places.row(source.place)
                        && !memberships.projected.is_empty()
                        && let Some(StructuralTypeShape::ElementView { element, .. }) = result_type
                            .and_then(|id| module.structural_type(id))
                            .map(|row| &row.shape)
                        && let Some(collection) =
                            crate::runtime_structural_path_tip(types, *root, &source.path)
                        && crate::storage::collection_backing::collection_backing_indexed(
                            types,
                            collection.id,
                            *element,
                        )
                        .is_some()
                    {
                        // A window keeps the domains of each element. The
                        // backing's own domains do not describe the descriptor.
                        expected.projected = memberships.beneath(&source.path).projected;
                        expected
                            .projected
                            .retain(StructuralPathQualification::is_element_membership);
                    }
                    require_exact(
                        places,
                        &expected,
                        &produced,
                        "an element view does not keep its source elements' exact domains",
                    )?;
                }
                OperationKind::BorrowAt { .. } if !produced.is_empty() => {
                    return Err(StructuralQualificationError {
                        machine: id,
                        detail: "a native address carries no domain membership for its referent; establish the domain through its declared route",
                        violation: Some(QualificationViolation::Operation {
                            machine: machine.id,
                            operation: operation.id,
                        }),
                    });
                }
                // The same referent and projected fields remain qualified when
                // only the descriptor's access changes.
                OperationKind::UpgradeMutability { source } => require_exact(
                    places,
                    &places.argument(source),
                    &produced,
                    "upgrading mutability must preserve the source borrow's exact domains",
                )?,
                // A reference carries the source's exact memberships at
                // the referent, including the source's whole-value domains.
                // When borrowing a qualified scalar field (`@mutable cell.value`),
                // the field's scalar qualifications live in `scalar_qualifications.fields`
                // and mirror onto the reference's `PrimitiveScalar` referent.
                OperationKind::EstablishReference { source, .. } => {
                    let lent = match result_type
                        .and_then(|ty| module.structural_type(ty))
                        .map(|row| &row.shape)
                    {
                        Some(StructuralTypeShape::Reference { referent, .. }) => {
                            argument_memberships(module, types, places, source, *referent)?
                        }
                        _ => places.argument(source),
                    };
                    let expected = if lent.is_empty() {
                        Memberships::default()
                    } else {
                        let mut expected = Memberships::default();
                        expected
                            .projected
                            .reserve(lent.whole.len() + lent.projected.len());
                        expected
                            .projected
                            .extend(lent.whole.into_iter().map(|domain| {
                                StructuralPathQualification {
                                    path: [StructuralPathSegment::Referent].into(),
                                    domain,
                                }
                            }));
                        for row in lent.projected {
                            let mut path = Vec::with_capacity(1 + row.path.len());
                            path.push(StructuralPathSegment::Referent);
                            path.extend_from_slice(&row.path);
                            expected.projected.push(StructuralPathQualification {
                                path: path.into(),
                                domain: row.domain,
                            });
                        }
                        Memberships::of(&expected.whole, &expected.projected)
                    };
                    require_exact(
                        places,
                        &expected,
                        &produced,
                        "a reference does not keep its referent's exact domains",
                    )?;
                }
                // A reserved home holds nothing until a store fills it; the
                // store delivers its domains.
                OperationKind::EstablishStructuralLocal {} => {}
                OperationKind::EstablishPrimitiveLocal { value, .. } => {
                    let Some(carrier) = result_type else {
                        return malformed(id, "primitive local has no declared result carrier");
                    };
                    let Some(source) = scalar(*value) else {
                        return malformed(
                            id,
                            "primitive initializer lost its exact SSA declaration",
                        );
                    };
                    let Some(expected) = crate::primitive_scalar_memberships(
                        types,
                        module.types.structural_domains.iter(),
                        &module.types.scalar_qualifications,
                        carrier,
                        source,
                    ) else {
                        return malformed(
                            id,
                            "primitive initializer lost its exact scalar membership correspondence",
                        );
                    };
                    require_exact(
                        places,
                        &Memberships::of(&expected, &[]),
                        &produced,
                        "primitive local does not preserve its initializer's exact domains",
                    )?;
                }
                OperationKind::EstablishScalarArray { elements } => {
                    let Some(carrier) = result_type else {
                        return malformed(id, "scalar array has no declared result carrier");
                    };
                    let Some((leaf, path)) =
                        crate::scalar_qualifications::scalar_array_leaf_projection(module, carrier)
                    else {
                        return malformed(id, "scalar array has no primitive leaf");
                    };
                    let Some(first) = elements.first() else {
                        if !produced.is_empty() {
                            return malformed(
                                id,
                                "an empty scalar array cannot establish a declared domain",
                            );
                        }
                        continue;
                    };
                    let Some(first_source) = scalar(*first) else {
                        return malformed(
                            id,
                            "scalar array element lost its exact SSA declaration",
                        );
                    };
                    let Some(expected_domains) = crate::primitive_scalar_memberships(
                        types,
                        module.types.structural_domains.iter(),
                        &module.types.scalar_qualifications,
                        leaf,
                        first_source,
                    ) else {
                        return malformed(
                            id,
                            "scalar array element lost its exact scalar membership correspondence",
                        );
                    };
                    for element in &elements[1..] {
                        let Some(source) = scalar(*element) else {
                            return malformed(
                                id,
                                "scalar array element lost its exact SSA declaration",
                            );
                        };
                        if source.qualifications != first_source.qualifications {
                            return malformed(
                                id,
                                "scalar array elements do not share one exact qualification set",
                            );
                        }
                    }
                    let mut projected = Vec::new();
                    StructuralPathQualification::append_under(
                        &expected_domains,
                        &[],
                        &path,
                        &mut projected,
                    );
                    require_exact(
                        places,
                        &Memberships::of(&[], &projected),
                        &produced,
                        "scalar array does not preserve its elements' exact domains",
                    )?;
                }
                OperationKind::EstablishZeroedStructural {} => {
                    let carrier = result_type.ok_or(StructuralQualificationError {
                        violation: None,
                        machine: id,
                        detail: "zero provisioning has no declared result carrier",
                    })?;
                    let active_projected = produced
                        .projected
                        .iter()
                        .filter_map(|row| {
                            // Zero-initialization populates only each sum's first case, so
                            // projected domains under a non-first case are inactive here
                            // (`validate_declared` already checked their full paths).
                            match zero_active_path(types, carrier, &row.path) {
                                Ok(false) => None,
                                Ok(true) => Some(Ok(row)),
                                Err(detail) => Some(Err(detail)),
                            }
                        })
                        .collect::<Result<Vec<_>, _>>()
                        .map_err(|detail| StructuralQualificationError {
                            violation: None,
                            machine: id,
                            detail,
                        })?;
                    let rows = produced
                        .whole
                        .iter()
                        .map(|domain| (&[][..], *domain))
                        .chain(
                            active_projected
                                .iter()
                                .map(|row| (row.path.as_ref(), row.domain)),
                        );
                    let byte = |(_, id): &(_, _)| {
                        domain(module, *id).is_some_and(|domain| domain.byte_predicate.is_some())
                    };
                    // A standalone zero can carry ordinary projected fields' defaults
                    // and unrestricted marker domains, whole or at array elements:
                    // zero already satisfies a domain with no predicate, issuer or
                    // prerequisite. Any other new whole domain or element domain is
                    // only a provisional initializer for a record or selected case
                    // field, whose repair window proves it.
                    if rows.clone().filter(|row| !byte(row)).any(|(path, id)| {
                        domain(module, id).is_some_and(|domain| {
                            domain.establishment_routes.is_some()
                                || !domain.has_no_required_memberships()
                                || ((path.is_empty()
                                    || path.last() == Some(&StructuralPathSegment::AllElements))
                                    && !domain.predicate.as_ref().is_some_and(|predicate| {
                                        predicate.proposition == Proposition::Truth
                                    }))
                        })
                    }) {
                        let result = result.expect("zero result carrier checked above");
                        provisional.push((result.place, block.id, operation.id));
                    }
                    if !crate::structural::zeroed_structural::zeroed_byte_qualifications_hold(
                        types,
                        module.types.structural_domains.iter(),
                        carrier,
                        rows.clone().filter(byte),
                    ) || rows.filter(|row| !byte(row)).any(|(path, id)| {
                        !zero_admits(module, types, machine, carrier, &produced, path, id)
                    }) {
                        return malformed(
                            id,
                            "zero provisioning cannot establish a structural domain",
                        );
                    }
                }
                _ if produced.is_empty() => {}
                // Byte and content domains have their own judgment
                // (`bytes`, `content_transformations`).
                _ if produced
                    .whole
                    .iter()
                    .chain(produced.projected.iter().map(|row| &row.domain))
                    .all(|domain| judged_elsewhere(module, *domain)) => {}
                _ => {
                    return malformed(
                        id,
                        "an ordinary structural operation cannot establish a declared domain",
                    );
                }
            }
        }
    }
    if used.iter().any(|used| !used) {
        return malformed(
            id,
            "a structural qualification change names no successor argument",
        );
    }
    validate_provisional_uses(machine, &mut provisional)?;
    Ok(byte_establishments)
}

/// The actual zero must go straight into one field of its aggregate. It
/// cannot be read, returned, forwarded, projected or supplied twice.
fn validate_provisional_uses(
    machine: &TerminalMachine,
    provisional: &mut [(PlaceId, BlockId, OperationId)],
) -> Judged<()> {
    if provisional.is_empty() {
        return Ok(());
    }
    if provisional.len() > 1 && !provisional.is_sorted_by_key(|row| row.0) {
        provisional.sort_unstable_by_key(|row| row.0);
    }
    let index = |root| provisional.binary_search_by_key(&root, |row| row.0).ok();
    let mut delivered = vec![false; provisional.len()];
    let error = "a provisional structural zero must initialize exactly one aggregate field";
    for block in &machine.blocks {
        for operation in &block.operations {
            check_storage_uses(&operation.kind, |storage, _| {
                let Some((root, index)) = crate::storage::storage_use_root(storage)
                    .and_then(|root| index(root).map(|index| (root, index)))
                else {
                    return Ok(());
                };
                let supplied = match &operation.kind {
                    OperationKind::EstablishRecord { fields }
                    | OperationKind::EstablishStructuralCase { fields, .. } => {
                        fields.iter().any(|field| {
                            field.value.as_structural().is_some_and(|value| {
                                value.place == root
                                    && value.path.is_empty()
                                    && value.access == terminal_psi::StructuralAccess::Owned
                            })
                        })
                    }
                    _ => false,
                };
                if !supplied
                    || provisional[index].1 != block.id
                    || provisional[index].2 >= operation.id
                    || std::mem::replace(&mut delivered[index], true)
                {
                    return malformed(Some(machine.id), error);
                }
                Ok(())
            })?;
        }
        let mut provisional_use = false;
        block
            .terminator
            .visit_execution_storage_uses_with_arguments(
                |_| true,
                |usage| provisional_use |= index(usage.root).is_some(),
            );
        if provisional_use {
            return malformed(Some(machine.id), error);
        }
    }
    if delivered.into_iter().all(|used| used) {
        Ok(())
    } else {
        malformed(Some(machine.id), error)
    }
}

/// The path to `field` of the value at `path` beneath `root`.
pub(super) fn selected_field(
    module: &TerminalModule,
    types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    machine: &TerminalMachine,
    root: PlaceId,
    path: &[StructuralPathSegment],
    field: StructuralFieldId,
) -> Judged<Vec<StructuralPathSegment>> {
    let id = Some(machine.id);
    let Some(root_type) = machine.structural_place_type(root) else {
        return malformed(id, "a structural field access has no declared root");
    };
    let Some(owner) = crate::qualification_path_carrier(types, root_type, path) else {
        return malformed(id, "a structural field access has no declared owner");
    };
    let Some(segments) = field_segments(module, owner, None, field) else {
        return malformed(id, "a structural field access names an absent field");
    };
    let mut selected = path.to_vec();
    selected.extend(segments);
    Ok(selected)
}

pub(super) fn validate_arguments(
    module: &TerminalModule,
    types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    places: &Declared<'_>,
    inputs: terminal_psi::ModuleInvocationInputs<'_, TargetMachineCallable>,
    produced: Option<&Memberships>,
) -> Judged<()> {
    let id = places.machine();
    let (formals, result) = match inputs.callee {
        TargetMachineCallable::Machine(callee) => {
            let Some(contract) =
                module.invocation_machine_contract(callee, inputs.required_contract)
            else {
                return malformed(id, "a structural call lost its exact declared contract");
            };
            (
                contract.structural_parameters.as_slice(),
                contract.result.structural().map(|result| {
                    Memberships::of(&result.qualifications, &result.projected_qualifications)
                }),
            )
        }
        TargetMachineCallable::Boundary(boundary) => {
            let Some(boundary) = module.boundary_machine(boundary) else {
                return malformed(id, "a structural call lost its boundary declaration");
            };
            (
                boundary.structural_parameters.as_slice(),
                match &boundary.result {
                    terminal_psi::BoundaryMachineResult::Structural(result) => Some(
                        Memberships::of(&result.qualifications, &result.projected_qualifications),
                    ),
                    _ => None,
                },
            )
        }
    };
    validate_call_memberships(
        module,
        types,
        places,
        inputs.structural_arguments,
        formals,
        result,
        produced,
    )
}

/// The memberships delivered by `argument` to a destination of `carrier`.
/// When `argument` borrows a qualified scalar field of a record (`@mutable
/// cell.value`) for a `PrimitiveScalar` destination, the field's domains live
/// in `scalar_qualifications.fields` and mirror onto the destination's
/// `PrimitiveScalar` carrier.
fn argument_memberships(
    module: &TerminalModule,
    types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    places: &Declared<'_>,
    argument: &terminal_psi::StructuralArgument,
    carrier: StructuralTypeId,
) -> Judged<Memberships> {
    let mut delivered = places.argument(argument);
    if matches!(
        types.find(carrier).map(|row| &row.shape),
        Some(StructuralTypeShape::PrimitiveScalar(_))
    ) && let Some((_, root, _)) = places.row(argument.place)
        && let Some(field) = crate::runtime_structural_field(types, *root, &argument.path)
        && let Some(field_qual) = {
            let fields = &module.types.scalar_qualifications.fields;
            fields
                .binary_search_by_key(&field.id, |row| row.field)
                .ok()
                .map(|index| &fields[index])
        }
        && !field_qual.value_type.qualifications.is_empty()
    {
        let value_declaration = terminal_psi::ValueDeclaration {
            id: semantic_vocabulary::ValueId::new(1).expect("nonzero"),
            scalar_type: field_qual.value_type.scalar_type,
            qualifications: field_qual.value_type.qualifications,
            secrecy: field_qual.value_type.secrecy,
        };
        let Some(mirrored) = crate::primitive_scalar_memberships(
            types,
            module.types.structural_domains.iter(),
            &module.types.scalar_qualifications,
            carrier,
            &value_declaration,
        ) else {
            return malformed(
                places.machine(),
                "scalar field argument lost its exact scalar membership correspondence",
            );
        };
        delivered.whole.extend(mirrored);
        delivered = Memberships::of(&delivered.whole, &delivered.projected);
    }
    Ok(delivered)
}

pub(super) fn validate_call_memberships(
    module: &TerminalModule,
    types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    places: &Declared<'_>,
    arguments: &[terminal_psi::StructuralArgument],
    formals: &[terminal_psi::StructuralParameterDeclaration],
    result: Option<Memberships>,
    produced: Option<&Memberships>,
) -> Judged<()> {
    let id = places.machine();
    if formals.len() != arguments.len() {
        return malformed(id, "a structural call has a different formal roster");
    }
    for (argument, formal) in arguments.iter().zip(formals) {
        let actual = argument_memberships(module, types, places, argument, formal.structural_type)?;
        require_exact(
            places,
            &actual,
            &Memberships::of(&formal.qualifications, &formal.projected_qualifications),
            "a structural call argument does not deliver its formal's exact domains",
        )?;
    }
    if let Some(produced) = produced {
        require_exact(
            places,
            produced,
            &result.unwrap_or_default(),
            "a structural call result differs from its callee's declared domains",
        )?;
    }
    Ok(())
}

#[test]
fn scalar_lookup_matches_first_declaration_across_sparse_and_duplicate_ids() {
    let declaration = |number| terminal_psi::ValueDeclaration {
        id: ValueId::new(number).unwrap(),
        scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        qualifications: Default::default(),
        secrecy: Default::default(),
    };
    let mut machine = crate::module_analyses::tests::machine(1, Vec::new());
    machine.contract.parameters = vec![declaration(9), declaration(2)];
    machine.blocks[0].parameters =
        vec![declaration(2), declaration(1000000), declaration(5)].into();
    let lookup = scalar_lookup(&machine);
    for number in [1, 2, 3, 5, 9, 10, 1000000, 1000001] {
        let id = ValueId::new(number).unwrap();
        let expected = crate::scalar_qualifications::values(&machine).find(|value| value.id == id);
        assert_eq!(
            lookup(id).map(std::ptr::from_ref),
            expected.map(std::ptr::from_ref)
        );
    }
}
