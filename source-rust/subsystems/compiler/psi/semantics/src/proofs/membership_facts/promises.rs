// Collects normal-return membership obligations across machines, declaration contracts, providers, and callable descriptors, and verifies normal-return contract refinement.

use super::*;

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum ReturnPromise {
    Result(Fact),
    Input(Fact),
}

pub(super) fn selected_normal_input(
    type_index: &StructuralTypeIndex<'_>,
    subjects: &NormalSubjects<'_>,
    row: &RuntimeDomainMembership,
    selected_values: &[ValueDeclaration],
    selected_places: &[StructuralParameterDeclaration],
) -> Judged<SubjectBinding> {
    let (_, index, source) =
        inputs::formal_binding(type_index, subjects.values, subjects.places, row, None)?;
    let actual = match &source {
        SubjectBinding::Scalar { .. } => {
            let formal = selected_values
                .get(index)
                .ok_or_else(|| unavailable(None, "normal input has no selected scalar formal"))?;
            SubjectBinding::Scalar {
                formal: formal.id,
                carrier: formal.scalar_type,
                actual: formal.id,
            }
        }
        SubjectBinding::Structural { .. } => {
            let formal = selected_places.get(index).ok_or_else(|| {
                unavailable(None, "normal input has no selected structural formal")
            })?;
            SubjectBinding::Structural {
                formal: formal.place,
                carrier: formal.structural_type,
                actual: DescriptorLocation::whole(formal.place),
            }
        }
        SubjectBinding::Unit => return Err(unavailable(None, "normal input names a unit result")),
    };
    bind_result(None, source, &actual)
}

/// An exact machine may establish provenance on its own whole result. An
/// issuer identity alone proves no predicate, prerequisite or conserved content.
fn exact_issuer_establishes_result(
    module: &TerminalModule,
    machine: &TerminalMachine,
    fact: &Fact,
) -> bool {
    use semantic_vocabulary::Proposition;
    use terminal_psi::{StructuralEstablishmentRoute, TerminalMachineResult};

    let routes = match (&machine.result, &fact.subject, fact.domain) {
        (TerminalMachineResult::Scalar(result), Subject::Value(value), Domain::Scalar(id))
            if result.id == *value =>
        {
            crate::scalar_qualifications::scalar_domain(module, id)
                .filter(|domain| {
                    domain
                        .predicate
                        .as_ref()
                        .is_some_and(|predicate| predicate.proposition == Proposition::Truth)
                        && domain.has_no_required_memberships()
                })
                .and_then(|domain| domain.establishment_routes.as_deref())
        }
        (
            TerminalMachineResult::Structural(result),
            Subject::Storage {
                version: ContentPlaceVersion::Current,
                location,
            },
            Domain::Structural(id),
        ) if *location == DescriptorLocation::whole(result.place) => module
            .structural_domain(id)
            .filter(|domain| {
                domain.complete_predicate_theory
                    && domain
                        .predicate
                        .as_ref()
                        .is_some_and(|predicate| predicate.proposition == Proposition::Truth)
                    && domain.byte_predicate.is_none()
                    && domain.content_projection.is_none()
                    && domain.has_no_required_memberships()
            })
            .and_then(|domain| domain.establishment_routes.as_deref()),
        _ => None,
    };
    let (Some(routes), Some(declaration)) = (routes, machine.declaration.as_ref()) else {
        return false;
    };
    routes.iter().any(|route| {
        matches!(route, StructuralEstablishmentRoute::ExactMachine { .. })
            && crate::domain_issuance::issuer_route_authorizes(module, machine, declaration, route)
    })
}

fn append_promises<'a>(
    module: &TerminalModule,
    type_index: &StructuralTypeIndex<'_>,
    predicates: &[Domain],
    promises: &mut Vec<(MachineId, ReturnPromise)>,
    machine: &TerminalMachine,
    subjects: &NormalSubjects<'_>,
    rows: impl IntoIterator<Item = &'a RuntimeDomainMembership>,
) -> Judged<()> {
    for row in rows {
        let result = is_result_subject(&subjects.result, row);
        let binding = if result {
            subjects.result.clone()
        } else {
            selected_normal_input(
                type_index,
                subjects,
                row,
                &machine.parameters,
                &machine.structural_parameters,
            )?
        };
        let fact = binding.membership(module, type_index, Some(machine.id), row)?;
        if result
            && (conserved_into_result(module, machine, &fact)
                || exact_issuer_establishes_result(module, machine, &fact))
        {
            continue;
        }
        // Cases, indices and dereferences still owe formation evidence;
        // their conditional field types cannot establish that themselves.
        if fact.needs_projection_evidence() || predicates.binary_search(&fact.domain).is_err() {
            promises.push((
                machine.id,
                if result {
                    ReturnPromise::Result(fact)
                } else {
                    ReturnPromise::Input(fact)
                },
            ));
        }
    }
    Ok(())
}

/// Join each published promise to its checked body once. A provider's normal
/// guarantees are owed even when its implementation omits an explicit clause.
pub(super) fn prepare_promises(
    module: &TerminalModule,
    type_index: &StructuralTypeIndex<'_>,
) -> Judged<Vec<(MachineId, ReturnPromise)>> {
    // Pure predicates are still ordinary postconditions. Retain their header
    // rows, but do not invent an additional issuer obligation for their bodies.
    let mut predicates = module
        .types
        .scalar_qualifications
        .domains
        .iter()
        .filter(|domain| {
            domain.establishment_routes.is_none() && domain.has_no_required_memberships()
        })
        .map(|domain| Domain::Scalar(domain.id))
        .chain(
            module
                .types
                .structural_domains
                .iter()
                .filter(|domain| domain.is_pure_predicate() && domain.byte_predicate.is_none())
                .map(|domain| Domain::Structural(domain.id)),
        )
        .collect::<Vec<_>>();
    if predicates.len() > 1 && !predicates.windows(2).all(|pair| pair[0] < pair[1]) {
        if !predicates.is_sorted() {
            predicates.sort_unstable();
        }
        predicates.dedup();
    }
    let mut promises = Vec::new();
    for machine in &module.machines {
        append_promises(
            module,
            type_index,
            &predicates,
            &mut promises,
            machine,
            &NormalSubjects {
                values: &machine.parameters,
                places: &machine.structural_parameters,
                result: result_binding(&machine.result),
            },
            &machine.contract.membership_ensures,
        )?;
    }
    for header in &module.execution.declaration_contracts {
        let Some(selected) = header.selected_application.as_ref() else {
            continue;
        };
        let machine = module.machine(selected.realization).ok_or_else(|| {
            unavailable(
                selected.realization,
                "membership public contract has no checked realization",
            )
        })?;
        inputs::entails(
            module,
            type_index,
            header.into(),
            (&machine.contract).into(),
        )
        .map_err(|reason| unavailable(machine.id, reason))?;
        if header.membership_ensures.is_empty() {
            continue;
        }
        let binding = bind_result(
            Some(machine.id),
            result_binding(&header.result),
            &result_binding(&machine.result),
        )?;
        append_promises(
            module,
            type_index,
            &predicates,
            &mut promises,
            machine,
            &NormalSubjects {
                values: &header.parameters,
                places: &header.structural_parameters,
                result: binding,
            },
            &header.membership_ensures,
        )?;
    }
    for candidate in &module.interfaces.provider_candidates {
        let boundary = module.boundary_machine(candidate.boundary).ok_or_else(|| {
            unavailable(
                candidate.candidate,
                "membership provider has no boundary requirement",
            )
        })?;
        let machine = module.machine(candidate.candidate).ok_or_else(|| {
            unavailable(
                candidate.candidate,
                "membership provider has no checked realization",
            )
        })?;
        let boundary_scalar = if !machine.contract.membership_requires.is_empty() {
            let scalar = boundary.scalar_contract_parameters().ok_or_else(|| {
                unavailable(
                    machine.id,
                    "provider input membership has no exact public parameters",
                )
            })?;
            inputs::entails(
                module,
                type_index,
                inputs::Formals {
                    values: &scalar,
                    places: &boundary.structural_parameters,
                    rows: &boundary.membership_requires,
                    scalar_domains: &boundary.scalar_domain_requirements,
                },
                (&machine.contract).into(),
            )
            .map_err(|reason| unavailable(machine.id, reason))?;
            Some(scalar)
        } else {
            None
        };
        if boundary.membership_ensures.is_empty() {
            continue;
        }
        let binding = bind_result(
            Some(machine.id),
            boundary_binding(Some(machine.id), boundary)?,
            &result_binding(&machine.result),
        )?;
        let scalar = match boundary_scalar {
            Some(scalar) => scalar,
            None => boundary.scalar_contract_parameters().ok_or_else(|| {
                unavailable(machine.id, "normal membership lost its boundary formals")
            })?,
        };
        let subjects = NormalSubjects {
            values: &scalar,
            places: &boundary.structural_parameters,
            result: binding,
        };
        let boundary_state = boundary
            .declaration
            .as_ref()
            .map(|declaration| &declaration.source.state);
        let boundary_established = |row: &RuntimeDomainMembership| {
            is_result_subject(&subjects.result, row)
                && matches!(
                    row,
                    RuntimeDomainMembership::Structural {
                        version: ContentPlaceVersion::Current,
                        domain,
                        ..
                    } if module.structural_domain(*domain).is_some_and(|decl| {
                        decl.authorizes_boundary_requirement(boundary.identity, boundary_state)
                    })
                )
        };
        let required_ensures = boundary
            .membership_ensures
            .iter()
            .filter(|row| !boundary_established(row));
        append_promises(
            module,
            type_index,
            &predicates,
            &mut promises,
            machine,
            &subjects,
            required_ensures,
        )?;
    }
    for descriptor in &module.execution.callables.descriptors {
        let contract = module
            .execution
            .callables
            .contract(descriptor.contract)
            .ok_or_else(|| {
                unavailable(
                    descriptor.machine,
                    "membership descriptor has no exact callable contract",
                )
            })?;
        if contract.proof.membership_ensures.is_empty() {
            continue;
        }
        let machine = module.machine(descriptor.machine).ok_or_else(|| {
            unavailable(
                descriptor.machine,
                "membership descriptor has no checked realization",
            )
        })?;
        let binding = bind_result(
            Some(machine.id),
            result_binding(&contract.proof_result),
            &result_binding(&machine.result),
        )?;
        append_promises(
            module,
            type_index,
            &predicates,
            &mut promises,
            machine,
            &NormalSubjects {
                values: &contract.proof.parameters,
                places: &contract.proof.structural_parameters,
                result: binding,
            },
            &contract.proof.membership_ensures,
        )?;
    }
    if !promises.is_sorted_by(|left, right| left < right) {
        promises.sort_unstable();
        promises.dedup();
    }
    Ok(promises)
}

pub(crate) fn normal_membership_refinement(
    module: &TerminalModule,
    required: crate::calls::callable_refinement::CallableContractView<'_>,
    selected: crate::calls::callable_refinement::CallableContractView<'_>,
) -> Result<(), &'static str> {
    if required.proof.membership_ensures.is_empty() {
        return Ok(());
    }
    let type_index = StructuralTypeIndex::new(&module.types.structural_types);
    validate_roster(None, &required.proof.membership_ensures).map_err(|error| error.detail)?;
    validate_roster(None, &selected.proof.membership_ensures).map_err(|error| error.detail)?;
    let required_subjects = NormalSubjects {
        values: required.scalar_parameters,
        places: required.structural_parameters,
        result: result_binding(required.result),
    };
    let selected_subjects = NormalSubjects {
        values: selected.scalar_parameters,
        places: selected.structural_parameters,
        result: result_binding(selected.result),
    };
    let mut provided = Facts::default();
    let mut selected_results = Vec::new();
    for row in &selected.proof.membership_ensures {
        if is_result_subject(&selected_subjects.result, row) {
            selected_results.push(row);
        } else {
            let fact = selected_subjects
                .binding(&type_index, row, None)
                .and_then(|binding| binding.membership(module, &type_index, None, row))
                .map_err(|error| error.detail)?;
            provided.insert(fact, Some(DependencySet::new()));
        }
    }
    let mut required_results = Vec::new();
    for row in &required.proof.membership_ensures {
        if is_result_subject(&required_subjects.result, row) {
            required_results.push(row);
        } else {
            let query = selected_normal_input(
                &type_index,
                &required_subjects,
                row,
                selected.scalar_parameters,
                selected.structural_parameters,
            )
            .and_then(|binding| binding.membership(module, &type_index, None, row))
            .map_err(|error| error.detail)?;
            if !provided.proves(module, &query) {
                return Err(
                    "selected callable does not guarantee the same input membership on normal return",
                );
            }
        }
    }
    if required_results.is_empty() {
        return Ok(());
    }
    normal_result_membership_refinement_rows(
        module,
        &type_index,
        required.result,
        required_results,
        selected.result,
        selected_results,
    )
}

#[cfg(test)]
pub(crate) fn normal_result_membership_refinement(
    module: &TerminalModule,
    required_result: &terminal_psi::TerminalMachineResult,
    required: &[RuntimeDomainMembership],
    selected_result: &terminal_psi::TerminalMachineResult,
    selected: &[RuntimeDomainMembership],
) -> Result<(), &'static str> {
    if required.is_empty() {
        return Ok(());
    }
    validate_roster(None, required).map_err(|error| error.detail)?;
    validate_roster(None, selected).map_err(|error| error.detail)?;
    let type_index = StructuralTypeIndex::new(&module.types.structural_types);
    normal_result_membership_refinement_rows(
        module,
        &type_index,
        required_result,
        required.iter(),
        selected_result,
        selected.iter(),
    )
}

fn normal_result_membership_refinement_rows<'a>(
    module: &TerminalModule,
    type_index: &StructuralTypeIndex<'_>,
    required_result: &terminal_psi::TerminalMachineResult,
    required: impl IntoIterator<Item = &'a RuntimeDomainMembership>,
    selected_result: &terminal_psi::TerminalMachineResult,
    selected: impl IntoIterator<Item = &'a RuntimeDomainMembership>,
) -> Result<(), &'static str> {
    let selected_binding = result_binding(selected_result);
    let required_binding = bind_result(None, result_binding(required_result), &selected_binding)
        .map_err(|error| error.detail)?;
    let mut provided = Facts::default();
    for row in selected {
        provided.insert(
            selected_binding
                .membership(module, type_index, None, row)
                .map_err(|error| error.detail)?,
            Some(DependencySet::new()),
        );
    }
    let declared = match selected_result {
        terminal_psi::TerminalMachineResult::Unit => Vec::new(),
        terminal_psi::TerminalMachineResult::Scalar(value) => {
            scalar_declarations(module, std::slice::from_ref(value))
                .map_err(|error| error.detail)?
        }
        terminal_psi::TerminalMachineResult::Structural(value) => structural_declaration(
            type_index,
            None,
            value.place,
            value.structural_type,
            &value.qualifications,
            &value.projected_qualifications,
        )
        .map_err(|error| error.detail)?,
    };
    for fact in declared
        .into_iter()
        .filter(|fact| !fact.has_case_projection())
    {
        provided.insert(fact, Some(DependencySet::new()));
    }
    for row in required {
        let query = required_binding
            .membership(module, type_index, None, row)
            .map_err(|error| error.detail)?;
        if let (
            Domain::Scalar(_),
            Subject::Storage { location, .. },
            terminal_psi::TerminalMachineResult::Structural(value),
        ) = (query.domain, &query.subject, selected_result)
            // A case field's type applies only when that case is active.
            // Only an explicit selected guarantee can establish that promise.
            && !query.has_case_projection()
            && let Some(domains) =
                declared_scalar_domains(module, type_index, value.structural_type, location)
        {
            for domain in domains {
                provided.insert(
                    Fact {
                        subject: query.subject.clone(),
                        domain: Domain::Scalar(*domain),
                    },
                    Some(DependencySet::new()),
                );
            }
        }
        if !provided.proves(module, &query) {
            return Err(
                "selected callable contract does not provide its required normal-result membership",
            );
        }
    }
    Ok(())
}

pub(super) fn bind_return_fact(
    machine: MachineId,
    binding: &SubjectBinding,
    fact: &Fact,
) -> Judged<Fact> {
    let subject = match (binding, &fact.subject) {
        (SubjectBinding::Scalar { formal, actual, .. }, Subject::Value(value))
            if value == formal =>
        {
            Subject::Value(*actual)
        }
        (
            SubjectBinding::Structural { formal, actual, .. },
            Subject::Storage {
                version: ContentPlaceVersion::Current,
                location,
            },
        ) => Subject::Storage {
            version: ContentPlaceVersion::Current,
            location: location
                .transported(&DescriptorLocation::whole(*formal), actual)
                .ok_or_else(|| {
                    unavailable(
                        machine,
                        "membership guarantee lost its exact returned value",
                    )
                })?,
        },
        _ => {
            return Err(unavailable(
                machine,
                "membership guarantee lost its exact returned value",
            ));
        }
    };
    Ok(Fact {
        subject,
        domain: fact.domain,
    })
}

/// A whole result keeps a content domain when one of the machine's own
/// conservation laws equates its projection with that of owned inputs that
/// arrive in the domain: the body proves the law, so the result carries
/// exactly the authority the consumed inputs carried
/// ([content custody](wiki/spec/resources/content_custody.md#source-conservation-contracts)).
/// Equal geometry alone never qualifies; only the law's exact transfer does.
fn conserved_into_result(module: &TerminalModule, machine: &TerminalMachine, fact: &Fact) -> bool {
    use semantic_vocabulary::{ContentPlaceVersion, ContentTerm, Proposition};
    let terminal_psi::TerminalMachineResult::Structural(result) = &machine.result else {
        return false;
    };
    let (Domain::Structural(domain), Subject::Storage { location, .. }) =
        (fact.domain, &fact.subject)
    else {
        return false;
    };
    if *location != DescriptorLocation::whole(result.place) {
        return false;
    }
    let Some(owner) = module
        .structural_domain(domain)
        .and_then(|declared| declared.content_projection.as_ref())
    else {
        return false;
    };
    let projection = |term: &ContentTerm| match term {
        ContentTerm::Projection {
            projection,
            subject,
        } if *projection == owner.identity && subject.segments.is_empty() => {
            Some((subject.version, subject.root))
        }
        _ => None,
    };
    let is_result = |term: &ContentTerm| {
        projection(term).is_some_and(|(version, root)| {
            version == ContentPlaceVersion::Current && root == result.place
        })
    };
    let consumed_inputs = |term: &ContentTerm| {
        let terms = match term {
            ContentTerm::Separate(terms) => terms.as_slice(),
            single => std::slice::from_ref(single),
        };
        !terms.is_empty()
            && terms.iter().all(|term| {
                projection(term).is_some_and(|(version, root)| {
                    version == ContentPlaceVersion::Entry
                        && machine.structural_parameters.iter().any(|formal| {
                            formal.place == root
                                && formal.access == terminal_psi::StructuralAccess::Owned
                                && formal.qualifications.contains(&domain)
                        })
                })
            })
    };
    machine.ensures.iter().any(|clause| {
        let Proposition::ContentConservation(law) = &clause.proposition else {
            return false;
        };
        (is_result(law.left()) && consumed_inputs(law.right()))
            || (is_result(law.right()) && consumed_inputs(law.left()))
    })
}
