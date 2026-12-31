// Binds required input memberships and termination premises to actual call arguments (including bounded fixed-array runtime-index expansion) and checks input contract refinement.

use super::*;
use terminal_psi::{
    BoundaryMachineDeclaration, BoundaryParameterKind, MachineContract, StructuralArgument,
};

#[derive(Clone, Copy)]
pub(super) struct Arguments<'a> {
    pub machine: &'a TerminalMachine,
    pub values: &'a [ValueId], // Actual scalar arguments in formal order.
    pub places: &'a [StructuralArgument], // Actual structural arguments in formal order.
}

pub(super) fn of_boundary(
    module: &TerminalModule,
    type_index: &StructuralTypeIndex<'_>,
    declaration: &BoundaryMachineDeclaration,
    arguments: Option<Arguments<'_>>,
) -> Judged<Vec<Fact>> {
    if declaration.membership_requires.is_empty() {
        return Ok(Vec::new());
    }
    let scalar = declaration.scalar_contract_parameters().ok_or_else(|| {
        unavailable(
            None,
            "boundary input membership has no complete scalar parameter list",
        )
    })?;
    bind(
        module,
        type_index,
        &scalar,
        &declaration.structural_parameters,
        &declaration.membership_requires,
        arguments,
    )
}

pub(super) fn of_contract(
    module: &TerminalModule,
    type_index: &StructuralTypeIndex<'_>,
    declaration: &MachineContract,
    arguments: Option<Arguments<'_>>,
) -> Judged<Vec<Fact>> {
    bind(
        module,
        type_index,
        &declaration.parameters,
        &declaration.structural_parameters,
        &declaration.membership_requires,
        arguments,
    )
}

fn bind(
    module: &TerminalModule,
    type_index: &StructuralTypeIndex<'_>,
    values: &[ValueDeclaration],
    places: &[StructuralParameterDeclaration],
    rows: &[RuntimeDomainMembership],
    arguments: Option<Arguments<'_>>,
) -> Judged<Vec<Fact>> {
    if rows.is_empty() {
        return Ok(Vec::new());
    }
    let machine = arguments.map(|args| args.machine.id);
    validate_roster(machine, rows)?;
    let mut facts = Vec::with_capacity(rows.len());
    let invalid = || {
        unavailable(
            machine,
            "input membership must name its exact supplied formal",
        )
    };
    for row in rows {
        // A reference a runtime selector picks from a fixed array, such as
        // `values[index]`, may be any element: the call requires the
        // membership of every element the selector can choose.
        if let Some(args) = arguments
            && let Some((index, split, length)) =
                selected_alternative_span(type_index, places, row, args)
        {
            if args.values.len() != values.len() || args.places.len() != places.len() {
                return Err(invalid());
            }
            let formal = &places[index];
            let argument = &args.places[index];
            let carrier = args
                .machine
                .structural_place_type(argument.place)
                .ok_or_else(invalid)?;
            let mut path = argument.path.clone();
            facts.reserve((length as usize).saturating_sub(1));
            for position in 0..length {
                path[split] = terminal_psi::StructuralPathSegment::FixedIndex(position);
                let location = type_index
                    .descriptor_location(argument.place, carrier, &path, None)
                    .ok_or_else(invalid)?;
                let binding = SubjectBinding::Structural {
                    formal: formal.place,
                    carrier: formal.structural_type,
                    actual: location,
                };
                facts.push(binding.membership(module, type_index, machine, row)?);
            }
            continue;
        }
        let (_, _, binding) = formal_binding(type_index, values, places, row, arguments)?;
        facts.push(binding.membership(module, type_index, machine, row)?);
    }
    Ok(facts)
}

/// Identifies the formal index, runtime-index path position, and fixed-array
/// length for a runtime-selected argument, so callers can substitute each
/// `FixedIndex(0..length)` in place without cloning the full argument list.
fn selected_alternative_span(
    type_index: &StructuralTypeIndex<'_>,
    formals: &[StructuralParameterDeclaration],
    row: &RuntimeDomainMembership,
    arguments: Arguments<'_>,
) -> Option<(usize, usize, u64)> {
    // A selected element adds one alternative per array element; large
    // arrays stay refused rather than multiplying every requirement.
    const MAX_SELECTED_ALTERNATIVES: u64 = 64;
    let RuntimeDomainMembership::Structural { root, .. } = row else {
        return None;
    };
    let mut matching = formals
        .iter()
        .enumerate()
        .filter(|(_, formal)| formal.place == *root);
    let (index, _) = matching.next()?;
    if matching.next().is_some() {
        return None;
    }
    let argument = arguments.places.get(index)?;
    let split = argument.path.iter().position(|step| {
        matches!(
            step,
            terminal_psi::StructuralPathSegment::RuntimeIndex { .. }
        )
    })?;
    let carrier = arguments.machine.structural_place_type(argument.place)?;
    let array = crate::qualification_path_carrier(type_index, carrier, &argument.path[..split])?;
    let terminal_psi::StructuralTypeShape::FixedArray {
        length: terminal_psi::ArrayExtent::Literal(length),
        ..
    } = type_index.find(array)?.shape
    else {
        return None;
    };
    if length == 0 || length > MAX_SELECTED_ALTERNATIVES {
        return None;
    }
    Some((index, split, length))
}

/// The progress premises a call's callee publishes, bound to its actual
/// arguments. A caller that promises termination must cover each one.
pub(super) fn premises_of_contract(
    module: &TerminalModule,
    type_index: &StructuralTypeIndex<'_>,
    declaration: &MachineContract,
    arguments: Option<Arguments<'_>>,
) -> Judged<Vec<Fact>> {
    bind(
        module,
        type_index,
        &declaration.parameters,
        &declaration.structural_parameters,
        &declaration.termination_premises,
        arguments,
    )
}

pub(super) fn formal_binding(
    type_index: &StructuralTypeIndex<'_>,
    values: &[ValueDeclaration],
    places: &[StructuralParameterDeclaration],
    row: &RuntimeDomainMembership,
    arguments: Option<Arguments<'_>>,
) -> Judged<(BoundaryParameterKind, usize, SubjectBinding)> {
    let machine = arguments.map(|args| args.machine.id);
    let invalid = || {
        unavailable(
            machine,
            "input membership must name its exact supplied formal",
        )
    };
    if arguments
        .is_some_and(|args| args.values.len() != values.len() || args.places.len() != places.len())
    {
        return Err(invalid());
    }
    match row {
        RuntimeDomainMembership::Scalar {
            subject: ScalarTerm::Value { id, .. },
            ..
        } => {
            let mut matching = values
                .iter()
                .enumerate()
                .filter(|(_, formal)| formal.id == *id);
            let (index, formal) = matching.next().ok_or_else(invalid)?;
            if matching.next().is_some() {
                return Err(invalid());
            }
            Ok((
                BoundaryParameterKind::Scalar,
                index,
                SubjectBinding::Scalar {
                    formal: *id,
                    carrier: formal.scalar_type,
                    actual: arguments.map_or(*id, |args| args.values[index]),
                },
            ))
        }
        RuntimeDomainMembership::Structural { root, .. }
        | RuntimeDomainMembership::Scalar {
            subject:
                ScalarTerm::IntegerField { root, .. }
                | ScalarTerm::BooleanField { root, .. }
                | ScalarTerm::IeeeFloatField { root, .. },
            ..
        } => {
            let mut matching = places
                .iter()
                .enumerate()
                .filter(|(_, formal)| formal.place == *root);
            let (index, formal) = matching.next().ok_or_else(invalid)?;
            if matching.next().is_some() {
                return Err(invalid());
            }
            let location = match arguments {
                None => DescriptorLocation::whole(*root),
                Some(args) => {
                    let argument = &args.places[index];
                    let carrier = args
                        .machine
                        .structural_place_type(argument.place)
                        .ok_or_else(invalid)?;
                    type_index
                        .descriptor_location(argument.place, carrier, &argument.path, None)
                        .ok_or_else(invalid)?
                }
            };
            Ok((
                BoundaryParameterKind::Structural,
                index,
                SubjectBinding::Structural {
                    formal: *root,
                    carrier: formal.structural_type,
                    actual: location,
                },
            ))
        }
        _ => Err(invalid()),
    }
}

pub(super) fn validate_header(
    module: &TerminalModule,
    type_index: &StructuralTypeIndex<'_>,
    values: &[ValueDeclaration],
    places: &[StructuralParameterDeclaration],
    rows: &[RuntimeDomainMembership],
    requires: &[semantic_vocabulary::Proposition],
) -> Judged<()> {
    validate_roster(None, rows)?;
    for row in rows {
        let (_, _, binding) = formal_binding(type_index, values, places, row, None)?;
        let _ = binding.membership(module, type_index, None, row)?;
        validate_predicates(
            module,
            None,
            &binding,
            std::slice::from_ref(row),
            requires.iter(),
        )?;
    }
    Ok(())
}

pub(super) fn validate_contract(
    module: &TerminalModule,
    type_index: &StructuralTypeIndex<'_>,
    contract: &MachineContract,
) -> Judged<()> {
    validate_header(
        module,
        type_index,
        &contract.parameters,
        &contract.structural_parameters,
        &contract.membership_requires,
        &contract.requires,
    )
}

/// A caller that meets the published input contract also meets the selected
/// body's preconditions. Rebase each requested witness onto the public
/// signature's *same argument*, independently of machine-local IDs.
pub(crate) fn refinement(
    module: &TerminalModule,
    required: crate::calls::callable_refinement::CallableContractView<'_>,
    selected: crate::calls::callable_refinement::CallableContractView<'_>,
) -> Result<(), &'static str> {
    if selected.proof.membership_requires.is_empty() {
        return Ok(());
    }
    let type_index = StructuralTypeIndex::new(&module.types.structural_types);
    entails(
        module,
        &type_index,
        Formals {
            values: required.scalar_parameters,
            places: required.structural_parameters,
            rows: &required.proof.membership_requires,
            scalar_domains: &[],
        },
        Formals {
            values: selected.scalar_parameters,
            places: selected.structural_parameters,
            rows: &selected.proof.membership_requires,
            scalar_domains: &[],
        },
    )
}

pub(super) struct Formals<'a> {
    pub values: &'a [ValueDeclaration],
    pub places: &'a [StructuralParameterDeclaration],
    pub rows: &'a [RuntimeDomainMembership],
    pub scalar_domains: &'a [terminal_psi::ScalarDomainRequirement], // Extra boundary-level scalar domain requirements, indexed by scalar parameter ordinal.
}

impl<'a> From<&'a MachineContract> for Formals<'a> {
    fn from(contract: &'a MachineContract) -> Self {
        Self {
            values: &contract.parameters,
            places: &contract.structural_parameters,
            rows: &contract.membership_requires,
            scalar_domains: &[],
        }
    }
}

pub(super) fn entails(
    module: &TerminalModule,
    type_index: &StructuralTypeIndex<'_>,
    required: Formals<'_>,
    selected: Formals<'_>,
) -> Result<(), &'static str> {
    if selected.rows.is_empty() {
        return Ok(());
    }
    let mut provided = Facts::default();
    let exact = bind(
        module,
        type_index,
        required.values,
        required.places,
        required.rows,
        None,
    )
    .map_err(|error| error.detail)?;
    let scalar = scalar_declarations(module, required.values).map_err(|error| error.detail)?;
    for fact in exact.into_iter().chain(scalar) {
        provided.insert(fact, Some(DependencySet::new()));
    }
    for row in required.scalar_domains {
        let value = required
            .values
            .get(row.argument_index as usize)
            .ok_or("declared domain lies outside the public scalar parameters")?;
        provided.insert(
            Fact {
                subject: Subject::Value(value.id),
                domain: Domain::Scalar(row.domain),
            },
            Some(DependencySet::new()),
        );
    }
    for formal in required.places {
        let facts = structural_declaration(
            type_index,
            None,
            formal.place,
            formal.structural_type,
            &formal.qualifications,
            &formal.projected_qualifications,
        )
        .map_err(|error| error.detail)?;
        for fact in facts {
            provided.insert(fact, Some(DependencySet::new()));
        }
    }
    for row in selected.rows {
        let (_, index, mut binding) =
            formal_binding(type_index, selected.values, selected.places, row, None)
                .map_err(|error| error.detail)?;
        match &mut binding {
            SubjectBinding::Scalar { actual, .. } => {
                *actual = required
                    .values
                    .get(index)
                    .ok_or("input refinement lost its scalar argument")?
                    .id;
            }
            SubjectBinding::Structural { actual, .. } => {
                *actual = DescriptorLocation::whole(
                    required
                        .places
                        .get(index)
                        .ok_or("input refinement lost its structural argument")?
                        .place,
                );
            }
            SubjectBinding::Unit => return Err("input refinement names the unit result"),
        }
        let query = binding
            .membership(module, type_index, None, row)
            .map_err(|error| error.detail)?;
        if provided.proves(module, &query) {
            continue;
        }
        let supplied_by_type = match (query.domain, &query.subject) {
            (Domain::Scalar(_), Subject::Storage { location, .. })
                if !query.has_case_projection() =>
            {
                required
                    .places
                    .get(index)
                    .and_then(|promised| {
                        declared_scalar_domains(
                            module,
                            type_index,
                            promised.structural_type,
                            location,
                        )
                    })
                    .is_some_and(|domains| {
                        domains.iter().any(|&domain| {
                            domain_supplies(module, Domain::Scalar(domain), query.domain)
                        })
                    })
            }
            _ => false,
        };
        if !supplied_by_type {
            return Err(
                "selected callable requires a routed input membership absent from its public contract",
            );
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{
        PlaceId, ScalarDomainId, ScalarQualificationSetId, ScalarType, StructuralDomainId,
        StructuralTypeId, ValueId,
    };
    use terminal_psi::{StructuralAccess, StructuralMultiplicity};

    #[test]
    fn formal_binding_rejects_duplicate_scalar_and_structural_formals() {
        let type_index = StructuralTypeIndex::new(&[]);
        let val_id = ValueId::new(1).unwrap();
        let place_id = PlaceId::new(2).unwrap();
        let scalar_row = RuntimeDomainMembership::Scalar {
            subject: ScalarTerm::Value {
                id: val_id,
                scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            },
            domain: ScalarDomainId::new(1).unwrap(),
        };
        let structural_row = RuntimeDomainMembership::Structural {
            version: ContentPlaceVersion::Current,
            root: place_id,
            path: Vec::new(),
            domain: StructuralDomainId::new(1).unwrap(),
        };

        let scalar_formal = ValueDeclaration {
            id: val_id,
            scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            qualifications: ScalarQualificationSetId::ZERO,
            secrecy: Default::default(),
        };
        let structural_formal = StructuralParameterDeclaration {
            position: 0,
            place: place_id,
            structural_type: StructuralTypeId::new(1).unwrap(),
            access: StructuralAccess::SharedBorrow,
            multiplicity: StructuralMultiplicity::Unrestricted,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
        };

        // Unique formals succeed.
        assert!(
            formal_binding(
                &type_index,
                std::slice::from_ref(&scalar_formal),
                &[],
                &scalar_row,
                None,
            )
            .is_ok()
        );
        assert!(
            formal_binding(
                &type_index,
                &[],
                std::slice::from_ref(&structural_formal),
                &structural_row,
                None,
            )
            .is_ok()
        );

        // Duplicate scalar ValueId or duplicate structural PlaceId fails closed.
        assert!(
            formal_binding(
                &type_index,
                &[scalar_formal, scalar_formal],
                &[],
                &scalar_row,
                None,
            )
            .is_err()
        );
        let mut second_structural = structural_formal.clone();
        second_structural.position = 1;
        assert!(
            formal_binding(
                &type_index,
                &[],
                &[structural_formal, second_structural],
                &structural_row,
                None,
            )
            .is_err()
        );
    }
}
