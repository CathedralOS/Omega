use crate::runtime_structural_path_tip;
use crate::substitution;
use crate::substitution::substitute_proposition_values;
use semantic_vocabulary::{Proposition, ScalarTerm, ValueId};
use std::collections::BTreeMap;

pub(crate) fn scalar_conjuncts(propositions: &[Proposition]) -> Vec<Proposition> {
    let mut pending = propositions.iter().rev().collect::<Vec<_>>();
    let mut result = Vec::new();
    while let Some(proposition) = pending.pop() {
        if let Proposition::Conjunction(children) = proposition {
            pending.extend(children.iter().rev());
        } else if proposition.visit_value_ids(|_| {}) {
            result.push(proposition.clone());
        }
    }
    result
}

pub fn instantiate_payload_scalar_guarantees(
    contract: &terminal_psi::MachineContract,
    bindings: &[(ValueId, ScalarTerm)],
) -> Vec<Proposition> {
    let substitutions = bindings.iter().cloned().collect::<BTreeMap<_, _>>();
    if substitutions.len() != bindings.len() {
        return Vec::new();
    }
    let guarantees = contract
        .ensures
        .iter()
        .map(|clause| clause.proposition.clone())
        .collect::<Vec<_>>();
    scalar_conjuncts(&guarantees)
        .into_iter()
        .filter_map(|proposition| {
            let mut bound = true;
            proposition.visit_value_ids(|value| bound &= substitutions.contains_key(&value));
            bound.then(|| substitute_proposition_values(&proposition, &substitutions))
        })
        .collect()
}

pub(crate) struct TerminalPostconditions {
    pub scalar: Vec<Proposition>,
    pub stored: Vec<(super::DescriptorLocation, ScalarTerm)>,
}

/// Per-machine sorted lookup of scalar value types, built once lazily per
/// `FlowAdapter` instead of collecting and linearly scanning all values on
/// every call operation.
pub(crate) struct MachineScalarValueTypes {
    /// Sorted by `ValueId`; `None` marks an ambiguous duplicate ID with
    /// differing scalar types.
    entries: Vec<(ValueId, Option<semantic_vocabulary::ScalarType>)>,
}

impl MachineScalarValueTypes {
    pub(crate) fn new(machine: &terminal_psi::TerminalMachine) -> Self {
        let mut raw: Vec<(ValueId, semantic_vocabulary::ScalarType)> = machine
            .parameters
            .iter()
            .chain(machine.blocks.iter().flat_map(|block| &block.parameters))
            .chain(
                machine
                    .operations()
                    .filter_map(|operation| operation.result.scalar_ref()),
            )
            .map(|value| (value.id, value.scalar_type))
            .collect();
        raw.sort_unstable_by_key(|(id, _)| *id);
        let mut entries: Vec<(ValueId, Option<semantic_vocabulary::ScalarType>)> =
            Vec::with_capacity(raw.len());
        for (id, ty) in raw {
            if let Some((last_id, last_ty)) = entries.last_mut()
                && *last_id == id
            {
                if *last_ty != Some(ty) {
                    *last_ty = None;
                }
            } else {
                entries.push((id, Some(ty)));
            }
        }
        Self { entries }
    }

    pub(crate) fn unique_type(&self, id: ValueId) -> Option<semantic_vocabulary::ScalarType> {
        let index = self
            .entries
            .binary_search_by_key(&id, |(entry_id, _)| *entry_id)
            .ok()?;
        self.entries[index].1
    }
}

pub(crate) fn terminal_postconditions(
    module: &terminal_psi::TerminalModule,
    machine: &terminal_psi::TerminalMachine,
    operation: &terminal_psi::Operation,
    scalar_expressions: &super::payload_predicates::TerminalScalarExpressions<'_>,
    value_types: &MachineScalarValueTypes,
    machine_slots: Option<&crate::module_analyses::MachineSlots>,
    nominal_calls: &[terminal_psi::generic_calls::NominalCallType],
) -> Option<TerminalPostconditions> {
    use terminal_psi::{OperationKind, OperationResult, StructuralAccess, TerminalMachineResult};
    let (callee, arguments, structural_arguments): (_, &[_], &[_]) = match &operation.kind {
        OperationKind::Call {
            callee, arguments, ..
        } => (*callee, arguments, &[]),
        OperationKind::CallUnit {
            callee,
            arguments,
            structural_arguments,
            ..
        }
        | OperationKind::CallStructuralScalar {
            callee,
            arguments,
            structural_arguments,
            ..
        }
        | OperationKind::CallStructuralWithScalarArguments {
            callee,
            arguments,
            structural_arguments,
            ..
        } => (*callee, arguments, structural_arguments),
        OperationKind::CallStructural {
            callee,
            structural_arguments,
            ..
        } => (*callee, &[], structural_arguments),
        _ => return None,
    };
    let callee = match machine_slots {
        Some(slots) => module.machines.get(slots.slot(callee)?)?,
        None => {
            let mut matching = module
                .machines
                .iter()
                .filter(|machine| machine.id == callee);
            let found = matching.next()?;
            if matching.next().is_some() {
                return None;
            }
            found
        }
    };
    if callee.contract.ensures.is_empty()
        || arguments.len() != callee.parameters.len()
        || structural_arguments.len() != callee.structural_parameters.len()
        || !callee.contract.erased_scalar_formals.is_empty()
        || !callee.contract.erased_proof_formals.is_empty()
    {
        return None;
    }
    let mut bindings = Vec::with_capacity(callee.parameters.len() + 1);
    for (formal, actual) in callee.parameters.iter().zip(arguments) {
        if value_types.unique_type(*actual) != Some(formal.scalar_type) {
            return None;
        }
        bindings.push((formal.id, scalar_expressions.expression(*actual)?));
    }
    use terminal_psi::generic_calls::CallTypePosition;
    let nominal_matches = |position, actual, expected| {
        nominal_calls
            .binary_search_by_key(
                &(
                    machine.id,
                    terminal_psi::CallSite::Operation(operation.id),
                    position,
                ),
                |row| row.key(),
            )
            .ok()
            .is_some_and(|index| {
                let row = &nominal_calls[index];
                row.actual == actual
                    && row.expected == expected
                    && crate::calls::nominal_call_type_matches(
                        module, machine, callee, arguments, row,
                    )
            })
    };
    let mut storage = Vec::new();
    for (ordinal, (formal, actual)) in callee
        .structural_parameters
        .iter()
        .zip(structural_arguments)
        .enumerate()
    {
        let root_type = machine.structural_place_type(actual.place)?;
        let selected = runtime_structural_path_tip(
            module.types.structural_types.iter(),
            root_type,
            &actual.path,
        );
        if actual.access != formal.access
            || (!selected.is_some_and(|selected| {
                selected.id == formal.structural_type
                    || nominal_matches(
                        CallTypePosition::Parameter(ordinal as u32),
                        selected.id,
                        formal.structural_type,
                    )
                    || crate::calls::const_array_argument_matches(
                        module,
                        machine,
                        callee,
                        arguments,
                        selected.id,
                        formal.structural_type,
                    )
            }) && crate::borrowed_primitive_projection_declaration(
                module.types.structural_types.iter(),
                root_type,
                &actual.path,
                Some(formal.structural_type),
            ) != Some(formal.structural_type))
        {
            return None;
        }
        if actual.access == StructuralAccess::Owned {
            continue;
        }
        if let Some(location) = crate::descriptors::descriptor_lifetimes::descriptor_location(
            &module.types.structural_types,
            actual.place,
            root_type,
            &actual.path,
            None,
        ) {
            storage.push((formal.place, formal.structural_type, location));
        }
    }
    match (&callee.result, &operation.result) {
        (TerminalMachineResult::Unit, OperationResult::Unit) => {}
        (TerminalMachineResult::Scalar(signature), OperationResult::Scalar(result))
            if signature.scalar_type == result.scalar_type && !arguments.contains(&result.id) =>
        {
            bindings.push((
                signature.id,
                ScalarTerm::value(result.id, result.scalar_type),
            ));
        }
        (TerminalMachineResult::Structural(signature), OperationResult::Structural(result))
            if (signature.structural_type == result.structural_type
                || nominal_matches(
                    CallTypePosition::Result,
                    result.structural_type,
                    signature.structural_type,
                ))
                && !structural_arguments
                    .iter()
                    .any(|actual| actual.place == result.place) =>
        {
            storage.push((
                signature.place,
                signature.structural_type,
                super::DescriptorLocation::whole(result.place),
            ));
        }
        _ => return None,
    }
    let substitutions = bindings.iter().cloned().collect::<BTreeMap<_, _>>();
    if substitutions.len() != bindings.len() {
        return None;
    }
    let mut postconditions = TerminalPostconditions {
        scalar: instantiate_payload_scalar_guarantees(&callee.contract, &bindings),
        stored: Vec::new(),
    };
    let mut pending = callee
        .contract
        .ensures
        .iter()
        .map(|clause| &clause.proposition)
        .collect::<Vec<_>>();
    while let Some(proposition) = pending.pop() {
        if let Proposition::Conjunction(children) = proposition {
            pending.extend(children);
            continue;
        }
        let finite = proof_admission::lower_integer_math_relation(proposition);
        let Proposition::Equal(left, right) = finite.as_ref().unwrap_or(proposition) else {
            continue;
        };
        for (subject, value) in [(left, right), (right, left)] {
            let (root, path) = match subject {
                ScalarTerm::IntegerField { root, path, .. }
                | ScalarTerm::BooleanField {
                    version: semantic_vocabulary::ContentPlaceVersion::Current,
                    root,
                    path,
                } => (*root, path),
                _ => continue,
            };
            if subject.scalar_type() != value.scalar_type() {
                continue;
            }
            let mut bound = true;
            let immutable = Proposition::Equal(value.clone(), value.clone())
                .visit_value_ids(|value| bound &= substitutions.contains_key(&value));
            if !immutable || !bound {
                continue;
            }
            let Some((_, carrier, destination)) =
                storage.iter().find(|(formal, _, _)| *formal == root)
            else {
                continue;
            };
            let Some(selected) =
                crate::descriptors::descriptor_lifetimes::canonical_descriptor_location(
                    &module.types.structural_types,
                    root,
                    *carrier,
                    path,
                )
            else {
                continue;
            };
            if super::payload_predicates::observation_type(
                &module.types.structural_types,
                *carrier,
                &selected.path,
            ) != Some(value.scalar_type())
            {
                continue;
            }
            let mut destination = destination.clone();
            destination.path.extend(selected.path);
            postconditions.stored.push((
                destination,
                substitution::substitute_scalar_term_values(value, &substitutions),
            ));
        }
    }
    Some(postconditions)
}

pub fn case_payload_scalar_types(
    types: &[terminal_psi::StructuralTypeDeclaration],
    root: semantic_vocabulary::StructuralTypeId,
    path: &[terminal_psi::StructuralPathSegment],
    case: semantic_vocabulary::StructuralCaseId,
    fields: &[semantic_vocabulary::StructuralFieldId],
) -> Result<Vec<semantic_vocabulary::ScalarType>, &'static str> {
    case_payload_scalar_types_in(types.iter(), root, path, case, fields)
}

pub(crate) fn case_payload_scalar_types_in<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    root: semantic_vocabulary::StructuralTypeId,
    path: &[terminal_psi::StructuralPathSegment],
    case: semantic_vocabulary::StructuralCaseId,
    fields: &[semantic_vocabulary::StructuralFieldId],
) -> Result<Vec<semantic_vocabulary::ScalarType>, &'static str> {
    let carrier = runtime_structural_path_tip(types.clone(), root, path)
        .ok_or("the dispatch subject has no type at its selected path")?;
    let cases = carrier
        .shape
        .sum_cases()
        .ok_or("the dispatch subject is not a sum")?;
    terminal_psi::find_structural_case(cases, case)
        .ok_or("the selected case does not belong to the dispatch subject's sum")?;
    let mut selected = path.to_vec();
    selected.push(terminal_psi::StructuralPathSegment::Case(case));
    fields
        .iter()
        .map(|field| {
            let declaration =
                crate::projected_field_declaration(types.clone(), root, &selected, *field)
                    .ok_or("the selected case does not declare this payload field")?;
            if declaration.relevance.is_erased() {
                return Err("the selected case passes an erased field as a scalar");
            }
            declaration
                .field_type
                .scalar_type()
                .ok_or("the selected case passes a non-scalar field as a scalar")
        })
        .collect()
}
