use semantic_vocabulary::{Proposition, ScalarDomainId, ScalarQualificationSetId, ValueId};
use terminal_psi::{ScalarReturnSite, TerminalMachine, TerminalModule};

use super::bodies::retains_conjunct;
use super::*;

pub(super) fn validate_predicate_binding<'a>(
    module: &TerminalModule,
    value: &ValueDeclaration,
    clauses: impl Iterator<Item = &'a Proposition> + Clone,
) -> Result<(), ScalarQualificationError> {
    for id in qualification_domains(module, value.qualifications).ok_or(
        ScalarQualificationError::MalformedStructuralFoundation(
            "scalar signature names an absent qualification set",
        ),
    )? {
        let domain = scalar_domain(module, *id)
            .filter(|domain| domain.carrier == value.scalar_type)
            .ok_or(ScalarQualificationError::MalformedStructuralFoundation(
                "scalar signature lost its same-carrier domain",
            ))?;
        if let Some(predicate) = &domain.predicate {
            let expected = predicate
                .proposition
                .clone()
                .remapped_value_ids(|_| value.id)
                .map_err(ScalarQualificationError::MalformedStructuralFoundation)?;
            if !retains_predicate(&expected, clauses.clone()) {
                return malformed("scalar signature lost its declared domain predicate");
            }
        }
    }
    Ok(())
}

/// The conjuncts a sum's clause owes of a value in `case`, when the clause is
/// the reader's case-guarded form: `(self in C && owed...) || self in D || ...`
/// with one membership test for each other case, or the conjunction alone
/// for a sum with one case. Any other clause owes nothing conditionally.
pub(super) fn case_guarded<'a>(
    clause: &'a Proposition,
    root: semantic_vocabulary::PlaceId,
    case: semantic_vocabulary::StructuralCaseId,
    case_count: usize,
) -> Option<&'a [Proposition]> {
    let membership = |proposition: &Proposition| match proposition {
        Proposition::StructuralCaseMembership { subject, case }
            if *subject == semantic_vocabulary::StructuralCaseSubject::new(root, Vec::new()) =>
        {
            Some(*case)
        }
        _ => None,
    };
    let guarded = |proposition: &'a Proposition| -> Option<&'a [Proposition]> {
        match proposition {
            Proposition::Conjunction(owed)
                if owed
                    .iter()
                    .any(|conjunct| membership(conjunct) == Some(case)) =>
            {
                Some(owed.as_slice())
            }
            _ => None,
        }
    };
    match clause {
        Proposition::Disjunction(disjuncts) if disjuncts.len() == case_count => {
            let mut owed = None;
            for disjunct in disjuncts {
                match (guarded(disjunct), membership(disjunct)) {
                    (Some(conjuncts), _) if owed.is_none() => owed = Some(conjuncts),
                    (None, Some(other)) if other != case => {}
                    _ => return None,
                }
            }
            owed
        }
        Proposition::Conjunction(_) if case_count == 1 => guarded(clause),
        _ => None,
    }
}

pub(crate) fn retains_predicate<'a>(
    expected: &Proposition,
    clauses: impl Iterator<Item = &'a Proposition> + Clone,
) -> bool {
    match expected {
        Proposition::Truth => true,
        Proposition::Conjunction(children) => children
            .iter()
            .all(|child| retains_predicate(child, clauses.clone())),
        _ => clauses
            .into_iter()
            .any(|clause| retains_conjunct(clause, expected)),
    }
}

pub(super) fn validate_arguments(
    module: &TerminalModule,
    values: &ScalarValues<'_>,
    inputs: terminal_psi::ModuleInvocationInputs<'_, terminal_psi::TargetMachineCallable>,
) -> Result<(), ScalarQualificationError> {
    match inputs.callee {
        terminal_psi::TargetMachineCallable::Machine(callee) => {
            let contract = module
                .invocation_machine_contract(callee, inputs.required_contract)
                .ok_or(ScalarQualificationError::MalformedStructuralFoundation(
                    "scalar call lost its exact declared contract",
                ))?;
            if inputs.arguments.len() != contract.parameters.len() {
                return malformed("scalar call has a different declared argument count");
            }
            for (actual, formal) in inputs.arguments.iter().zip(&contract.parameters) {
                if !same_type(values.get(*actual)?, formal) {
                    return malformed(
                        "scalar call argument does not preserve its complete declared type",
                    );
                }
            }
        }
        terminal_psi::TargetMachineCallable::Boundary(boundary) => {
            let boundary = module.boundary_machine(boundary).ok_or(
                ScalarQualificationError::MalformedStructuralFoundation(
                    "scalar call lost its boundary declaration",
                ),
            )?;
            if inputs.required_contract.is_some()
                || inputs.arguments.len() != boundary.scalar_parameters.len()
            {
                return malformed("boundary scalar call has another declared argument roster");
            }
            for (index, (actual, carrier)) in inputs
                .arguments
                .iter()
                .zip(&boundary.scalar_parameters)
                .enumerate()
            {
                let actual = values.get(*actual)?;
                let mut required: Vec<_> = boundary
                    .scalar_domain_requirements
                    .iter()
                    .filter(|row| row.argument_index as usize == index)
                    .map(|row| row.domain)
                    .collect();
                if required.len() > 1 && !required.is_sorted() {
                    required.sort_unstable();
                }
                if actual.scalar_type != *carrier
                    || actual.secrecy != boundary.scalar_parameter_secrecy(index)
                    || qualification_domains(module, actual.qualifications)
                        != Some(required.as_slice())
                {
                    return malformed(
                        "boundary scalar argument does not preserve its complete declared type",
                    );
                }
            }
        }
    }
    Ok(())
}

/// The declared domain set of one scalar field, empty for an unqualified field.
pub fn field_qualifications(
    module: &TerminalModule,
    field: semantic_vocabulary::StructuralFieldId,
) -> ScalarQualificationSetId {
    let fields = &module.types.scalar_qualifications.fields;
    sorted_index_by_u64_id(fields, field.get(), |row| row.field.get())
        .map(|index| &fields[index])
        .map_or(ScalarQualificationSetId::ZERO, |row| {
            row.value_type.qualifications
        })
}

/// The declared secrecy of one scalar field, defaulting to public when absent.
pub fn field_secrecy(
    module: &TerminalModule,
    field: semantic_vocabulary::StructuralFieldId,
) -> semantic_vocabulary::ScalarSecrecy {
    let fields = &module.types.scalar_qualifications.fields;
    sorted_index_by_u64_id(fields, field.get(), |row| row.field.get())
        .map(|index| &fields[index])
        .map_or(semantic_vocabulary::ScalarSecrecy::Public, |row| {
            row.value_type.secrecy
        })
}

/// The whole-value scalar qualification set retained on an addressable primitive.
pub fn primitive_qualifications(
    module: &TerminalModule,
    type_id: semantic_vocabulary::StructuralTypeId,
) -> ScalarQualificationSetId {
    let primitives = &module.types.scalar_qualifications.primitives;
    sorted_index_by_u64_id(primitives, type_id.get(), |row| row.structural_type.get())
        .map(|index| &primitives[index])
        .map_or(ScalarQualificationSetId::ZERO, |row| {
            row.value_type.qualifications
        })
}

/// The declared secrecy of an addressable primitive scalar storage type, defaulting to public.
pub fn primitive_secrecy(
    module: &TerminalModule,
    type_id: semantic_vocabulary::StructuralTypeId,
) -> semantic_vocabulary::ScalarSecrecy {
    let primitives = &module.types.scalar_qualifications.primitives;
    sorted_index_by_u64_id(primitives, type_id.get(), |row| row.structural_type.get())
        .map(|index| &primitives[index])
        .map_or(semantic_vocabulary::ScalarSecrecy::Public, |row| {
            row.value_type.secrecy
        })
}

pub(super) fn checked_introduction(
    module: &TerminalModule,
    machine: semantic_vocabulary::MachineId,
    edge: EdgeId,
    source: &ValueDeclaration,
    destination: &ValueDeclaration,
    site: ScalarReturnSite,
) -> Result<bool, ScalarQualificationError> {
    let members = |set| {
        qualification_domains(module, set).ok_or(
            ScalarQualificationError::MalformedStructuralFoundation(
                "scalar introduction has an absent qualification set",
            ),
        )
    };
    let before = members(source.qualifications)?;
    let after = members(destination.qualifications)?;
    let returns = &module.types.scalar_qualifications.returns;
    Ok(source.scalar_type == destination.scalar_type
        && source.secrecy == destination.secrecy
        && before.len() < after.len()
        && before
            .iter()
            .all(|domain| after.binary_search(domain).is_ok())
        && after
            .iter()
            .filter(|domain| before.binary_search(domain).is_err())
            .all(|domain| {
                returns
                    .binary_search_by_key(&(machine, edge, *domain), |row| {
                        (row.machine, row.edge, row.domain)
                    })
                    .ok()
                    .is_some_and(|row_index| {
                        let row = &returns[row_index];
                        row.source == source.id
                            && row.result == destination.id
                            && row.site == site
                            && !row.origins.is_empty()
                    })
            }))
}

pub(super) fn map_structural_to_scalar_domains(
    module: &TerminalModule,
    carrier_type: semantic_vocabulary::StructuralTypeId,
    carrier: semantic_vocabulary::ScalarType,
    structural: &[semantic_vocabulary::StructuralDomainId],
) -> Result<Vec<ScalarDomainId>, ScalarQualificationError> {
    let mut mapped = Vec::with_capacity(structural.len());
    for id in structural {
        let domain = module
            .structural_domain(*id)
            .filter(|row| row.carrier == carrier_type)
            .ok_or(ScalarQualificationError::MalformedStructuralFoundation(
                "primitive storage domain lost its structural declaration",
            ))?;
        let mut scalar = module
            .types
            .scalar_qualifications
            .domains
            .iter()
            .filter(|row| row.carrier == carrier && row.semantic_domain == domain.semantic_domain);
        let found =
            scalar
                .next()
                .ok_or(ScalarQualificationError::MalformedStructuralFoundation(
                    "primitive storage domain has no matching scalar domain declaration",
                ))?;
        if scalar.next().is_some() {
            return malformed("primitive storage domain matches multiple scalar domains");
        }
        mapped.push(found.id);
    }
    if mapped.len() > 1 && !mapped.windows(2).all(|pair| pair[0] < pair[1]) {
        if !mapped.is_sorted() {
            mapped.sort_unstable();
        }
        mapped.dedup();
    }
    Ok(mapped)
}

pub(super) fn primitive_result_domains(
    module: &TerminalModule,
    result: &terminal_psi::StructuralOperationResult,
) -> Result<Vec<ScalarDomainId>, ScalarQualificationError> {
    let set = primitive_qualifications(module, result.structural_type);
    if !set.is_empty() {
        if !result.qualifications.is_empty() {
            return malformed(
                "primitive local mixes catalog and structural qualification declarations",
            );
        }
        return Ok(qualification_domains(module, set)
            .ok_or(ScalarQualificationError::MalformedStructuralFoundation(
                "primitive storage names an absent qualification set",
            ))?
            .to_vec());
    }
    if result.qualifications.is_empty() {
        return Ok(Vec::new());
    }
    let Some(terminal_psi::StructuralTypeShape::PrimitiveScalar(carrier)) = module
        .structural_type(result.structural_type)
        .map(|row| &row.shape)
    else {
        return malformed("primitive local does not select a primitive carrier");
    };
    map_structural_to_scalar_domains(
        module,
        result.structural_type,
        *carrier,
        &result.qualifications,
    )
}

/// The projection common to every primitive leaf of a fixed array. Its shape
/// depends on the nesting of the array, so a symbolic extent needs no value.
pub fn scalar_array_leaf_projection(
    module: &TerminalModule,
    mut carrier: semantic_vocabulary::StructuralTypeId,
) -> Option<(
    semantic_vocabulary::StructuralTypeId,
    Vec<terminal_psi::StructuralPathSegment>,
)> {
    let mut path = Vec::new();
    for _ in 0..module.types.structural_types.len() {
        match module.structural_type(carrier)?.shape {
            terminal_psi::StructuralTypeShape::FixedArray { element, .. } => {
                path.push(terminal_psi::StructuralPathSegment::AllElements);
                carrier = element;
            }
            terminal_psi::StructuralTypeShape::PrimitiveScalar(_) if !path.is_empty() => {
                return Some((carrier, path));
            }
            _ => return None,
        }
    }
    None
}

pub(super) fn scalar_array_leaf_domains(
    module: &TerminalModule,
    result: &terminal_psi::StructuralOperationResult,
    leaf: &terminal_psi::StructuralTypeDeclaration,
) -> Result<Vec<ScalarDomainId>, ScalarQualificationError> {
    let (_, path) = scalar_array_leaf_projection(module, result.structural_type).ok_or(
        ScalarQualificationError::MalformedStructuralFoundation(
            "scalar array has no primitive leaf",
        ),
    )?;
    let (selected, _) = terminal_psi::StructuralPathQualification::select(
        &result.qualifications,
        &result.projected_qualifications,
        &path,
    );
    let set = primitive_qualifications(module, leaf.id);
    if !set.is_empty() {
        if !selected.is_empty() {
            return malformed(
                "scalar array mixes catalog and structural qualification declarations",
            );
        }
        return Ok(qualification_domains(module, set)
            .ok_or(ScalarQualificationError::MalformedStructuralFoundation(
                "primitive storage names an absent qualification set",
            ))?
            .to_vec());
    }
    if selected.is_empty() {
        return Ok(Vec::new());
    }
    let terminal_psi::StructuralTypeShape::PrimitiveScalar(carrier) = leaf.shape else {
        return malformed("scalar array leaf does not select a primitive carrier");
    };
    map_structural_to_scalar_domains(module, leaf.id, carrier, &selected)
}

pub(super) fn declared_place_memberships(
    machine: &TerminalMachine,
    place: semantic_vocabulary::PlaceId,
) -> Option<(
    semantic_vocabulary::StructuralTypeId,
    &[semantic_vocabulary::StructuralDomainId],
    &[terminal_psi::StructuralPathQualification],
)> {
    if let Some(parameter) = machine.structural_parameter(place) {
        return Some((
            parameter.structural_type,
            parameter.qualifications.as_slice(),
            parameter.projected_qualifications.as_slice(),
        ));
    }
    machine
        .operations()
        .filter_map(|operation| operation.result.structural())
        .find(|result| result.place == place)
        .map(|result| {
            (
                result.structural_type,
                result.qualifications.as_slice(),
                result.projected_qualifications.as_slice(),
            )
        })
}

pub(super) fn storage_qualification_domains(
    module: &TerminalModule,
    types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    machine: &TerminalMachine,
    place: semantic_vocabulary::PlaceId,
    path: &[terminal_psi::StructuralPathSegment],
) -> Result<Vec<ScalarDomainId>, ScalarQualificationError> {
    let (root, whole, projected) = declared_place_memberships(machine, place).ok_or(
        ScalarQualificationError::MalformedStructuralFoundation(
            "scalar storage has no declared root",
        ),
    )?;
    if let Some(field) = crate::runtime_structural_field(types, root, path) {
        return Ok(
            qualification_domains(module, field_qualifications(module, field.id))
                .ok_or(ScalarQualificationError::MalformedStructuralFoundation(
                    "scalar field names an absent qualification set",
                ))?
                .to_vec(),
        );
    }
    let tip = crate::runtime_structural_path_tip(types, root, path).ok_or(
        ScalarQualificationError::MalformedStructuralFoundation(
            "scalar storage path has no declared carrier",
        ),
    )?;
    let terminal_psi::StructuralTypeShape::PrimitiveScalar(carrier) = tip.shape else {
        return malformed("scalar storage path does not select a primitive carrier");
    };
    let catalog = primitive_qualifications(module, tip.id);
    if !catalog.is_empty() {
        return Ok(qualification_domains(module, catalog)
            .ok_or(ScalarQualificationError::MalformedStructuralFoundation(
                "primitive storage names an absent qualification set",
            ))?
            .to_vec());
    }
    if (path.is_empty() && whole.is_empty()) || (!path.is_empty() && projected.is_empty()) {
        return Ok(Vec::new());
    }
    let (selected, _) = terminal_psi::StructuralPathQualification::select(whole, projected, path);
    if selected.is_empty() {
        return Ok(Vec::new());
    }
    map_structural_to_scalar_domains(module, tip.id, carrier, &selected)
}

/// Whether every domain in `set`'s closure holds of zero, which every
/// atomic cell starts at.
pub(super) fn atomic_resident_admits_zero(
    module: &TerminalModule,
    set: ScalarQualificationSetId,
) -> Result<bool, ScalarQualificationError> {
    let all = &module.types.scalar_qualifications.domains;
    for id in qualification_domains(module, set).ok_or(
        ScalarQualificationError::MalformedStructuralFoundation(
            "atomic resident names an absent qualification set",
        ),
    )? {
        let closure = scalar_domain(module, *id)
            .and_then(|domain| domain.required_domain_closure(all))
            .ok_or(ScalarQualificationError::MalformedStructuralFoundation(
                "atomic resident names an absent domain",
            ))?;
        if !closure
            .iter()
            .all(|domain| crate::scalar_domain_admits_zero(domain))
        {
            return Ok(false);
        }
    }
    Ok(true)
}

/// The complete resident type of the atomic cell at `place`/`path`: an
/// atomic field's qualification row, or a standalone cell's primitive row.
pub(super) fn atomic_resident_domains(
    module: &TerminalModule,
    types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    machine: &TerminalMachine,
    place: semantic_vocabulary::PlaceId,
    path: &[terminal_psi::StructuralPathSegment],
) -> Result<Vec<ScalarDomainId>, ScalarQualificationError> {
    let root = machine.structural_place_type(place).ok_or(
        ScalarQualificationError::MalformedStructuralFoundation(
            "atomic location has no declared root",
        ),
    )?;
    let set = if let Some(field) = crate::runtime_structural_field(types, root, path) {
        field_qualifications(module, field.id)
    } else {
        let tip = crate::runtime_structural_path_tip(types, root, path).ok_or(
            ScalarQualificationError::MalformedStructuralFoundation(
                "atomic location has no declared cell",
            ),
        )?;
        primitive_qualifications(module, tip.id)
    };
    Ok(qualification_domains(module, set)
        .ok_or(ScalarQualificationError::MalformedStructuralFoundation(
            "atomic resident names an absent qualification set",
        ))?
        .to_vec())
}

/// An atomic cell holds only its resident type (concurrency.md, "Atomic
/// operations"). Every value an event installs or compares and every
/// resident it observes has that exact type; a read-modify-write operand is
/// a bare carrier. A read-modify-write installs `prior op operand`, which no
/// value names, so a cell whose domains carry predicates or routes requires
/// that value computed from the observed prior and established into the
/// resident's domains, which is how its membership is proved for every
/// prior the cell can hold.
pub(super) fn validate_atomic_resident(
    module: &TerminalModule,
    types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    machine: &TerminalMachine,
    declared: &ScalarValues<'_>,
    operation: &terminal_psi::Operation,
    place: semantic_vocabulary::PlaceId,
    path: &[terminal_psi::StructuralPathSegment],
    event: &terminal_psi::AtomicAccessEvent,
) -> Result<(), ScalarQualificationError> {
    use terminal_psi::{AtomicAccessEvent, AtomicReadModifyWrite as Update, OperationKind};
    let resident = atomic_resident_domains(module, types, machine, place, path)?;
    let domains_of = |value: ValueId| {
        qualification_domains(module, declared.get(value)?.qualifications).ok_or(
            ScalarQualificationError::MalformedStructuralFoundation(
                "atomic operand names an absent qualification set",
            ),
        )
    };
    let update = match event {
        AtomicAccessEvent::ReadModifyWrite {
            operation, operand, ..
        } => {
            if !domains_of(*operand)?.is_empty() {
                return malformed("atomic update operand is not a bare carrier");
            }
            Some((*operation, *operand))
        }
        _ => {
            for operand in event.operands() {
                if domains_of(operand)? != resident.as_slice() {
                    return malformed("atomic operand does not have the cell's resident type");
                }
            }
            None
        }
    };
    if let Some(result) = operation.result.scalar_ref()
        && domains_of(result.id)? != resident.as_slice()
    {
        return malformed("atomic observation does not have the cell's resident type");
    }
    let Some((update, operand)) = update else {
        return Ok(());
    };
    let restricted = resident.iter().try_fold(false, |restricted, id| {
        let closure = scalar_domain(module, *id)
            .and_then(|domain| {
                domain.required_domain_closure(&module.types.scalar_qualifications.domains)
            })
            .ok_or(ScalarQualificationError::MalformedStructuralFoundation(
                "atomic resident names an absent domain",
            ))?;
        Ok::<_, ScalarQualificationError>(
            restricted
                || closure.iter().any(|domain| {
                    domain.predicate.is_some() || domain.establishment_routes.is_some()
                }),
        )
    })?;
    if !restricted {
        return Ok(());
    }
    let Some(prior) = operation.result.scalar_ref().map(|result| result.id) else {
        return malformed("restricted atomic update does not observe its prior");
    };
    let installed = machine.operations().find_map(|candidate| {
        let computes = match (update, &candidate.kind) {
            (Update::FetchAdd, OperationKind::WrappingIntegerAdd { left, right })
            | (Update::FetchSub, OperationKind::WrappingIntegerSubtract { left, right })
            | (Update::FetchAnd, OperationKind::IntegerBitwiseAnd { left, right })
            | (Update::FetchOr, OperationKind::IntegerBitwiseOr { left, right })
            | (Update::FetchXor, OperationKind::IntegerBitwiseXor { left, right }) => {
                *left == prior && *right == operand
            }
            _ => false,
        };
        computes
            .then(|| candidate.result.scalar_ref().map(|result| result.id))
            .flatten()
    });
    let established = installed.is_some_and(|installed| {
        module
            .types
            .scalar_qualifications
            .coercions
            .iter()
            .any(|coercion| {
                coercion.machine == machine.id
                    && coercion.source == installed
                    && declared.get(coercion.destination).is_ok_and(|destination| {
                        qualification_domains(module, destination.qualifications)
                            == Some(resident.as_slice())
                    })
            })
    });
    if !established {
        return malformed(
            "restricted atomic update does not establish its installed resident's domains",
        );
    }
    Ok(())
}

pub(super) fn storage_type_qualifications(
    module: &TerminalModule,
    types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    root: semantic_vocabulary::StructuralTypeId,
    path: &[terminal_psi::StructuralPathSegment],
) -> Result<ScalarQualificationSetId, ScalarQualificationError> {
    if let Some(field) = crate::runtime_structural_field(types, root, path) {
        return Ok(field_qualifications(module, field.id));
    }
    let tip = crate::runtime_structural_path_tip(types, root, path).ok_or(
        ScalarQualificationError::MalformedStructuralFoundation(
            "scalar storage path has no declared carrier",
        ),
    )?;
    if !matches!(
        tip.shape,
        terminal_psi::StructuralTypeShape::PrimitiveScalar(_)
    ) {
        return malformed("scalar storage path does not select a primitive carrier");
    }
    Ok(primitive_qualifications(module, tip.id))
}

/// Every prerequisite of a displayed domain must survive on this value.
/// The verifier checks the origin of each added member on this same edge.
/// Since the declaration graph is acyclic, this also covers transitive
/// prerequisites independently of the order in which the cast names them.
pub(super) fn check_successor_prerequisites(
    module: &TerminalModule,
    source: &ValueDeclaration,
    destination: &ValueDeclaration,
    forwarded: impl Fn(ScalarDomainId) -> bool,
) -> Result<(), ScalarQualificationError> {
    let held = qualification_domains(module, source.qualifications).ok_or(
        ScalarQualificationError::MalformedStructuralFoundation(
            "scalar successor has an absent source qualification set",
        ),
    )?;
    let displayed = qualification_domains(module, destination.qualifications)
        .and_then(|set| {
            set.iter()
                .map(|id| scalar_domain(module, *id))
                .collect::<Option<Vec<_>>>()
        })
        .ok_or(ScalarQualificationError::MalformedStructuralFoundation(
            "scalar successor has an absent domain or qualification set",
        ))?;
    for domain in &displayed {
        if domain.carrier != destination.scalar_type {
            return malformed("scalar successor has a domain on a different carrier");
        }
        let satisfied = match domain.required_memberships.as_deref() {
            Some(required) => required
                .iter()
                .all(|id| displayed.iter().any(|shown| shown.semantic_domain == *id)),
            None => held.contains(&domain.id) || forwarded(domain.id),
        };
        if !satisfied {
            return malformed("scalar coercion has unresolved prerequisite memberships");
        }
    }
    Ok(())
}
