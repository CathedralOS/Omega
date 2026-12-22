// Validates nominal scalar domain memberships, coercions, returns, atomic
// resident domains, and arithmetic-policy identities across a Terminal Psi
// module, shared by source lowering, the lowered checker, and artifact ingress.

use crate::domain_issuance::{DeniedEstablishment, excludes_machine, issuer_route_authorizes};
use semantic_vocabulary::{
    EdgeId, MachineId, Proposition, PropositionContext, ScalarDomainId, ScalarQualificationSetId,
    ValueId,
};
use terminal_psi::{
    ScalarDomainDeclaration, ScalarDomainEstablishmentRoute, ScalarReturnOrigin, ScalarReturnSite,
    TerminalMachine, TerminalModule, Terminator, ValueDeclaration,
};

#[derive(Debug)]
pub enum ScalarQualificationError {
    DeniedEstablishment(DeniedEstablishment),
    UnmetInputMembership {
        machine: MachineId,
        site: terminal_psi::CallSite,
        detail: &'static str,
    },
    NormalResultMembership {
        machine: Option<MachineId>,
        detail: &'static str,
    },
    /// A normal completion of `machine` does not establish the routed
    /// membership its contract promises.
    UnmetResultMembership {
        machine: MachineId,
        detail: &'static str,
    },
    MalformedStructuralFoundation(&'static str),
    /// A malformed declaration found in the body of `machine`.
    MalformedMachine {
        machine: MachineId,
        detail: &'static str,
    },
    MalformedProposition(semantic_vocabulary::PropositionError),
    MalformedScalarReturnFoundation {
        machine: String,
        domain: String,
        edge: EdgeId,
        source: ValueId,
        result: ValueId,
        reason: String,
    },
}

impl ScalarQualificationError {
    /// The same error, naming the machine whose body it was found in, so a
    /// refusal reports that machine rather than the first of the module.
    fn in_machine(self, machine: MachineId) -> Self {
        match self {
            Self::MalformedStructuralFoundation(detail) => {
                Self::MalformedMachine { machine, detail }
            }
            other => other,
        }
    }
}

fn malformed<T>(detail: &'static str) -> Result<T, ScalarQualificationError> {
    Err(ScalarQualificationError::MalformedStructuralFoundation(
        detail,
    ))
}

/// A compiler-owned policy's identity is independent of its carrier. The
/// domain declaration retains that carrier separately, including width binders
/// that later close without changing which arithmetic policy was selected.
pub fn arithmetic_policy_identity(
    policy: numerics::arithmetic::ArithmeticDomain,
) -> Option<&'static str> {
    match policy {
        numerics::arithmetic::ArithmeticDomain::Wrapping => Some("builtin:policy:Wrapping"),
        numerics::arithmetic::ArithmeticDomain::Saturating => Some("builtin:policy:Saturating"),
        numerics::arithmetic::ArithmeticDomain::Trapping => Some("builtin:policy:Trapping"),
        numerics::arithmetic::ArithmeticDomain::Exact => None,
    }
}

/// Exact toolchain-source identity for an applied core numeric policy domain
/// (`core/numeric/numeric_policy.omg::{Wrapping,Saturating,Trapping}`).
pub fn core_policy_domain_identity(
    carrier: semantic_vocabulary::ScalarType,
    policy: numerics::arithmetic::ArithmeticDomain,
) -> Option<String> {
    use application_identity::type_identity::encoding::{
        CoordinateTag, atom, bare, byte_atom, compound,
    };
    use application_identity::type_identity::vocabulary::{Label, NameForm, OwnerForm, TypeForm};
    use language_core::bundled_files::core_revision;
    if policy == numerics::arithmetic::ArithmeticDomain::Exact {
        return None;
    }
    let semantic_vocabulary::ScalarType::Integer(integer) = carrier else {
        return None;
    };
    let carrier_name = semantic_vocabulary::fixed_integer_type(integer)
        .ok()?
        .to_string();
    let policy_path = policy.name();
    let subject = compound(
        TypeForm::Named,
        [atom(
            Label::Name,
            &compound(
                NameForm::Nominal,
                [
                    bare(OwnerForm::Toolchain),
                    atom(Label::Path, &format!("{policy_path}::T")),
                ],
            ),
        )],
    );
    let declaration_path = compound(
        CoordinateTag::Declaration,
        [
            atom(CoordinateTag::Path, policy_path),
            compound(CoordinateTag::Owner, [subject]),
        ],
    );
    let declaration = compound(
        NameForm::Nominal,
        [
            byte_atom(OwnerForm::ToolchainSource, &core_revision::NUMERIC_POLICY),
            atom(Label::Path, &declaration_path),
        ],
    );
    let carrier_arg = compound(
        TypeForm::Named,
        [atom(
            Label::Name,
            &compound(NameForm::CompilerType, [atom(Label::Atom, &carrier_name)]),
        )],
    );
    Some(compound(
        TypeForm::Generic,
        [atom(Label::Name, &declaration), carrier_arg],
    ))
}

/// Match the compiler-owned or core-library arithmetic policy domain installed
/// for this integer carrier.
pub fn matches_arithmetic_policy(
    module: &TerminalModule,
    domain: &ScalarDomainDeclaration,
    carrier: semantic_vocabulary::ScalarType,
    policy: numerics::arithmetic::ArithmeticDomain,
) -> bool {
    let Some(identity) = arithmetic_policy_identity(policy) else {
        return false;
    };
    if !matches!(carrier, semantic_vocabulary::ScalarType::Integer(_))
        || domain.carrier != carrier
        || domain.predicate.is_some()
        || domain.establishment_routes.is_some()
        || domain.access_policy.is_some()
        || !domain
            .required_memberships
            .as_ref()
            .is_some_and(Vec::is_empty)
    {
        return false;
    }
    let actual_identity = module.identities.text(domain.identity);
    actual_identity == Some(identity)
        || core_policy_domain_identity(carrier, policy)
            .is_some_and(|core_id| actual_identity == Some(core_id.as_str()))
}

fn same_type(left: &ValueDeclaration, right: &ValueDeclaration) -> bool {
    left.scalar_type == right.scalar_type && left.qualifications == right.qualifications
}

struct ScalarValues<'a>(Vec<&'a ValueDeclaration>);

impl<'a> ScalarValues<'a> {
    fn new(machine: &'a TerminalMachine) -> Result<Self, ScalarQualificationError> {
        let mut rows: Vec<_> = values(machine).collect();
        if rows.len() > 1 && !rows.windows(2).all(|pair| pair[0].id < pair[1].id) {
            if !rows.is_sorted_by_key(|value| value.id) {
                rows.sort_unstable_by_key(|value| value.id);
            }
            if rows.windows(2).any(|pair| pair[0].id == pair[1].id) {
                return malformed("scalar transfer has duplicate value declarations");
            }
        }
        Ok(Self(rows))
    }

    fn get(&self, id: ValueId) -> Result<&'a ValueDeclaration, ScalarQualificationError> {
        sorted_index_by_u64_id(&self.0, id.get(), |value| value.id.get())
            .map(|index| self.0[index])
            .ok_or(ScalarQualificationError::MalformedStructuralFoundation(
                "scalar transfer names an absent value",
            ))
    }
}

// Probe dense 1-based (`target - 1`) and shifted (`target - first`) offsets in
// O(1) before falling back to binary search, since published Psi catalogs
// usually assign contiguous IDs.
fn sorted_index_by_u64_id<T>(sorted: &[T], target: u64, key: impl Fn(&T) -> u64) -> Option<usize> {
    let first = key(sorted.first()?);
    if target <= first {
        return (target == first).then_some(0);
    }
    let last_index = sorted.len() - 1;
    let last = key(&sorted[last_index]);
    if target >= last {
        return (target == last).then_some(last_index);
    }
    if last_index <= 1 {
        return None;
    }
    if let Some(slot) = target
        .checked_sub(1)
        .and_then(|slot| usize::try_from(slot).ok())
        && sorted
            .get(slot)
            .is_some_and(|candidate| key(candidate) == target)
    {
        return Some(slot);
    }
    if let Some(offset) = target
        .checked_sub(first)
        .and_then(|slot| usize::try_from(slot).ok())
        && sorted
            .get(offset)
            .is_some_and(|candidate| key(candidate) == target)
    {
        return Some(offset);
    }
    sorted[1..last_index]
        .binary_search_by_key(&target, key)
        .ok()
        .map(|slot| 1 + slot)
}

fn contains_sorted_key<T, K: Ord>(sorted: &[T], target: &K, key: impl Fn(&T) -> K) -> bool {
    let Some(first) = sorted.first() else {
        return false;
    };
    let first_key = key(first);
    if *target <= first_key {
        return *target == first_key;
    }
    let last_index = sorted.len() - 1;
    let last_key = key(&sorted[last_index]);
    if *target >= last_key {
        return *target == last_key;
    }
    if last_index <= 1 {
        return false;
    }
    sorted[1..last_index]
        .binary_search_by_key(target, key)
        .is_ok()
}

fn validate_transfers(
    module: &TerminalModule,
    types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
) -> Result<(), ScalarQualificationError> {
    let catalog = &module.types.scalar_qualifications;
    validate_field_types(module)?;
    for contract in module
        .execution
        .declaration_contracts
        .iter()
        .chain(module.machines.iter().map(|machine| &machine.contract))
    {
        for formal in contract
            .parameters
            .iter()
            .chain(&contract.erased_scalar_formals)
        {
            validate_predicate_binding(module, formal, contract.requires.iter())?;
        }
        if let Some(result) = contract.result.scalar_ref() {
            validate_predicate_binding(
                module,
                result,
                contract.ensures.iter().map(|clause| &clause.proposition),
            )?;
        }
    }
    for primitive in &catalog.primitives {
        let declaration = types.find(primitive.structural_type);
        if declaration.is_none_or(|ty| match ty.shape {
            terminal_psi::StructuralTypeShape::PrimitiveScalar(carrier) => {
                carrier != primitive.value_type.scalar_type
            }
            // A standalone atomic cell is the home of one resident.
            terminal_psi::StructuralTypeShape::AtomicCell(cell) => {
                cell.scalar_type() != primitive.value_type.scalar_type
            }
            _ => true,
        }) || primitive.value_type.qualifications.is_empty()
            || qualification_domains(module, primitive.value_type.qualifications).is_none_or(
                |domains| {
                    domains.iter().any(|id| {
                        scalar_domain(module, *id)
                            .is_none_or(|domain| domain.carrier != primitive.value_type.scalar_type)
                    })
                },
            )
        {
            return malformed("primitive scalar storage lost its complete declared type");
        }
        let atomic = declaration
            .is_some_and(|ty| matches!(ty.shape, terminal_psi::StructuralTypeShape::AtomicCell(_)));
        if atomic && !atomic_resident_admits_zero(module, primitive.value_type.qualifications)? {
            return malformed("atomic resident domain does not admit the cell's initial zero");
        }
    }
    if !catalog.fields.is_empty() || !catalog.primitives.is_empty() {
        for boundary in &module.interfaces.boundary_machines {
            let Some(terminal_psi::CheckedBoundaryExecution::ZeroedRun { element }) =
                boundary.declaration.as_ref().map(|row| row.execution)
            else {
                continue;
            };
            if !crate::zeroed_structural_types_and_fields_satisfy(
                module.types.structural_types.iter(),
                element,
                |ty| {
                    // A resident domain was held to admit zero with its cell's
                    // type (`atomic_resident_admits_zero`).
                    if matches!(ty.shape, terminal_psi::StructuralTypeShape::AtomicCell(_)) {
                        return true;
                    }
                    atomic_resident_admits_zero(module, primitive_qualifications(module, ty.id))
                        .unwrap_or(false)
                },
                |field| {
                    atomic_resident_admits_zero(module, field_qualifications(module, field.id))
                        .unwrap_or(false)
                },
            ) {
                return malformed(
                    "zeroed-run initialization cannot satisfy its element's scalar domains",
                );
            }
        }
    }
    for machine in &module.machines {
        validate_machine_transfers(module, types, machine)
            .map_err(|error| error.in_machine(machine.id))?;
    }
    Ok(())
}

/// A raw field default has no qualified SSA value. Its declared predicates
/// belong to the owner (verified by `validate_field_types`), but its scalar
/// representation and every route needed to issue the membership are immediate.
fn validate_pending_scalar(
    module: &TerminalModule,
    machine: &TerminalMachine,
    field: semantic_vocabulary::StructuralFieldId,
    operand: &ValueDeclaration,
    zero_values: &[ValueId],
) -> Result<(), ScalarQualificationError> {
    let set = field_qualifications(module, field);
    let domains = qualification_domains(module, set).ok_or(
        ScalarQualificationError::MalformedStructuralFoundation(
            "raw zero field has an absent domain set",
        ),
    )?;
    if domains.is_empty()
        || !operand.qualifications.is_empty()
        || sorted_index_by_u64_id(zero_values, operand.id.get(), |id| id.get()).is_none()
    {
        return malformed("a qualified mutable default must store an unqualified zero");
    }
    let destination = ValueDeclaration {
        qualifications: set,
        ..*operand
    };
    check_successor_prerequisites(module, operand, &destination, |_| false)?;
    for id in domains {
        let domain = scalar_domain(module, *id).ok_or(
            ScalarQualificationError::MalformedStructuralFoundation(
                "raw zero field has an absent scalar domain",
            ),
        )?;
        if domain
            .establishment_routes
            .as_deref()
            .is_some_and(|routes| {
                !machine.declaration.as_ref().is_some_and(|declaration| {
                    routes
                        .iter()
                        .any(|route| issuer_route_authorizes(module, machine, declaration, route))
                })
            })
        {
            return malformed("a qualified mutable default has no authorized establishment route");
        }
    }
    Ok(())
}

fn scalar_zero_values(machine: &TerminalMachine) -> Vec<ValueId> {
    use semantic_vocabulary::{IeeeFloatValue, IntegerValue};
    use terminal_psi::OperationKind;
    let mut zeros: Vec<_> = machine
        .operations()
        .filter_map(|operation| match operation.kind {
            OperationKind::BooleanConstant { value: false }
            | OperationKind::IntegerConstant {
                value: IntegerValue::Signed(0) | IntegerValue::Unsigned(0),
            }
            | OperationKind::IeeeFloatConstant {
                value: IeeeFloatValue::Binary32(0) | IeeeFloatValue::Binary64(0),
            } => operation.result.scalar_ref().map(|result| result.id),
            _ => None,
        })
        .collect();
    if zeros.len() > 1 && !zeros.is_sorted() {
        zeros.sort_unstable();
    }
    zeros
}

/// The scalar declarations, payload bindings, returns, arguments and
/// stores of one lowered machine.
fn validate_machine_transfers(
    module: &TerminalModule,
    types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    machine: &TerminalMachine,
) -> Result<(), ScalarQualificationError> {
    use terminal_psi::{OperationKind, TargetMachineCallable};
    let declared = ScalarValues::new(machine)?;
    let zero_values = std::cell::OnceCell::new();
    for declaration in values(machine)
        .chain(machine.result.scalar_ref())
        .chain(&machine.erased_scalar_formals)
    {
        for id in qualification_domains(module, declaration.qualifications).ok_or(
            ScalarQualificationError::MalformedStructuralFoundation(
                "scalar value names an absent qualification set",
            ),
        )? {
            if scalar_domain(module, *id)
                .is_none_or(|domain| domain.carrier != declaration.scalar_type)
            {
                return malformed("scalar value's domain has a different carrier");
            }
        }
    }
    for block in &machine.blocks {
        if let Terminator::StructuralCase { cases, .. } = &block.terminator {
            for case in cases {
                let target = machine.block(&case.target).ok_or(
                    ScalarQualificationError::MalformedStructuralFoundation(
                        "scalar payload binding lost its destination",
                    ),
                )?;
                if target.parameters.len() != case.payload_fields.len() {
                    return malformed(
                        "scalar payload binding has a different declared field roster",
                    );
                }
                for (field, parameter) in case.payload_fields.iter().zip(&target.parameters) {
                    if parameter.qualifications != field_qualifications(module, *field) {
                        return malformed(
                            "scalar payload binding does not preserve its complete declared type",
                        );
                    }
                }
            }
        }
        if let Terminator::Return {
            edge,
            value: source,
            ..
        } = &block.terminator
        {
            let source = declared.get(*source)?;
            let Some(result) = machine.result.scalar_ref() else {
                return malformed("scalar return has no declared scalar result");
            };
            if !same_type(source, result)
                && !checked_introduction(
                    module,
                    machine.id,
                    *edge,
                    source,
                    result,
                    ScalarReturnSite::NormalExit,
                )?
            {
                return malformed(
                    "normal return does not preserve its complete declared scalar type",
                );
            }
        }
        if let Some((_, inputs)) = block.terminator.declared_invocation() {
            validate_arguments(module, &declared, inputs)?;
        }
        for operation in &block.operations {
            if let Some(inputs) = operation.declared_invocation() {
                validate_arguments(module, &declared, inputs)?;
                if let TargetMachineCallable::Machine(callee) = inputs.callee {
                    let contract = module
                        .invocation_machine_contract(callee, inputs.required_contract)
                        .ok_or(ScalarQualificationError::MalformedStructuralFoundation(
                            "scalar call lost its exact declared contract",
                        ))?;
                    match (operation.result.scalar_ref(), contract.result.scalar_ref()) {
                        (Some(actual), Some(formal)) if same_type(actual, formal) => {}
                        (None, None) => {}
                        _ => {
                            return malformed("scalar call result differs from its declared type");
                        }
                    }
                } else if let TargetMachineCallable::Boundary(boundary) = inputs.callee {
                    let boundary = module.boundary_machine(boundary).ok_or(
                        ScalarQualificationError::MalformedStructuralFoundation(
                            "scalar call lost its boundary declaration",
                        ),
                    )?;
                    match (operation.result.scalar_ref(), &boundary.result) {
                        (Some(actual), terminal_psi::BoundaryMachineResult::Scalar(formal))
                            if actual.scalar_type == formal.scalar_type
                                && actual.qualifications == formal.qualifications => {}
                        (
                            None,
                            terminal_psi::BoundaryMachineResult::Unit
                            | terminal_psi::BoundaryMachineResult::Structural(_),
                        ) => {}
                        _ => {
                            return malformed(
                                "boundary scalar result differs from its declared type",
                            );
                        }
                    }
                }
                continue;
            }
            let check_write = |field, value| {
                if declared.get(value)?.qualifications != field_qualifications(module, field) {
                    return malformed(
                        "scalar field write does not preserve its complete declared type",
                    );
                }
                Ok(())
            };
            match &operation.kind {
                OperationKind::EstablishZeroedStructural {} => {
                    let result = operation.result.structural().ok_or(
                        ScalarQualificationError::MalformedStructuralFoundation(
                            "zero provisioning lost its structural result",
                        ),
                    )?;
                    if !crate::zeroed_structural_types_and_fields_satisfy(
                        module.types.structural_types.iter(),
                        result.structural_type,
                        |ty| {
                            // A resident domain was held to admit zero with
                            // its cell's type (`atomic_resident_admits_zero`).
                            if matches!(ty.shape, terminal_psi::StructuralTypeShape::AtomicCell(_))
                            {
                                return true;
                            }
                            qualification_domains(module, primitive_qualifications(module, ty.id))
                                .is_some_and(|domains| {
                                    domains.iter().all(|id| {
                                        scalar_domain(module, *id).is_some_and(|domain| {
                                            domain.predicate.is_none()
                                                && domain.establishment_routes.is_none()
                                                && domain.has_no_required_memberships()
                                        })
                                    })
                                })
                        },
                        |field| {
                            qualification_domains(module, field_qualifications(module, field.id))
                                .is_some_and(|domains| {
                                    domains.iter().all(|id| {
                                        scalar_domain(module, *id).is_some_and(|domain| {
                                            domain.establishment_routes.is_none()
                                                && domain.has_no_required_memberships()
                                        })
                                    })
                                })
                        },
                    ) {
                        return malformed(
                            "zero provisioning cannot establish routed scalar field membership",
                        );
                    }
                }
                OperationKind::EstablishPrimitiveLocal { value, .. } => {
                    let result = operation.result.structural().ok_or(
                        ScalarQualificationError::MalformedStructuralFoundation(
                            "primitive initialization lost its storage declaration",
                        ),
                    )?;
                    let expected = primitive_result_domains(module, result)?;
                    let source = declared.get(*value)?;
                    let actual = qualification_domains(module, source.qualifications).ok_or(
                        ScalarQualificationError::MalformedStructuralFoundation(
                            "primitive initializer names an absent qualification set",
                        ),
                    )?;
                    if actual != expected.as_slice() {
                        let zero = machine.operations().any(|definition| {
                            definition
                                .result
                                .scalar_ref()
                                .is_some_and(|result| result.id == source.id)
                                && matches!(
                                    definition.kind,
                                    OperationKind::IntegerConstant {
                                        value: semantic_vocabulary::IntegerValue::Signed(0)
                                            | semantic_vocabulary::IntegerValue::Unsigned(0)
                                    } | OperationKind::BooleanConstant { value: false }
                                )
                        });
                        let free = expected.iter().all(|id| {
                            scalar_domain(module, *id).is_some_and(|domain| {
                                domain.predicate.is_none()
                                    && domain.establishment_routes.is_none()
                                    && domain.has_no_required_memberships()
                            })
                        });
                        if !source.qualifications.is_empty() || !zero || !free {
                            return malformed(
                                "primitive initialization cannot mint its declared scalar membership",
                            );
                        }
                    }
                }
                OperationKind::PackedIntegerUnary { .. }
                | OperationKind::PackedIntegerBinary { .. }
                | OperationKind::PackedIntegerTernary { .. }
                | OperationKind::PackedFloatUnary { .. }
                | OperationKind::PackedFloatBinary { .. }
                | OperationKind::PackedFloatTernary { .. } => {
                    let result = operation.result.structural().ok_or(
                        ScalarQualificationError::MalformedStructuralFoundation(
                            "packed integer operation requires an array result",
                        ),
                    )?;
                    let (leaf, _) =
                        crate::scalars::scalar_array::scalar_array_leaf_declaration_with(
                            types,
                            module.types.structural_types.len(),
                            result.structural_type,
                        )
                        .ok_or(
                            ScalarQualificationError::MalformedStructuralFoundation(
                                "packed integer result has no scalar lanes",
                            ),
                        )?;
                    if !scalar_array_leaf_domains(module, result, leaf)?.is_empty() {
                        return malformed(
                            "packed integer arithmetic cannot establish scalar membership",
                        );
                    }
                }
                OperationKind::EstablishScalarArray { elements } => {
                    let result = operation.result.structural().ok_or(
                        ScalarQualificationError::MalformedStructuralFoundation(
                            "scalar array initialization lost its storage declaration",
                        ),
                    )?;
                    let leaf = if let Some((leaf, count)) =
                        crate::scalars::scalar_array::scalar_array_leaf_declaration_with(
                            types,
                            module.types.structural_types.len(),
                            result.structural_type,
                        ) {
                        if count != elements.len() as u64 {
                            return malformed("scalar array has a different declared leaf count");
                        }
                        leaf
                    } else if let Some((leaf, _)) =
                        crate::scalar_array_application_leaf(types, result.structural_type)
                    {
                        leaf
                    } else {
                        return malformed("scalar array has no exact primitive leaf declaration");
                    };
                    let expected = scalar_array_leaf_domains(module, result, leaf)?;
                    for element in elements {
                        if qualification_domains(module, declared.get(*element)?.qualifications)
                            != Some(expected.as_slice())
                        {
                            return malformed(
                                "scalar array element does not preserve its declared membership",
                            );
                        }
                    }
                }
                OperationKind::StructuralScalarFieldStore { field, value, .. } => {
                    check_write(*field, *value)?
                }
                OperationKind::EstablishRecord { fields }
                | OperationKind::EstablishStructuralCase { fields, .. } => {
                    for field in fields {
                        match field.value {
                            terminal_psi::RecordFieldValue::Scalar { value, .. } => {
                                check_write(field.field, value)?
                            }
                            terminal_psi::RecordFieldValue::PendingScalar { value } => {
                                validate_pending_scalar(
                                    module,
                                    machine,
                                    field.field,
                                    declared.get(value)?,
                                    zero_values.get_or_init(|| scalar_zero_values(machine)),
                                )?
                            }
                            _ => {}
                        }
                    }
                }
                OperationKind::EstablishScalarCase { fields, .. } => {
                    for field in fields {
                        check_write(field.field, field.value)?;
                    }
                }
                OperationKind::WriteOnlyPrimitiveStore {
                    destination,
                    path,
                    value,
                    ..
                } => {
                    if qualification_domains(module, declared.get(*value)?.qualifications)
                        != Some(
                            storage_qualification_domains(
                                module,
                                types,
                                machine,
                                *destination,
                                path,
                            )?
                            .as_slice(),
                        )
                    {
                        return malformed(
                            "scalar storage write does not preserve its complete declared type",
                        );
                    }
                }
                OperationKind::ElementViewWrite {
                    destination,
                    path,
                    value,
                    ..
                } => {
                    let expected = element_view_qualification_domains(
                        module,
                        types,
                        machine,
                        destination,
                        path,
                    )?;
                    if qualification_domains(module, declared.get(*value)?.qualifications)
                        != Some(expected.as_slice())
                    {
                        return malformed(
                            "scalar element view write does not preserve its complete declared type",
                        );
                    }
                }
                OperationKind::AtomicAccess {
                    place, path, event, ..
                } => {
                    validate_atomic_resident(
                        module, types, machine, &declared, operation, *place, path, event,
                    )?;
                    continue;
                }
                OperationKind::ActivateTaskRegister { .. }
                | OperationKind::ReadTaskRegister { .. }
                | OperationKind::ReloadSegmentDescriptors { .. }
                | OperationKind::ReadSegmentSelector { .. }
                | OperationKind::ReadScalarApplication { .. }
                | OperationKind::EstablishNativeCodeLayout { .. }
                | OperationKind::MachineAddress { .. }
                | OperationKind::BorrowAt { .. }
                | OperationKind::UpgradeMutability { .. }
                | OperationKind::StorageAddress { .. }
                | OperationKind::StorageAlignment { .. }
                | OperationKind::FixedArrayLength { .. }
                | OperationKind::GlobalDescriptorTable { .. }
                | OperationKind::FxState { .. }
                | OperationKind::EstablishAccessReference { .. }
                | OperationKind::EstablishReference { .. }
                | OperationKind::ReleaseReference { .. }
                | OperationKind::EstablishActivationClaim { .. }
                | OperationKind::ReleaseActivationClaim { .. }
                | OperationKind::SplitActivationClaim { .. }
                | OperationKind::MergeActivationClaim { .. }
                | OperationKind::EstablishStructuralArray { .. }
                | OperationKind::EstablishStructuralLocal {}
                | OperationKind::PrimitiveScalarRead { .. }
                | OperationKind::StructuralByteSequenceFieldLength { .. }
                | OperationKind::StructuralByteSequenceFieldByteStore { .. }
                | OperationKind::ByteSequenceStore { .. }
                | OperationKind::StructuralByteSequenceFieldStore { .. }
                | OperationKind::StructuralByteViewFieldStore { .. }
                | OperationKind::StructuralByteSequenceFieldRead { .. }
                | OperationKind::MoveStructuralField { .. }
                | OperationKind::StoreStructuralField { .. }
                | OperationKind::StructuralCaseMembership { .. }
                | OperationKind::MoveStructuralValue { .. }
                | OperationKind::DecomposeStructuralValue { .. }
                | OperationKind::TransformContent { .. }
                | OperationKind::StructuralLeafCopy { .. }
                | OperationKind::StructuralCaseLeafCopy { .. }
                | OperationKind::EstablishByteSequenceConcatenation { .. }
                | OperationKind::EstablishByteSequenceLiteral { .. }
                | OperationKind::ByteSequenceLength { .. }
                | OperationKind::ByteSequenceRead { .. }
                | OperationKind::ByteSequenceWrite { .. }
                | OperationKind::ByteSequenceSubslice { .. }
                | OperationKind::ByteSequencePredicate { .. }
                | OperationKind::ByteSequenceEqual { .. }
                | OperationKind::EstablishElementView { .. }
                | OperationKind::EstablishMutableElementView { .. }
                | OperationKind::ElementViewLength { .. }
                | OperationKind::ElementViewRead { .. }
                | OperationKind::ElementViewSubslice { .. }
                | OperationKind::ElementViewFixedArray { .. }
                | OperationKind::EstablishTrivialAffineLocal { .. }
                | OperationKind::SelectMachine { .. }
                | OperationKind::CallMachine { .. }
                | OperationKind::Call { .. }
                | OperationKind::CallUnit { .. }
                | OperationKind::CallStructuralScalar { .. }
                | OperationKind::CallStructural { .. }
                | OperationKind::CallStructuralWithScalarArguments { .. }
                | OperationKind::BoundaryCall { .. }
                | OperationKind::PortWrite { .. }
                | OperationKind::RegisterAccess { .. }
                | OperationKind::IntegerConstant { .. }
                | OperationKind::BooleanConstant { .. }
                | OperationKind::CpuSupports { .. }
                | OperationKind::IeeeFloatConstant { .. }
                | OperationKind::FloatResultPolicy { .. }
                | OperationKind::IeeeFloatCompare { .. }
                | OperationKind::ScalarRepresentationView { .. }
                | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
                | OperationKind::IntegerBitOp { .. }
                | OperationKind::BooleanStructuralField { .. }
                | OperationKind::ScalarStructuralField { .. }
                | OperationKind::BooleanNot { .. }
                | OperationKind::BooleanEqual { .. }
                | OperationKind::IntegerEqual { .. }
                | OperationKind::IntegerLessThan { .. }
                | OperationKind::IntegerLessOrEqual { .. }
                | OperationKind::IntegerBitwiseNot { .. }
                | OperationKind::IntegerWiden { .. }
                | OperationKind::IntegerExactCast { .. }
                | OperationKind::IntegerBitwiseAnd { .. }
                | OperationKind::IntegerBitwiseOr { .. }
                | OperationKind::IntegerBitwiseXor { .. }
                | OperationKind::WrappingIntegerShiftLeft { .. }
                | OperationKind::WrappingIntegerShiftRight { .. }
                | OperationKind::ExactIntegerShiftLeft { .. }
                | OperationKind::ExactIntegerShiftRight { .. }
                | OperationKind::ExactIntegerAdd { .. }
                | OperationKind::ExactIntegerSubtract { .. }
                | OperationKind::ExactIntegerMultiply { .. }
                | OperationKind::ExactIntegerDivide { .. }
                | OperationKind::ExactIntegerRemainder { .. }
                | OperationKind::WrappingIntegerDivide { .. }
                | OperationKind::WrappingIntegerRemainder { .. }
                | OperationKind::SaturatingIntegerDivide { .. }
                | OperationKind::SaturatingIntegerRemainder { .. }
                | OperationKind::WrappingIntegerAdd { .. }
                | OperationKind::SaturatingIntegerAdd { .. }
                | OperationKind::WrappingIntegerSubtract { .. }
                | OperationKind::SaturatingIntegerSubtract { .. }
                | OperationKind::WrappingIntegerMultiply { .. }
                | OperationKind::SaturatingIntegerMultiply { .. }
                | OperationKind::TrappingInteger { .. }
                | OperationKind::AtomicFence { .. } => {}
            }
            let Some(result) = operation.result.scalar_ref() else {
                continue;
            };
            let qualified = !result.qualifications.is_empty();
            match &operation.kind {
                OperationKind::ScalarStructuralField { field, .. }
                | OperationKind::BooleanStructuralField { field, .. } => {
                    let expected =
                        qualification_domains(module, field_qualifications(module, *field)).ok_or(
                            ScalarQualificationError::MalformedStructuralFoundation(
                                "scalar field names an absent qualification set",
                            ),
                        )?;
                    if qualification_domains(module, result.qualifications) != Some(expected) {
                        return malformed(
                            "scalar field read differs from its declared qualification",
                        );
                    }
                }
                OperationKind::PrimitiveScalarRead { source, path }
                | OperationKind::StructuralLeafCopy { source, path } => {
                    let expected =
                        storage_qualification_domains(module, types, machine, *source, path)?;
                    if qualification_domains(module, result.qualifications)
                        != Some(expected.as_slice())
                    {
                        return malformed(
                            "scalar field read differs from its declared qualification",
                        );
                    }
                }
                OperationKind::ElementViewRead { source, path, .. } => {
                    let expected =
                        element_view_qualification_domains(module, types, machine, source, path)?;
                    if qualification_domains(module, result.qualifications)
                        != Some(expected.as_slice())
                    {
                        return malformed(
                            "scalar field read differs from its declared qualification",
                        );
                    }
                }
                _ if qualified => {
                    return malformed(
                        "ordinary scalar operation cannot establish a declared domain",
                    );
                }
                _ => {}
            }
        }
    }
    Ok(())
}

fn element_view_qualification_domains(
    module: &TerminalModule,
    types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    machine: &TerminalMachine,
    view_arg: &terminal_psi::StructuralArgument,
    path: &[terminal_psi::StructuralPathSegment],
) -> Result<Vec<ScalarDomainId>, ScalarQualificationError> {
    let root = machine.structural_place_type(view_arg.place).ok_or(
        ScalarQualificationError::MalformedStructuralFoundation(
            "scalar element view lost its declared root",
        ),
    )?;
    let view = crate::runtime_structural_path_tip(types, root, &view_arg.path).ok_or(
        ScalarQualificationError::MalformedStructuralFoundation(
            "scalar element view lost its declared carrier",
        ),
    )?;
    let element = match view.shape {
        terminal_psi::StructuralTypeShape::ElementView { element, .. }
        | terminal_psi::StructuralTypeShape::FixedArray { element, .. } => element,
        _ => {
            return Err(ScalarQualificationError::MalformedStructuralFoundation(
                "scalar element view has no declared element type",
            ));
        }
    };
    let set = storage_type_qualifications(module, types, element, path)?;
    if !set.is_empty() {
        return Ok(qualification_domains(module, set)
            .ok_or(ScalarQualificationError::MalformedStructuralFoundation(
                "scalar element view names an absent qualification set",
            ))?
            .to_vec());
    }
    let (_, whole, projected) = declared_place_memberships(machine, view_arg.place).ok_or(
        ScalarQualificationError::MalformedStructuralFoundation(
            "scalar element view has no declared root",
        ),
    )?;
    if projected.is_empty() {
        return Ok(Vec::new());
    }
    let mut full_path = Vec::with_capacity(view_arg.path.len() + 1 + path.len());
    full_path.extend_from_slice(&view_arg.path);
    full_path.push(terminal_psi::StructuralPathSegment::AllElements);
    full_path.extend_from_slice(path);
    let (selected, _) =
        terminal_psi::StructuralPathQualification::select(whole, projected, &full_path);
    if selected.is_empty() {
        return Ok(Vec::new());
    }
    let tip = crate::runtime_structural_path_tip(types, element, path).ok_or(
        ScalarQualificationError::MalformedStructuralFoundation(
            "scalar element view path has no declared carrier",
        ),
    )?;
    let terminal_psi::StructuralTypeShape::PrimitiveScalar(carrier) = tip.shape else {
        return Err(ScalarQualificationError::MalformedStructuralFoundation(
            "scalar element view path does not select a primitive carrier",
        ));
    };
    map_structural_to_scalar_domains(module, tip.id, carrier, &selected)
}

fn validate_field_types(module: &TerminalModule) -> Result<(), ScalarQualificationError> {
    use semantic_vocabulary::{
        CanonicalStructuralPathSegment, ContentPlaceVersion, PlaceId, ScalarTerm, ScalarType,
    };
    use terminal_psi::StructuralTypeShape;
    for row in &module.types.scalar_qualifications.fields {
        let mut found = false;
        for owner in &module.types.structural_types {
            let (fields, cases) = match &owner.shape {
                StructuralTypeShape::Record { fields, .. } => (fields.as_slice(), &[][..]),
                StructuralTypeShape::Sum { cases } => (&[][..], cases.as_slice()),
                StructuralTypeShape::Mixed { fields, cases }
                | StructuralTypeShape::TargetSum { fields, cases, .. } => {
                    (fields.as_slice(), cases.as_slice())
                }
                _ => continue,
            };
            // A payload field belongs to its case: its path names the case,
            // and its predicate is owed only of a value in that case.
            for (field, case) in
                fields
                    .iter()
                    .map(|field| (field, None))
                    .chain(cases.iter().flat_map(|case| {
                        case.fields.iter().map(move |field| (field, Some(case.id)))
                    }))
                    .filter(|(field, _)| field.id == row.field)
            {
                found = true;
                if field.relevance.is_erased()
                    || field.field_type.scalar_type() != Some(row.value_type.scalar_type)
                    || row.value_type.qualifications.is_empty()
                {
                    return malformed("scalar field qualification changes its declared carrier");
                }
                // An atomic field's resident domains are kept by each atomic
                // event (`validate_atomic_resident`), never by its owner's
                // `requires`: the cell is not a scalar its owner observes.
                if field.field_type.atomic_cell_type().is_some() {
                    for id in qualification_domains(module, row.value_type.qualifications).ok_or(
                        ScalarQualificationError::MalformedStructuralFoundation(
                            "atomic field names an absent qualification set",
                        ),
                    )? {
                        if scalar_domain(module, *id)
                            .is_none_or(|domain| domain.carrier != row.value_type.scalar_type)
                        {
                            return malformed("atomic field lost its same-carrier domain");
                        }
                    }
                    if !atomic_resident_admits_zero(module, row.value_type.qualifications)? {
                        return malformed(
                            "atomic resident domain does not admit the cell's initial zero",
                        );
                    }
                    continue;
                }
                for id in qualification_domains(module, row.value_type.qualifications).ok_or(
                    ScalarQualificationError::MalformedStructuralFoundation(
                        "scalar field names an absent qualification set",
                    ),
                )? {
                    let domain = scalar_domain(module, *id)
                        .filter(|domain| domain.carrier == row.value_type.scalar_type)
                        .ok_or(ScalarQualificationError::MalformedStructuralFoundation(
                            "scalar field lost its same-carrier domain",
                        ))?;
                    let Some(predicate) = &domain.predicate else {
                        continue;
                    };
                    let root =
                        PlaceId::new(1).expect("the default domain has one symbolic self place");
                    let path = match case {
                        None => vec![CanonicalStructuralPathSegment::Field(field.id)],
                        Some(case) => vec![
                            CanonicalStructuralPathSegment::Case(case),
                            CanonicalStructuralPathSegment::Field(field.id),
                        ],
                    };
                    let term = match row.value_type.scalar_type {
                        ScalarType::Integer(scalar_type) => ScalarTerm::IntegerField {
                            version: ContentPlaceVersion::Current,
                            root,
                            path,
                            scalar_type,
                        },
                        ScalarType::Boolean => ScalarTerm::BooleanField {
                            version: ContentPlaceVersion::Current,
                            root,
                            path,
                        },
                        _ if predicate.proposition == Proposition::Truth => continue,
                        _ => {
                            return malformed(
                                "scalar field predicate has no declared storage observation",
                            );
                        }
                    };
                    let expected = crate::substitution::clauses::substitute_clause(
                        &predicate.proposition,
                        &mut FieldSubject {
                            subject: predicate.subject,
                            term,
                        },
                    )
                    .map_err(ScalarQualificationError::MalformedStructuralFoundation)?;
                    // A true predicate imposes no default-domain clause,
                    // including on an inactive case. Issuer permission is a
                    // separate obligation and is not granted by this check.
                    let retained = expected == Proposition::Truth
                        || match case {
                            None => retains_predicate(&expected, owner.requires.iter()),
                            Some(case) => owner.requires.iter().any(|clause| {
                                case_guarded(clause, root, case, cases.len())
                                    .is_some_and(|owed| retains_predicate(&expected, owed.iter()))
                            }),
                        };
                    if !retained {
                        return malformed(
                            "scalar field's default domain lost its declared predicate",
                        );
                    }
                }
            }
        }
        if !found {
            return malformed("scalar field qualification has no declared field");
        }
    }
    Ok(())
}

struct FieldSubject {
    subject: ValueId,
    term: semantic_vocabulary::ScalarTerm,
}

impl crate::substitution::clauses::ClauseBindings for FieldSubject {
    type Error = &'static str;
    fn value(
        &mut self,
        id: ValueId,
        scalar_type: semantic_vocabulary::ScalarType,
    ) -> Result<semantic_vocabulary::ScalarTerm, Self::Error> {
        if id != self.subject || scalar_type != self.term.scalar_type() {
            return Err("scalar field predicate has a foreign subject");
        }
        Ok(self.term.clone())
    }
    fn field(
        &mut self,
        _: semantic_vocabulary::ContentPlaceVersion,
        _: semantic_vocabulary::PlaceId,
        _: &[semantic_vocabulary::CanonicalStructuralPathSegment],
        _: semantic_vocabulary::ScalarType,
    ) -> Result<semantic_vocabulary::ScalarTerm, Self::Error> {
        Err("scalar domain predicate observes storage outside its subject")
    }
    fn case(
        &mut self,
        _: semantic_vocabulary::PlaceId,
        _: &[semantic_vocabulary::CanonicalStructuralPathSegment],
        _: semantic_vocabulary::StructuralCaseId,
    ) -> Result<crate::substitution::clauses::CaseAnswer, Self::Error> {
        Err("scalar domain predicate tests a structural case")
    }
}

fn validate_predicate_binding<'a>(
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
fn case_guarded<'a>(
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

fn validate_arguments(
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

/// The whole-value scalar qualification set retained on an addressable primitive.
pub fn primitive_qualifications(
    module: &TerminalModule,
    ty: semantic_vocabulary::StructuralTypeId,
) -> ScalarQualificationSetId {
    let primitives = &module.types.scalar_qualifications.primitives;
    sorted_index_by_u64_id(primitives, ty.get(), |row| row.structural_type.get())
        .map(|index| &primitives[index])
        .map_or(ScalarQualificationSetId::ZERO, |row| {
            row.value_type.qualifications
        })
}

fn checked_introduction(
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

fn map_structural_to_scalar_domains(
    module: &TerminalModule,
    carrier_type: semantic_vocabulary::StructuralTypeId,
    carrier: semantic_vocabulary::ScalarType,
    structural: &[semantic_vocabulary::StructuralDomainId],
) -> Result<Vec<ScalarDomainId>, ScalarQualificationError> {
    let mut mapped = Vec::with_capacity(structural.len());
    for id in structural {
        let domain = module
            .types
            .structural_domains
            .iter()
            .find(|row| row.id == *id && row.carrier == carrier_type)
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

fn primitive_result_domains(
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

fn scalar_array_leaf_domains(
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

fn declared_place_memberships(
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

fn storage_qualification_domains(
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
fn atomic_resident_admits_zero(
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
fn atomic_resident_domains(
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
fn validate_atomic_resident(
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

fn storage_type_qualifications(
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

pub fn qualification_domains(
    module: &TerminalModule,
    set: ScalarQualificationSetId,
) -> Option<&[ScalarDomainId]> {
    if set.is_empty() {
        return Some(&[]);
    }
    let sets = &module.types.scalar_qualifications.sets;
    sorted_index_by_u64_id(sets, set.get(), |row| row.id.get())
        .map(|index| sets[index].domains.as_slice())
}

pub fn scalar_domain(
    module: &TerminalModule,
    id: ScalarDomainId,
) -> Option<&ScalarDomainDeclaration> {
    let domains = &module.types.scalar_qualifications.domains;
    sorted_index_by_u64_id(domains, id.get(), |domain| domain.id.get()).map(|index| &domains[index])
}

/// Every prerequisite of a displayed domain must survive on this value.
/// The verifier checks the origin of each added member on this same edge.
/// Since the declaration graph is acyclic, this also covers transitive
/// prerequisites independently of the order in which the cast names them.
fn check_successor_prerequisites(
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

pub fn values(machine: &TerminalMachine) -> impl Iterator<Item = &ValueDeclaration> {
    machine.scalar_values()
}

pub fn validate(module: &TerminalModule) -> Result<(), ScalarQualificationError> {
    let bodies = module
        .machines
        .iter()
        .map(|machine| machine.id)
        .collect::<Vec<_>>();
    validate_for_bodies(module, &bodies)
}

/// Check the complete vocabulary and prove returned memberships for the exact
/// checked bodies. Abstract check-form requirements remain header assumptions.
pub(crate) fn validate_for_bodies(
    module: &TerminalModule,
    bodies: &[MachineId],
) -> Result<(), ScalarQualificationError> {
    validate_bodies_into(module, bodies, &mut None)
}

/// `validate_for_bodies`, keeping the membership facts it proved so the
/// structural judgment of the same module and bodies reads them instead of
/// replaying every body again
/// (`structural_qualifications::validate_shape_with_memberships`).
pub fn validate_for_bodies_keeping_memberships<'m>(
    module: &'m TerminalModule,
    bodies: &[MachineId],
) -> Result<crate::membership_facts::BodyMemberships<'m>, ScalarQualificationError> {
    let mut facts = None;
    validate_bodies_into(module, bodies, &mut facts)?;
    let facts = facts.ok_or(ScalarQualificationError::MalformedStructuralFoundation(
        "scalar qualification check kept no membership facts",
    ))?;
    Ok(crate::membership_facts::BodyMemberships::new(module, facts))
}

fn validate_bodies_into(
    module: &TerminalModule,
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
    let types =
        crate::descriptor_lifetimes::StructuralTypeIndex::new(&module.types.structural_types);
    validate_transfers(module, &types)?;
    for domain in &catalog.domains {
        if !domain.required_memberships_are_well_formed(&catalog.domains) {
            return malformed("scalar domain has ambiguous, cyclic or wrong-carrier prerequisites");
        }
        if module
            .identities
            .text(domain.identity)
            .is_none_or(str::is_empty)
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
                module
                    .identities
                    .text(route.identity())
                    .is_none_or(str::is_empty)
                    || module
                        .identities
                        .text(route.declaration().identity())
                        .is_none_or(str::is_empty)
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
    struct MachineValidationView<'a> {
        values_by_id: Vec<&'a ValueDeclaration>, // Sorted, deduplicated scalar values for O(1)/O(log N) lookup.
        has_duplicate_value_ids: bool, // Forces linear scan in `value_with_carrier` if duplicate ValueIds exist.
        blocks_sorted: bool, // True when `machine.blocks` is already strictly sorted by `BlockId`.
        blocks_by_id: Vec<(semantic_vocabulary::BlockId, usize)>, // Fallback index when `blocks_sorted` is false.
        jump_edges: Vec<(EdgeId, usize)>, // Sorted `(edge, block_index)` pairs for `Terminator::Jump`.
        return_edges: Vec<(EdgeId, ValueId)>, // Sorted `(edge, source_value)` pairs for `Terminator::Return`.
        param_blocks: Vec<(ValueId, semantic_vocabulary::BlockId)>, // Sorted `(param_id, owning_block)` pairs for header-invariant lookup.
    }

    impl<'a> MachineValidationView<'a> {
        fn build(machine: &'a TerminalMachine) -> Self {
            let mut values_by_id: Vec<&'a ValueDeclaration> = values(machine).collect();
            let mut has_duplicate_value_ids = false;
            if values_by_id.len() > 1
                && !values_by_id.windows(2).all(|pair| pair[0].id < pair[1].id)
            {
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
                    _ => {}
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
                values(machine)
                    .find(|candidate| candidate.id == id && candidate.scalar_type == carrier)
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

        fn blocks_owning_param(
            &self,
            param_id: ValueId,
        ) -> &[(ValueId, semantic_vocabulary::BlockId)] {
            let start = self
                .param_blocks
                .partition_point(|(recorded_id, _)| *recorded_id < param_id);
            let tail = &self.param_blocks[start..];
            let end = tail.partition_point(|(recorded_id, _)| *recorded_id == param_id);
            &tail[..end]
        }
    }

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
    for coercion in &catalog.coercions {
        let (machine_index, machine) = lookup_machine(coercion.machine).ok_or(
            ScalarQualificationError::MalformedStructuralFoundation(
                "scalar coercion lost its machine",
            ),
        )?;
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
                    machine: machine_identity,
                    domain: module
                        .identities
                        .text(domain.identity)
                        .unwrap_or("<missing domain identity>")
                        .to_owned(),
                    edge: returned.edge,
                    source: returned.source,
                    result: returned.result,
                    reason: format!(
                        "scalar return origin does not match its source or authorized issuer: site={:?}, origin={origin:?}, source memberships={source_memberships:?}, origin authorized={authorized}, prerequisites satisfied={prerequisites}, issuer={issuer:?}, returned declaration={returned_declaration:?}",
                        returned.site,
                    ),
                });
            }
        }
    }
    for machine in &module.machines {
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
                domain
                    .required_domain_closure(&catalog.domains)
                    .is_none_or(|required| {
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

fn retains_conjunct(actual: &Proposition, expected: &Proposition) -> bool {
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
        _ => {}
    }
}

fn reordered_predicate(proposition: &Proposition) -> Proposition {
    let mut proposition = proposition.clone();
    reorder_predicate_in_place(&mut proposition);
    proposition
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{
        DomainSemanticId, IntegerSign, IntegerType, ObligationId, OperationId, PlaceId,
        ScalarQualificationSetId, ScalarType, StructuralTypeId, ValueId,
    };
    use terminal_psi::{
        Operation, OperationKind, OperationResult, ScalarDomainDeclaration,
        ScalarPrimitiveQualification, ScalarQualificationSet, StructuralAccess, StructuralArgument,
        StructuralMultiplicity, StructuralParameterDeclaration, StructuralTypeDeclaration,
        StructuralTypeShape, TerminalIdentityIndex, ValueDeclaration,
    };

    fn element_view_write_module(
        written_qualifications: ScalarQualificationSetId,
    ) -> TerminalModule {
        let domain = ScalarDomainId::new(1).unwrap();
        let set = ScalarQualificationSetId::new(1);
        let elem_type = StructuralTypeId::new(1).unwrap();
        let view_type = StructuralTypeId::new(2).unwrap();
        let view_place = PlaceId::new(1).unwrap();
        let value_id = ValueId::new(1).unwrap();
        let index_id = ValueId::new(2).unwrap();
        let length_id = ValueId::new(3).unwrap();
        let u64_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

        let operations = vec![Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Unit,
            OperationKind::ElementViewWrite {
                destination: StructuralArgument::whole(view_place, StructuralAccess::MutableBorrow),
                path: Vec::new(),
                index: index_id,
                value: value_id,
                length: length_id,
                obligation: ObligationId::new(1).unwrap(),
            },
        )];
        let mut machine = crate::module_analyses::tests::machine(1, operations);
        let entry = machine.id;
        machine.contract.parameters.extend([
            ValueDeclaration {
                id: value_id,
                scalar_type: u64_type,
                qualifications: written_qualifications,
            },
            ValueDeclaration {
                id: index_id,
                scalar_type: u64_type,
                qualifications: ScalarQualificationSetId::ZERO,
            },
            ValueDeclaration {
                id: length_id,
                scalar_type: u64_type,
                qualifications: ScalarQualificationSetId::ZERO,
            },
        ]);
        machine
            .contract
            .structural_parameters
            .push(StructuralParameterDeclaration {
                position: 0,
                place: view_place,
                structural_type: view_type,
                multiplicity: StructuralMultiplicity::Unrestricted,
                access: StructuralAccess::MutableBorrow,
                qualifications: Vec::new(),
                projected_qualifications: Vec::new(),
                additional_input_qualifications: Vec::new(),
            });

        let mut module = TerminalModule::for_entry(entry);
        module.machines.push(machine);
        module.types.structural_types.extend([
            StructuralTypeDeclaration {
                id: elem_type,
                identity: TerminalIdentityIndex::ABSENT,
                declaration_identity: TerminalIdentityIndex::ABSENT,
                shape: StructuralTypeShape::PrimitiveScalar(u64_type),
                multiplicity: StructuralMultiplicity::Unrestricted,
                owns_linear_claim: false,
                no_code_affine_cleanup: true,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                quotient_carrier: None,
                scalar_restriction: None,
                requires: Vec::new(),
            },
            StructuralTypeDeclaration {
                id: view_type,
                identity: TerminalIdentityIndex::ABSENT,
                declaration_identity: TerminalIdentityIndex::ABSENT,
                shape: StructuralTypeShape::ElementView {
                    element: elem_type,
                    access: Some(StructuralAccess::MutableBorrow),
                },
                multiplicity: StructuralMultiplicity::Unrestricted,
                owns_linear_claim: false,
                no_code_affine_cleanup: true,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                quotient_carrier: None,
                scalar_restriction: None,
                requires: Vec::new(),
            },
        ]);
        let mut identities = terminal_psi::TerminalIdentityTableBuilder::default();
        let identity = identities.intern("test::Positive");
        module.identities = identities.build();
        let catalog = &mut module.types.scalar_qualifications;
        catalog.domains.push(ScalarDomainDeclaration {
            id: domain,
            semantic_domain: DomainSemanticId::new(1).unwrap(),
            identity,
            carrier: u64_type,
            predicate: None,
            establishment_routes: None,
            required_memberships: None,
            access_policy: None,
        });
        catalog.sets.push(ScalarQualificationSet {
            id: set,
            domains: vec![domain],
        });
        catalog.primitives.push(ScalarPrimitiveQualification {
            structural_type: elem_type,
            value_type: semantic_vocabulary::QualifiedScalarType {
                scalar_type: u64_type,
                qualifications: set,
            },
        });
        module
    }

    #[test]
    fn element_view_write_requires_matching_scalar_domain() {
        let valid = element_view_write_module(ScalarQualificationSetId::new(1));
        validate(&valid).expect("qualified scalar write into qualified element view");

        let invalid = element_view_write_module(ScalarQualificationSetId::ZERO);
        let err = validate(&invalid)
            .expect_err("unqualified scalar write into qualified element view must reject");
        assert!(
            matches!(
                err,
                ScalarQualificationError::MalformedMachine {
                    machine,
                    detail: "scalar element view write does not preserve its complete declared type",
                } if machine == valid.machines[0].id
            ),
            "unexpected error: {err:?}"
        );
    }

    #[test]
    fn validate_field_types_handles_target_sum_fields_and_rejects_mismatched_carriers() {
        use semantic_vocabulary::{
            DomainSemanticId, IntegerSign, IntegerType, ScalarDomainId, ScalarQualificationSetId,
            ScalarType, StructuralCaseId, StructuralFieldId, StructuralTypeId,
        };
        use terminal_psi::{
            BindingRelevance, LayoutApplicationId, ScalarDomainDeclaration,
            ScalarFieldQualification, ScalarQualificationSet, StructuralCaseDeclaration,
            StructuralFieldDeclaration, StructuralFieldType, StructuralMultiplicity,
            StructuralSumStorage, StructuralTypeDeclaration, StructuralTypeShape,
            TerminalIdentityIndex, TerminalModule,
        };

        let u32_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let domain = ScalarDomainId::new(1).unwrap();
        let set = ScalarQualificationSetId::new(1);
        let direct_field = StructuralFieldId::new(1).unwrap();
        let case_field = StructuralFieldId::new(2).unwrap();

        let make_module = |direct_scalar: ScalarType, case_scalar: ScalarType| {
            let mut module = TerminalModule::declarations();
            let mut identities = terminal_psi::TerminalIdentityTableBuilder::default();
            let domain_name = identities.intern("test::Qualified");
            module.identities = identities.build();
            module
                .types
                .structural_types
                .push(StructuralTypeDeclaration {
                    declaration_identity: Default::default(),
                    id: StructuralTypeId::new(1).unwrap(),
                    identity: TerminalIdentityIndex(1),
                    quotient_carrier: None,
                    owns_linear_claim: false,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    no_code_affine_cleanup: true,
                    descriptor_cleanup: false,
                    has_erased_lifetimes: false,
                    nominal_cleanup: None,
                    shape: StructuralTypeShape::TargetSum {
                        storage: StructuralSumStorage::Target(LayoutApplicationId(1)),
                        fields: vec![StructuralFieldDeclaration {
                            declaration_identity: Default::default(),
                            inline_carrier: None,
                            id: direct_field,
                            identity: TerminalIdentityIndex(2),
                            relevance: BindingRelevance::Relevant,
                            field_type: StructuralFieldType::Scalar(direct_scalar),
                            storage: None,
                        }],
                        cases: vec![StructuralCaseDeclaration {
                            declaration_identity: Default::default(),
                            id: StructuralCaseId::new(1).unwrap(),
                            identity: TerminalIdentityIndex(3),
                            fields: vec![StructuralFieldDeclaration {
                                declaration_identity: Default::default(),
                                inline_carrier: None,
                                id: case_field,
                                identity: TerminalIdentityIndex(4),
                                relevance: BindingRelevance::Relevant,
                                field_type: StructuralFieldType::Scalar(case_scalar),
                                storage: None,
                            }],
                        }],
                    },
                    scalar_restriction: None,
                    requires: Vec::new(),
                });
            let catalog = &mut module.types.scalar_qualifications;
            catalog.domains.push(ScalarDomainDeclaration {
                id: domain,
                semantic_domain: DomainSemanticId::new(1).unwrap(),
                identity: domain_name,
                carrier: u64_ty,
                predicate: None,
                establishment_routes: None,
                required_memberships: None,
                access_policy: None,
            });
            catalog.sets.push(ScalarQualificationSet {
                id: set,
                domains: vec![domain],
            });
            for field in [direct_field, case_field] {
                catalog.fields.push(ScalarFieldQualification {
                    field,
                    value_type: semantic_vocabulary::QualifiedScalarType {
                        scalar_type: u64_ty,
                        qualifications: set,
                    },
                });
            }
            module
        };

        validate_field_types(&make_module(u64_ty, u64_ty))
            .expect("matching TargetSum direct and case scalar qualifications pass");
        assert!(validate_field_types(&make_module(u32_ty, u64_ty)).is_err());
        assert!(validate_field_types(&make_module(u64_ty, u32_ty)).is_err());
    }

    #[test]
    fn zeroed_run_boundary_checks_scalar_domain_zero_admission() {
        use language_core::BindingRelevance;
        use semantic_vocabulary::{
            BoundaryCompletion, BoundaryMachineId, BoundaryRequirementKind, DomainSemanticId,
            IntegerSign, IntegerType, IntegerValue, QualifiedScalarType, ScalarDomainId,
            ScalarQualificationSetId, ScalarTerm, ScalarType, StructuralFieldId, StructuralTypeId,
        };
        use terminal_psi::{
            BoundaryDeclarationRole, BoundaryMachineDeclaration, BoundaryMachineResult,
            CheckedBoundaryCallable, CheckedBoundaryExecution, CheckedMachineDeclaration,
            NominalDeclarationIdentity, ScalarDomainDeclaration, ScalarDomainPredicate,
            ScalarFieldQualification, ScalarPrimitiveQualification, ScalarQualificationSet,
            StructuralFieldDeclaration, StructuralFieldType, StructuralMultiplicity,
            StructuralRecordStorage, StructuralTypeDeclaration, StructuralTypeShape,
            TerminalIdentityIndex, TerminalModule,
        };

        let u32_type = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
        let u32_scalar = ScalarType::Integer(u32_type);
        let zero_term = ScalarTerm::Integer {
            scalar_type: u32_type,
            value: IntegerValue::Unsigned(0u64.into()),
        };
        let subject = ScalarTerm::value(ValueId::FIRST, u32_scalar);
        let nonzero_pred = ScalarDomainPredicate {
            subject: ValueId::FIRST,
            proposition: Proposition::LessThan(zero_term.clone(), subject.clone()),
        };
        let nonneg_pred = ScalarDomainPredicate {
            subject: ValueId::FIRST,
            proposition: Proposition::LessOrEqual(zero_term, subject),
        };

        let make_module = |domains: Vec<ScalarDomainDeclaration>,
                           target_set: ScalarQualificationSetId,
                           on_primitive: bool| {
            let mut module = TerminalModule::for_entry(MachineId::new(1).unwrap());
            let mut identities = terminal_psi::TerminalIdentityTableBuilder::default();
            let elem_name = identities.intern("pkg::Elem");
            let field_name = identities.intern("value");
            let boundary_name = identities.intern("core::zeroed_run");
            let domain_name = identities.intern("pkg::ScalarDom");
            module.identities = identities.build();

            let elem_id = StructuralTypeId::new(1).unwrap();
            let field_id = StructuralFieldId::new(1).unwrap();
            let shape = if on_primitive {
                StructuralTypeShape::PrimitiveScalar(u32_scalar)
            } else {
                StructuralTypeShape::Record {
                    storage: StructuralRecordStorage::Packed,
                    fields: vec![StructuralFieldDeclaration {
                        declaration_identity: Default::default(),
                        id: field_id,
                        identity: field_name,
                        inline_carrier: None,
                        relevance: BindingRelevance::Relevant,
                        storage: None,
                        field_type: StructuralFieldType::Scalar(u32_scalar),
                    }],
                }
            };
            module
                .types
                .structural_types
                .push(StructuralTypeDeclaration {
                    declaration_identity: elem_name,
                    id: elem_id,
                    identity: elem_name,
                    quotient_carrier: None,
                    owns_linear_claim: false,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    no_code_affine_cleanup: true,
                    descriptor_cleanup: false,
                    has_erased_lifetimes: false,
                    nominal_cleanup: None,
                    scalar_restriction: None,
                    requires: Vec::new(),
                    shape,
                });
            let catalog = &mut module.types.scalar_qualifications;
            for mut dom in domains {
                dom.identity = domain_name;
                catalog.domains.push(dom);
            }
            catalog.sets.push(ScalarQualificationSet {
                id: target_set,
                domains: vec![catalog.domains.last().unwrap().id],
            });
            if on_primitive {
                catalog.primitives.push(ScalarPrimitiveQualification {
                    structural_type: elem_id,
                    value_type: QualifiedScalarType {
                        scalar_type: u32_scalar,
                        qualifications: target_set,
                    },
                });
            } else {
                catalog.fields.push(ScalarFieldQualification {
                    field: field_id,
                    value_type: QualifiedScalarType {
                        scalar_type: u32_scalar,
                        qualifications: target_set,
                    },
                });
            }
            module
                .interfaces
                .boundary_machines
                .push(BoundaryMachineDeclaration {
                    id: BoundaryMachineId::new(1).unwrap(),
                    declaration: Some(CheckedBoundaryCallable {
                        service_declaration: [0u8; 32],
                        source: CheckedMachineDeclaration {
                            crypto_round: None,
                            machine: NominalDeclarationIdentity::new(boundary_name),
                            state: NominalDeclarationIdentity::new(boundary_name),
                            semantic_declaration: boundary_name,
                            parameter_types: Vec::new(),
                            callable: boundary_name,
                            result_type: TerminalIdentityIndex::ABSENT,
                            contract: [0u8; 32],
                            published_may_suspend: false,
                            published_may_block: false,
                            specialization: None,
                        },
                        execution: CheckedBoundaryExecution::ZeroedRun { element: elem_id },
                        method_arguments: Vec::new(),
                    }),
                    numeric_intrinsic: None,
                    role: BoundaryDeclarationRole::Callable,
                    kind: BoundaryRequirementKind::Machine,
                    completion: BoundaryCompletion::NormalReturn,
                    unconditional_termination: true,
                    identity: boundary_name,
                    owner: NominalDeclarationIdentity::new(TerminalIdentityIndex::ABSENT),
                    attachment: None,
                    parameter_order: Vec::new(),
                    scalar_parameters: Vec::new(),
                    crash_routes: Vec::new(),
                    structural_parameters: Vec::new(),
                    result: BoundaryMachineResult::Unit,
                    result_reference_regions: Vec::new(),
                    result_lifetimes: None,
                    requires: Vec::new(),
                    normal_qualifications: Vec::new(),
                    scalar_domain_requirements: Vec::new(),
                    membership_requires: Vec::new(),
                    membership_ensures: Vec::new(),
                    scalar_requires: Vec::new(),
                    scalar_ensures: Vec::new(),
                    reference_outputs: Vec::new(),
                    program_local_root_introductions: Vec::new(),
                    content_guarantees: Vec::new(),
                    fixed_service_reach: Vec::new(),
                    service_reach_is_installation_bound: false,
                    owning_service: None,
                    published_service_ceiling: Vec::new(),
                    published_synchronous_entries: Vec::new(),
                });
            module
        };

        let dom = |raw: u64,
                   routes: Option<Vec<ScalarDomainEstablishmentRoute>>,
                   predicate: Option<ScalarDomainPredicate>,
                   required_memberships: Option<Vec<DomainSemanticId>>| {
            ScalarDomainDeclaration {
                id: ScalarDomainId::new(raw).unwrap(),
                semantic_domain: DomainSemanticId::new(raw).unwrap(),
                identity: TerminalIdentityIndex::ABSENT,
                carrier: u32_scalar,
                predicate,
                establishment_routes: routes,
                required_memberships,
                access_policy: None,
            }
        };

        let set1 = ScalarQualificationSetId::new(1);
        let check = |module: &TerminalModule| {
            let types = crate::descriptor_lifetimes::StructuralTypeIndex::new(
                &module.types.structural_types,
            );
            validate_transfers(module, &types)
        };

        // Unrouted record-field marker domain and zero-admitting primitive predicate
        // (x >= 0) with known empty prerequisites pass.
        check(&make_module(
            vec![dom(1, None, None, Some(Vec::new()))],
            set1,
            false,
        ))
        .expect("plain unrouted scalar domain admits zeroed run");
        check(&make_module(
            vec![dom(1, None, Some(nonneg_pred), Some(Vec::new()))],
            set1,
            true,
        ))
        .expect("zero-admitting primitive predicate admits zeroed run");

        let expect_zeroed_run_rejected = |module: TerminalModule| {
            let err = check(&module).expect_err("expected zeroed-run scalar check to reject");
            assert!(
                matches!(
                    err,
                    ScalarQualificationError::MalformedStructuralFoundation(
                        "zeroed-run initialization cannot satisfy its element's scalar domains"
                    )
                ),
                "unexpected error: {err:?}"
            );
        };

        // Opaque prerequisites (`None`), closed routes (`Some(vec![])`), inherited
        // closed-route parent, and primitive-level non-zero predicate (`x > 0`) are
        // all rejected specifically by the zeroed-run check.
        expect_zeroed_run_rejected(make_module(vec![dom(1, None, None, None)], set1, false));
        expect_zeroed_run_rejected(make_module(
            vec![dom(1, Some(Vec::new()), None, Some(Vec::new()))],
            set1,
            false,
        ));
        expect_zeroed_run_rejected(make_module(
            vec![
                dom(1, Some(Vec::new()), None, Some(Vec::new())),
                dom(2, None, None, Some(vec![DomainSemanticId::new(1).unwrap()])),
            ],
            set1,
            false,
        ));
        expect_zeroed_run_rejected(make_module(
            vec![dom(1, None, Some(nonzero_pred), Some(Vec::new()))],
            set1,
            true,
        ));
    }
}
