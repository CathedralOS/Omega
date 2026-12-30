// Rebases contract formal and normal-result membership rows onto actual call-site values and storage locations, and builds per-operation membership events.

use super::*;

/// Rebase an exact formal or normal result onto one actual value or storage path.
#[derive(Clone)]
pub(super) enum SubjectBinding {
    Unit,
    Scalar {
        formal: ValueId,
        carrier: ScalarType,
        actual: ValueId,
    },
    Structural {
        formal: PlaceId,
        carrier: StructuralTypeId,
        actual: DescriptorLocation,
    },
}

impl SubjectBinding {
    pub(super) fn membership(
        &self,
        module: &TerminalModule,
        type_index: &StructuralTypeIndex<'_>,
        machine: Option<MachineId>,
        row: &RuntimeDomainMembership,
    ) -> Judged<Fact> {
        let invalid = || {
            unavailable(
                machine,
                "routed membership does not match its declared subject and carrier",
            )
        };
        let location =
            |root, path: &[semantic_vocabulary::CanonicalStructuralPathSegment], version| {
                let Self::Structural {
                    formal,
                    carrier,
                    actual,
                } = self
                else {
                    return Err(invalid());
                };
                if root != *formal || version != ContentPlaceVersion::Current {
                    return Err(invalid());
                }
                let selected = type_index
                    .canonical_descriptor_location(*formal, *carrier, path)
                    .ok_or_else(|| {
                        unavailable(
                            machine,
                            "routed membership projection has no exact carrier path",
                        )
                    })?;
                selected
                    .transported(&DescriptorLocation::whole(*formal), actual)
                    .ok_or_else(invalid)
            };
        match row {
            RuntimeDomainMembership::Scalar {
                subject: ScalarTerm::Value { id, scalar_type },
                domain,
            } => {
                let Self::Scalar {
                    formal,
                    carrier,
                    actual,
                } = self
                else {
                    return Err(invalid());
                };
                let declared = crate::scalar_qualifications::scalar_domain(module, *domain)
                    .ok_or_else(|| {
                        unavailable(machine, "routed membership names an absent scalar domain")
                    })?;
                if id != formal || scalar_type != carrier || declared.carrier != *carrier {
                    return Err(invalid());
                }
                Ok(Fact {
                    subject: Subject::Value(*actual),
                    domain: Domain::Scalar(*domain),
                })
            }
            RuntimeDomainMembership::Scalar { subject, domain } => {
                let (root, path, version) = match subject {
                    ScalarTerm::BooleanField {
                        root,
                        path,
                        version,
                        ..
                    }
                    | ScalarTerm::IntegerField {
                        root,
                        path,
                        version,
                        ..
                    }
                    | ScalarTerm::IeeeFloatField {
                        root,
                        path,
                        version,
                        ..
                    } => (*root, path, *version),
                    _ => return Err(invalid()),
                };
                let Self::Structural { carrier, .. } = self else {
                    return Err(invalid());
                };
                let declared = crate::scalar_qualifications::scalar_domain(module, *domain)
                    .ok_or_else(|| {
                        unavailable(machine, "routed membership names an absent scalar domain")
                    })?;
                if declared.carrier != subject.scalar_type()
                    || crate::canonical_primitive_read_type(type_index, *carrier, path)
                        != Some(subject.scalar_type())
                {
                    return Err(invalid());
                }
                Ok(Fact {
                    subject: Subject::Storage {
                        version,
                        location: location(root, path, version)?,
                    },
                    domain: Domain::Scalar(*domain),
                })
            }
            RuntimeDomainMembership::Structural {
                root,
                path,
                version,
                domain,
            } => {
                let Self::Structural { carrier, .. } = self else {
                    return Err(invalid());
                };
                let declared = module.structural_domain(*domain).ok_or_else(|| {
                    unavailable(
                        machine,
                        "routed membership names an absent structural domain",
                    )
                })?;
                if crate::canonical_structural_path_tip(type_index, *carrier, path)
                    .map(|row| row.id)
                    != Some(declared.carrier)
                {
                    return Err(invalid());
                }
                Ok(Fact {
                    subject: Subject::Storage {
                        version: *version,
                        location: location(*root, path, *version)?,
                    },
                    domain: Domain::Structural(*domain),
                })
            }
        }
    }
}

/// A normal-return guarantee can name the result or the same argument after
/// the call. Its retained ID selects the subject before any ID substitution.
pub(super) fn is_result_subject(result: &SubjectBinding, row: &RuntimeDomainMembership) -> bool {
    match (result, row) {
        (
            SubjectBinding::Scalar { formal, .. },
            RuntimeDomainMembership::Scalar {
                subject: ScalarTerm::Value { id, .. },
                ..
            },
        ) => formal == id,
        (
            SubjectBinding::Structural { formal, .. },
            RuntimeDomainMembership::Structural { root, .. }
            | RuntimeDomainMembership::Scalar {
                subject:
                    ScalarTerm::BooleanField { root, .. }
                    | ScalarTerm::IntegerField { root, .. }
                    | ScalarTerm::IeeeFloatField { root, .. },
                ..
            },
        ) => formal == root,
        _ => false,
    }
}

pub(super) struct NormalSubjects<'a> {
    pub(super) values: &'a [ValueDeclaration],
    pub(super) places: &'a [StructuralParameterDeclaration],
    pub(super) result: SubjectBinding,
}

impl NormalSubjects<'_> {
    pub(super) fn binding(
        &self,
        type_index: &StructuralTypeIndex<'_>,
        row: &RuntimeDomainMembership,
        arguments: Option<inputs::Arguments<'_>>,
    ) -> Judged<SubjectBinding> {
        if is_result_subject(&self.result, row) {
            Ok(self.result.clone())
        } else {
            inputs::formal_binding(type_index, self.values, self.places, row, arguments)
                .map(|(_, _, binding)| binding)
        }
    }

    pub(super) fn validate<'a>(
        &self,
        module: &TerminalModule,
        type_index: &StructuralTypeIndex<'_>,
        machine: Option<MachineId>,
        rows: &[RuntimeDomainMembership],
        clauses: impl Clone + Iterator<Item = &'a semantic_vocabulary::Proposition>,
    ) -> Judged<()> {
        validate_roster(machine, rows)?;
        for row in rows {
            let binding = self.binding(type_index, row, None)?;
            binding.membership(module, type_index, machine, row)?;
            validate_predicates(
                module,
                machine,
                &binding,
                std::slice::from_ref(row),
                clauses.clone(),
            )?;
        }
        Ok(())
    }
}

pub(super) fn scalar_declarations(
    module: &TerminalModule,
    values: &[ValueDeclaration],
) -> Judged<Vec<Fact>> {
    let mut facts = Vec::new();
    for value in values {
        let domains =
            crate::scalar_qualifications::qualification_domains(module, value.qualifications)
                .ok_or_else(|| {
                    unavailable(
                        None,
                        "membership source lost its declared scalar domain set",
                    )
                })?;
        facts.extend(domains.iter().map(|domain| Fact {
            subject: Subject::Value(value.id),
            domain: Domain::Scalar(*domain),
        }));
    }
    Ok(facts)
}

fn append_structural_declaration(
    type_index: &StructuralTypeIndex<'_>,
    machine: Option<MachineId>,
    root: PlaceId,
    type_id: StructuralTypeId,
    whole: &[StructuralDomainId],
    projected: &[StructuralPathQualification],
    facts: &mut Vec<Fact>,
) -> Judged<()> {
    facts.extend(whole.iter().map(|domain| Fact {
        subject: Subject::Storage {
            version: ContentPlaceVersion::Current,
            location: DescriptorLocation::whole(root),
        },
        domain: Domain::Structural(*domain),
    }));
    for row in projected {
        // An all-elements default is not an observation of one concrete
        // element. Its existing default-domain judgment remains responsible
        // for indexed uses and restoration.
        if row
            .path
            .iter()
            .any(|step| matches!(step, terminal_psi::StructuralPathSegment::AllElements))
        {
            continue;
        }
        facts.push(Fact {
            subject: Subject::Storage {
                version: ContentPlaceVersion::Current,
                location: type_index
                    .descriptor_location(root, type_id, &row.path, None)
                    .ok_or_else(|| {
                        unavailable(
                            machine,
                            "declared membership lost its concrete structural path",
                        )
                    })?,
            },
            domain: Domain::Structural(row.domain),
        });
    }
    Ok(())
}

pub(super) fn structural_declaration(
    type_index: &StructuralTypeIndex<'_>,
    machine: Option<MachineId>,
    root: PlaceId,
    type_id: StructuralTypeId,
    whole: &[StructuralDomainId],
    projected: &[StructuralPathQualification],
) -> Judged<Vec<Fact>> {
    let mut facts = Vec::with_capacity(whole.len() + projected.len());
    append_structural_declaration(
        type_index, machine, root, type_id, whole, projected, &mut facts,
    )?;
    Ok(facts)
}

pub(super) fn parameter_declarations(
    type_index: &StructuralTypeIndex<'_>,
    machine: MachineId,
    parameters: &[StructuralParameterDeclaration],
) -> Judged<Vec<Fact>> {
    let mut facts = Vec::new();
    for parameter in parameters {
        append_structural_declaration(
            type_index,
            Some(machine),
            parameter.place,
            parameter.structural_type,
            &parameter.qualifications,
            &parameter.projected_qualifications,
            &mut facts,
        )?;
    }
    Ok(facts)
}

fn call_contract_parts(
    module: &TerminalModule,
    type_index: &StructuralTypeIndex<'_>,
    machine: &TerminalMachine,
    declared: Option<terminal_psi::ModuleInvocationInputs<'_, TargetMachineCallable>>,
    callable: Option<terminal_psi::CallableInvocationInputs<'_>>,
    actual_result: Option<SubjectBinding>,
    include_premises: bool,
) -> Judged<Option<(Vec<Fact>, Vec<Fact>, Vec<Fact>)>> {
    let produce = |values: &[ValueDeclaration],
                   places: &[StructuralParameterDeclaration],
                   formal: SubjectBinding,
                   rows: &[RuntimeDomainMembership],
                   args: Option<inputs::Arguments<'_>>|
     -> Judged<Vec<Fact>> {
        let Some(actual) = &actual_result else {
            return Ok(Vec::new());
        };
        if rows.is_empty() {
            return Ok(Vec::new());
        }
        let subjects = NormalSubjects {
            values,
            places,
            result: bind_result(Some(machine.id), formal, actual)?,
        };
        rows.iter()
            .map(|row| {
                subjects.binding(type_index, row, args)?.membership(
                    module,
                    type_index,
                    Some(machine.id),
                    row,
                )
            })
            .collect()
    };
    let parts = if let Some(call) = declared {
        let arguments = Some(inputs::Arguments {
            machine,
            values: call.arguments,
            places: call.structural_arguments,
        });
        match call.callee {
            TargetMachineCallable::Machine(callee) => {
                let header = module
                    .invocation_machine_contract(callee, call.required_contract)
                    .ok_or_else(|| {
                        unavailable(
                            machine.id,
                            "membership call lost its exact selected contract",
                        )
                    })?;
                let mut produced = produce(
                    &header.parameters,
                    &header.structural_parameters,
                    result_binding(&header.result),
                    &header.membership_ensures,
                    arguments,
                )?;
                // A checked machine cannot return normally without restoring
                // every `@mutable` parameter's declared qualifications and
                // qualified field invariants on the borrowed argument.
                if actual_result.is_some() {
                    let mut full_path = Vec::new();
                    for (formal, actual) in header
                        .structural_parameters
                        .iter()
                        .zip(call.structural_arguments)
                    {
                        if formal.access != terminal_psi::StructuralAccess::MutableBorrow
                            || actual.access != terminal_psi::StructuralAccess::MutableBorrow
                            || (formal.qualifications.is_empty()
                                && formal.projected_qualifications.is_empty())
                        {
                            continue;
                        }
                        let Some(root_type) = machine.structural_place_type(actual.place) else {
                            continue;
                        };
                        if !formal.qualifications.is_empty() {
                            let Some(base) = type_index.descriptor_location(
                                actual.place,
                                root_type,
                                &actual.path,
                                None,
                            ) else {
                                continue;
                            };
                            for domain in &formal.qualifications {
                                produced.push(Fact {
                                    subject: Subject::Storage {
                                        version: ContentPlaceVersion::Current,
                                        location: base.clone(),
                                    },
                                    domain: Domain::Structural(*domain),
                                });
                            }
                        }
                        if !formal.projected_qualifications.is_empty() {
                            full_path.clear();
                            full_path.extend_from_slice(&actual.path);
                            let base_len = full_path.len();
                            for row in &formal.projected_qualifications {
                                if row.path.iter().any(|step| {
                                    matches!(step, terminal_psi::StructuralPathSegment::AllElements)
                                }) {
                                    continue;
                                }
                                full_path.truncate(base_len);
                                full_path.extend_from_slice(&row.path);
                                let Some(location) = type_index.descriptor_location(
                                    actual.place,
                                    root_type,
                                    &full_path,
                                    None,
                                ) else {
                                    continue;
                                };
                                produced.push(Fact {
                                    subject: Subject::Storage {
                                        version: ContentPlaceVersion::Current,
                                        location,
                                    },
                                    domain: Domain::Structural(row.domain),
                                });
                            }
                        }
                    }
                }
                let required = inputs::of_contract(module, type_index, header, arguments)?;
                let premises = if include_premises {
                    inputs::premises_of_contract(module, type_index, header, arguments)?
                } else {
                    Vec::new()
                };
                (required, premises, produced)
            }
            TargetMachineCallable::Boundary(callee) => {
                let boundary = module.boundary_machine(callee).ok_or_else(|| {
                    unavailable(machine.id, "membership call lost its boundary declaration")
                })?;
                (
                    inputs::of_boundary(module, type_index, boundary, arguments)?,
                    Vec::new(),
                    if boundary.membership_ensures.is_empty() || actual_result.is_none() {
                        Vec::new()
                    } else {
                        let values = boundary.scalar_contract_parameters().ok_or_else(|| {
                            unavailable(machine.id, "normal membership lost its boundary formals")
                        })?;
                        produce(
                            &values,
                            &boundary.structural_parameters,
                            boundary_binding(Some(machine.id), boundary)?,
                            &boundary.membership_ensures,
                            arguments,
                        )?
                    },
                )
            }
        }
    } else if let Some(call) = callable {
        let contract = module
            .execution
            .callables
            .contract(call.contract)
            .ok_or_else(|| {
                unavailable(
                    machine.id,
                    "membership call lost its exact callable contract",
                )
            })?;
        let arguments = Some(inputs::Arguments {
            machine,
            values: call.arguments,
            places: call.structural_arguments,
        });
        let required = inputs::of_contract(module, type_index, &contract.proof, arguments)?;
        let produced = produce(
            &contract.proof.parameters,
            &contract.proof.structural_parameters,
            result_binding(&contract.proof_result),
            &contract.proof.membership_ensures,
            arguments,
        )?;
        let premises = if include_premises {
            inputs::premises_of_contract(module, type_index, &contract.proof, arguments)?
        } else {
            Vec::new()
        };
        (required, premises, produced)
    } else {
        return Ok(None);
    };
    Ok(Some(parts))
}

pub(super) fn call_contract(
    module: &TerminalModule,
    type_index: &StructuralTypeIndex<'_>,
    machine: &TerminalMachine,
    declared: Option<terminal_psi::ModuleInvocationInputs<'_, TargetMachineCallable>>,
    callable: Option<terminal_psi::CallableInvocationInputs<'_>>,
    actual_result: Option<SubjectBinding>,
) -> Judged<Option<(Vec<Fact>, Vec<Fact>)>> {
    Ok(call_contract_parts(
        module,
        type_index,
        machine,
        declared,
        callable,
        actual_result,
        false,
    )?
    .map(|(required, _, produced)| (required, produced)))
}

/// The callee's progress premises at one call, bound to its actual
/// arguments (termination.md, "Opaque progress profiles"). A boundary
/// declaration publishes none.
pub(super) fn call_premises(
    module: &TerminalModule,
    type_index: &StructuralTypeIndex<'_>,
    machine: &TerminalMachine,
    declared: Option<terminal_psi::ModuleInvocationInputs<'_, TargetMachineCallable>>,
    callable: Option<terminal_psi::CallableInvocationInputs<'_>>,
) -> Judged<Vec<Fact>> {
    if let Some(call) = declared {
        let TargetMachineCallable::Machine(callee) = call.callee else {
            return Ok(Vec::new());
        };
        let header = module
            .invocation_machine_contract(callee, call.required_contract)
            .ok_or_else(|| {
                unavailable(machine.id, "progress call lost its exact selected contract")
            })?;
        return inputs::premises_of_contract(
            module,
            type_index,
            header,
            Some(inputs::Arguments {
                machine,
                values: call.arguments,
                places: call.structural_arguments,
            }),
        );
    }
    if let Some(call) = callable {
        let contract = module
            .execution
            .callables
            .contract(call.contract)
            .ok_or_else(|| {
                unavailable(machine.id, "progress call lost its exact callable contract")
            })?;
        return inputs::premises_of_contract(
            module,
            type_index,
            &contract.proof,
            Some(inputs::Arguments {
                machine,
                values: call.arguments,
                places: call.structural_arguments,
            }),
        );
    }
    Ok(Vec::new())
}

#[derive(Default)]
pub(super) struct Event {
    pub(super) required: Vec<(CallSite, Fact)>, // Input memberships the caller must already prove at this cut.
    /// Progress premises the callee's termination promise depends on.
    pub(super) premises: Vec<(CallSite, Fact)>,
    pub(super) produced: Vec<Fact>, // Normal-return and restored `@mutable` parameter memberships introduced on outgoing edges.
    pub(super) declared: Vec<Fact>, // Declared result-type memberships introduced on outgoing edges.
}

pub(super) fn operation_event(
    module: &TerminalModule,
    type_index: &StructuralTypeIndex<'_>,
    machine: &TerminalMachine,
    operation: &Operation,
) -> Judged<Event> {
    let declared = match &operation.result {
        OperationResult::Unit => Vec::new(),
        OperationResult::Scalar(value) => scalar_declarations(module, std::slice::from_ref(value))?,
        OperationResult::Structural(value) => structural_declaration(
            type_index,
            Some(machine.id),
            value.place,
            value.structural_type,
            &value.qualifications,
            &value.projected_qualifications,
        )?,
    };
    let declared_call = operation.declared_invocation();
    let callable_call = operation.kind.callable_invocation();
    if declared_call.is_none() && callable_call.is_none() {
        return Ok(Event {
            required: Vec::new(),
            premises: Vec::new(),
            produced: Vec::new(),
            declared,
        });
    }
    let actual = match &operation.result {
        OperationResult::Unit => SubjectBinding::Unit,
        OperationResult::Scalar(value) => SubjectBinding::Scalar {
            formal: value.id,
            carrier: value.scalar_type,
            actual: value.id,
        },
        OperationResult::Structural(value) => SubjectBinding::Structural {
            formal: value.place,
            carrier: value.structural_type,
            actual: DescriptorLocation::whole(value.place),
        },
    };
    let (required, premises, produced) = call_contract_parts(
        module,
        type_index,
        machine,
        declared_call,
        callable_call,
        Some(actual),
        true,
    )?
    .unwrap_or_default();
    Ok(Event {
        required: required
            .into_iter()
            .map(|fact| (CallSite::Operation(operation.id), fact))
            .collect(),
        premises: premises
            .into_iter()
            .map(|fact| (CallSite::Operation(operation.id), fact))
            .collect(),
        produced,
        declared,
    })
}

pub(super) fn result_binding(result: &terminal_psi::TerminalMachineResult) -> SubjectBinding {
    match result {
        terminal_psi::TerminalMachineResult::Unit => SubjectBinding::Unit,
        terminal_psi::TerminalMachineResult::Scalar(result) => SubjectBinding::Scalar {
            formal: result.id,
            carrier: result.scalar_type,
            actual: result.id,
        },
        terminal_psi::TerminalMachineResult::Structural(result) => SubjectBinding::Structural {
            formal: result.place,
            carrier: result.structural_type,
            actual: DescriptorLocation::whole(result.place),
        },
    }
}

pub(super) fn bind_result(
    machine: Option<MachineId>,
    formal: SubjectBinding,
    actual: &SubjectBinding,
) -> Judged<SubjectBinding> {
    Ok(match (formal, actual) {
        (SubjectBinding::Unit, SubjectBinding::Unit) => SubjectBinding::Unit,
        (
            SubjectBinding::Scalar {
                formal, carrier, ..
            },
            SubjectBinding::Scalar {
                carrier: actual_type,
                actual,
                ..
            },
        ) if carrier == *actual_type => SubjectBinding::Scalar {
            formal,
            carrier,
            actual: *actual,
        },
        (
            SubjectBinding::Structural {
                formal, carrier, ..
            },
            SubjectBinding::Structural {
                carrier: actual_type,
                actual,
                ..
            },
        ) if carrier == *actual_type => SubjectBinding::Structural {
            formal,
            carrier,
            actual: actual.clone(),
        },
        _ => {
            return Err(unavailable(
                machine,
                "membership contract result differs from its checked realization",
            ));
        }
    })
}
