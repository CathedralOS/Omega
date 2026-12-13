use super::*;

pub(crate) fn bind_arguments(
    parameters: &[terminal_psi::ValueDeclaration],
    arguments: &[TerminalScalarValue],
    account: Option<&EvaluationInvocationAccount>,
) -> Result<crate::storage::scalar_slots::ScalarSlots, TerminalInterpretError> {
    bind_arguments_with_slab(parameters, arguments, account, None)
}

pub(crate) fn bind_arguments_with_slab(
    parameters: &[terminal_psi::ValueDeclaration],
    arguments: &[TerminalScalarValue],
    account: Option<&EvaluationInvocationAccount>,
    recycled_slab: Option<Vec<Option<TerminalScalarValue>>>,
) -> Result<crate::storage::scalar_slots::ScalarSlots, TerminalInterpretError> {
    if arguments.len() != parameters.len() {
        return Err(TerminalInterpretError::ArgumentCount {
            expected: parameters.len(),
            actual: arguments.len(),
        });
    }
    let mut values = match recycled_slab {
        Some(slab) => crate::storage::scalar_slots::ScalarSlots::with_recycled_slab(account, slab),
        None => crate::storage::scalar_slots::ScalarSlots::new(account),
    };
    for (parameter, argument) in parameters.iter().zip(arguments) {
        if parameter.scalar_type != argument.scalar_type() {
            return Err(TerminalInterpretError::ArgumentType {
                value: parameter.id,
                expected: parameter.scalar_type,
                actual: argument.scalar_type(),
            });
        }
        if let TerminalScalarValue::Integer { scalar_type, value } = argument
            && !scalar_type.admits(*value)
        {
            return Err(TerminalInterpretError::ArgumentIntegerOutsideType {
                value: parameter.id,
            });
        }
        values.insert(parameter.id, argument.clone())?;
    }
    Ok(values)
}

pub(crate) fn bind_sparse_arguments(
    parameters: &[terminal_psi::ValueDeclaration],
    arguments: &[TerminalScalarValue],
    account: Option<&EvaluationInvocationAccount>,
) -> Result<crate::storage::scalar_slots::SparseScalarBindings, TerminalInterpretError> {
    if arguments.len() != parameters.len() {
        return Err(TerminalInterpretError::ArgumentCount {
            expected: parameters.len(),
            actual: arguments.len(),
        });
    }
    let mut values = crate::storage::scalar_slots::SparseScalarBindings::with_capacity(
        parameters.len(),
        account,
    );
    for (parameter, argument) in parameters.iter().zip(arguments) {
        if parameter.scalar_type != argument.scalar_type() {
            return Err(TerminalInterpretError::ArgumentType {
                value: parameter.id,
                expected: parameter.scalar_type,
                actual: argument.scalar_type(),
            });
        }
        if let TerminalScalarValue::Integer { scalar_type, value } = argument
            && !scalar_type.admits(*value)
        {
            return Err(TerminalInterpretError::ArgumentIntegerOutsideType {
                value: parameter.id,
            });
        }
        values.push(parameter.id, argument.clone())?;
    }
    Ok(values)
}

pub(crate) fn bind_boundary_arguments(
    parameters: &[ScalarType],
    arguments: &[TerminalScalarValue],
) -> Result<(), TerminalInterpretError> {
    if arguments.len() != parameters.len()
        || parameters
            .iter()
            .zip(arguments)
            .any(|(parameter, argument)| *parameter != argument.scalar_type())
    {
        return Err(malformed());
    }
    Ok(())
}

pub(crate) fn bind_active_structural_arguments(
    parameters: &[StructuralParameterDeclaration],
    arguments: &[TerminalStructuralValue],
    types: &crate::embedding::program::ProgramDeclarations<'_, StructuralTypeDeclaration>,
    cases: &impl CaseSelections,
    account: Option<&EvaluationInvocationAccount>,
) -> Result<RuntimeRows<PlaceId, TerminalStructuralValue>, TerminalInterpretError> {
    let active = active_structural_parameters(parameters, arguments, &|argument_index, rows| {
        crate::boundary::structural_inputs::case_membership::active_projected_qualifications(
            types,
            &arguments[argument_index],
            cases,
            rows,
        )
    })?;
    bind_structural_arguments(&active, arguments, account)
}

#[derive(Default)]
pub(crate) struct StructuralArgumentProvenance<'a> {
    pub(crate) parameter: Option<&'a StructuralParameterDeclaration>,
    pub(crate) reference_projection: Option<StructuralRuntimePlace>,
}

pub(crate) struct StructuralArgumentSources<'a, 'program> {
    pub(crate) arguments: &'a [StructuralArgument],
    pub(crate) provenance: &'a [StructuralArgumentProvenance<'program>],
}

impl crate::engine::execution::TerminalExecution<'_> {
    pub(crate) fn structural_argument_provenance(
        &self,
        arguments: &[StructuralArgument],
    ) -> Result<Vec<StructuralArgumentProvenance<'_>>, TerminalInterpretError> {
        arguments
            .iter()
            .map(|argument| {
                let reference_projection = if argument.access != StructuralAccess::Owned
                    && argument.path.contains(&StructuralPathSegment::Referent)
                {
                    self.resolve_reference_storage_projection(
                        self.structural_value(argument.place)?,
                        &argument.path,
                        argument.access,
                    )?
                    .map(|projection| StructuralRuntimePlace::from(&projection.value))
                } else {
                    None
                };
                Ok(StructuralArgumentProvenance {
                    parameter: self.owned_block_source(argument.place),
                    reference_projection,
                })
            })
            .collect()
    }
}

pub(crate) fn bind_active_retained_arguments(
    parameters: &[StructuralParameterDeclaration],
    sources: &[terminal_psi::StructuralArgument],
    arguments: &[TerminalStructuralValue],
    provenance: &[StructuralArgumentProvenance<'_>],
    active_qualifications: &impl Fn(
        usize,
        &[terminal_psi::StructuralPathQualification],
    ) -> Result<
        Vec<terminal_psi::StructuralPathQualification>,
        TerminalInterpretError,
    >,
    types: &crate::embedding::program::ProgramDeclarations<'_, StructuralTypeDeclaration>,
    account: Option<&EvaluationInvocationAccount>,
) -> Result<RuntimeRows<PlaceId, TerminalStructuralValue>, TerminalInterpretError> {
    if sources.len() != parameters.len() || provenance.len() != parameters.len() {
        return Err(malformed());
    }
    let active = active_structural_parameters(parameters, arguments, active_qualifications)?;
    bind_existing_structural_places(
        &active,
        arguments,
        sources,
        provenance,
        Some(types),
        account,
    )
}

fn active_structural_parameters(
    parameters: &[StructuralParameterDeclaration],
    arguments: &[TerminalStructuralValue],
    active_qualifications: &impl Fn(
        usize,
        &[terminal_psi::StructuralPathQualification],
    ) -> Result<
        Vec<terminal_psi::StructuralPathQualification>,
        TerminalInterpretError,
    >,
) -> Result<Vec<StructuralParameterDeclaration>, TerminalInterpretError> {
    if parameters.len() != arguments.len() {
        return Err(TerminalInterpretError::StructuralArgumentCount {
            expected: parameters.len(),
            actual: arguments.len(),
        });
    }
    let mut active_parameters = parameters.to_vec();
    for (argument_index, parameter) in active_parameters.iter_mut().enumerate() {
        parameter.projected_qualifications =
            active_qualifications(argument_index, &parameter.projected_qualifications)?;
    }
    Ok(active_parameters)
}

pub(crate) fn bind_structural_arguments(
    parameters: &[StructuralParameterDeclaration],
    arguments: &[TerminalStructuralValue],
    account: Option<&EvaluationInvocationAccount>,
) -> Result<RuntimeRows<PlaceId, TerminalStructuralValue>, TerminalInterpretError> {
    bind_existing_structural_places(parameters, arguments, &[], &[], None, account)
}

fn retains_source_lender(
    parameters: &[StructuralParameterDeclaration],
    arguments: &[TerminalStructuralValue],
    sources: &[terminal_psi::StructuralArgument],
    provenance: &[StructuralArgumentProvenance<'_>],
    types: Option<&crate::embedding::program::ProgramDeclarations<'_, StructuralTypeDeclaration>>,
    first: usize,
    second: usize,
) -> bool {
    for (lender, child) in [(first, second), (second, first)] {
        if parameters[child].access == StructuralAccess::Owned {
            continue;
        }
        let (Some(lender_source), Some(child_source)) = (sources.get(lender), sources.get(child))
        else {
            continue;
        };
        let lender_parameter = provenance.get(lender).and_then(|source| source.parameter);
        let retained_mutable = parameters[lender].access == StructuralAccess::MutableBorrow;
        let lender_access = match parameters[lender].access {
            StructuralAccess::MutableBorrow
                if parameters[lender].multiplicity == StructuralMultiplicity::Unrestricted
                    && lender_source.access == StructuralAccess::MutableBorrow =>
            {
                let Some(types) = types else { continue };
                let Some(source_parameter) = lender_parameter.filter(|parameter| {
                    parameter.access == StructuralAccess::MutableBorrow
                        && parameter.multiplicity == StructuralMultiplicity::Unrestricted
                }) else {
                    continue;
                };
                let Some(suffix) = arguments[child]
                    .path
                    .strip_prefix(arguments[lender].path.as_slice())
                else {
                    continue;
                };
                if suffix.is_empty()
                    || !suffix.iter().any(|segment| {
                        !matches!(segment, StructuralPathSegment::RepresentationView { .. })
                    })
                    || !terminal_semantics::projection_stays_in_inline_storage(
                        types,
                        arguments[lender].structural_type,
                        suffix,
                    )
                    || !terminal_semantics::projection_stays_in_inline_storage(
                        types,
                        source_parameter.structural_type,
                        &lender_source.path,
                    )
                {
                    continue;
                }
                StructuralAccess::MutableBorrow
            }
            StructuralAccess::Owned
                if parameters[lender].multiplicity == StructuralMultiplicity::Affine
                    && lender_source.access == StructuralAccess::Owned =>
            {
                StructuralAccess::Owned
            }
            StructuralAccess::SharedBorrow
                if lender_source.access == StructuralAccess::SharedBorrow =>
            {
                match lender_parameter {
                    Some(parameter)
                        if parameter.access == StructuralAccess::MutableBorrow
                            && parameter.multiplicity == StructuralMultiplicity::Unrestricted =>
                    {
                        StructuralAccess::MutableBorrow
                    }
                    Some(parameter)
                        if parameter.access == StructuralAccess::Owned
                            && parameter.multiplicity == StructuralMultiplicity::Affine =>
                    {
                        StructuralAccess::Owned
                    }
                    _ => continue,
                }
            }
            _ => continue,
        };
        if (!retained_mutable && !lender_source.path.is_empty())
            || !arguments[child].path.starts_with(&arguments[lender].path)
            || child_source.access != parameters[child].access
            || !crate::storage::reference::access_covers(lender_access, parameters[child].access)
        {
            continue;
        }
        let resolved_reference = provenance
            .get(child)
            .and_then(|source| source.reference_projection.as_ref())
            .is_some_and(|source| *source == StructuralRuntimePlace::from(&arguments[child]));
        let forwarded_parameter = lender_parameter.is_some_and(|source| {
            source.access == lender_access
                && (source.access != StructuralAccess::Owned
                    || source.multiplicity == StructuralMultiplicity::Affine)
        }) && provenance
            .get(child)
            .and_then(|source| source.parameter)
            .is_some_and(|source| {
                source.access != StructuralAccess::Owned
                    && source.multiplicity == StructuralMultiplicity::Unrestricted
                    && crate::storage::reference::access_covers(source.access, child_source.access)
            });
        if lender_source.place == child_source.place || resolved_reference || forwarded_parameter {
            return true;
        }
    }
    false
}

fn bind_existing_structural_places(
    parameters: &[StructuralParameterDeclaration],
    arguments: &[TerminalStructuralValue],
    sources: &[terminal_psi::StructuralArgument],
    provenance: &[StructuralArgumentProvenance<'_>],
    types: Option<&crate::embedding::program::ProgramDeclarations<'_, StructuralTypeDeclaration>>,
    account: Option<&EvaluationInvocationAccount>,
) -> Result<RuntimeRows<PlaceId, TerminalStructuralValue>, TerminalInterpretError> {
    if arguments.len() != parameters.len() {
        return Err(TerminalInterpretError::StructuralArgumentCount {
            expected: parameters.len(),
            actual: arguments.len(),
        });
    }
    let mut values = RuntimeRows::new(account);
    for (argument_index, (parameter, argument)) in parameters.iter().zip(arguments).enumerate() {
        if argument
            .qualifications
            .windows(2)
            .any(|pair| pair[0] >= pair[1])
            || argument
                .projected_qualifications
                .windows(2)
                .any(|pair| pair[0] >= pair[1])
        {
            return Err(TerminalInterpretError::StructuralQualificationsNonCanonical);
        }
        if parameter.structural_type != argument.structural_type {
            return Err(TerminalInterpretError::StructuralArgumentType {
                place: parameter.place,
                expected: parameter.structural_type,
                actual: argument.structural_type,
            });
        }
        if parameter
            .qualifications
            .iter()
            .any(|domain| !argument.qualifications.contains(domain))
            || parameter
                .projected_qualifications
                .iter()
                .any(|row| !argument.projected_qualifications.contains(row))
        {
            return Err(TerminalInterpretError::StructuralQualificationMissing(
                parameter.place,
            ));
        }
        for (previous_index, (previous_parameter, previous_argument)) in parameters
            [..argument_index]
            .iter()
            .zip(&arguments[..argument_index])
            .enumerate()
        {
            if previous_argument.opaque_identity != argument.opaque_identity {
                continue;
            }
            let exclusive = matches!(
                previous_parameter.access,
                terminal_psi::exclusive_borrow_pair_pattern!()
            ) || matches!(
                parameter.access,
                terminal_psi::exclusive_borrow_pair_pattern!()
            );
            let overlapping = terminal_semantics::structural_paths_may_overlap(
                &previous_argument.path,
                &argument.path,
            );
            let custody = previous_parameter.multiplicity != StructuralMultiplicity::Unrestricted
                || parameter.multiplicity != StructuralMultiplicity::Unrestricted;
            if overlapping
                && (custody || exclusive)
                && !retains_source_lender(
                    parameters,
                    arguments,
                    sources,
                    provenance,
                    types,
                    previous_index,
                    argument_index,
                )
            {
                return Err(TerminalInterpretError::StructuralArgumentAliasing(
                    argument.opaque_identity,
                ));
            }
        }
        if values.insert(parameter.place, argument.clone())?.is_some() {
            return Err(malformed());
        }
    }
    Ok(values)
}

pub(crate) fn bind_structural_primitive_values(
    machine: &TerminalMachine,
    structural_types: &crate::embedding::program::ProgramDeclarations<
        '_,
        StructuralTypeDeclaration,
    >,
    structural_values: &RuntimeRows<PlaceId, TerminalStructuralValue>,
    arguments: &[TerminalStructuralPrimitiveValue],
    mut storage: crate::storage::scalar_storage::ScalarStorageRows<StructuralRuntimePlace>,
    zero_initialized_arguments: &[u32],
    account: Option<&build_model::accounting::EvaluationInvocationAccount>,
) -> Result<
    (
        crate::storage::scalar_storage::ScalarStorageRows<StructuralRuntimePlace>,
        RuntimeRows<u32, StructuralRuntimePlace>,
    ),
    TerminalInterpretError,
> {
    let primitive_parameters = machine
        .structural_parameters
        .iter()
        .enumerate()
        .filter_map(|(argument_index, parameter)| {
            matches!(
                structural_types
                    .get(&parameter.structural_type)
                    .map(|declaration| &declaration.shape),
                Some(StructuralTypeShape::PrimitiveScalar(_))
            )
            .then_some((argument_index as u32, parameter))
        })
        .collect::<crate::SortedIdMap<_, _>>();
    let expected = primitive_parameters
        .keys()
        .filter(|position| !zero_initialized_arguments.contains(position))
        .count();
    if expected != arguments.len() {
        return Err(TerminalInterpretError::StructuralPrimitiveValueCount {
            expected,
            actual: arguments.len(),
        });
    }

    let mut entry_places = RuntimeRows::new(account);
    for (position, parameter) in &primitive_parameters {
        if zero_initialized_arguments.contains(position) {
            let root = structural_values.require(&parameter.place)?;
            let place = StructuralRuntimePlace::from(root);
            if !storage.contains_key(&place) {
                return Err(malformed());
            }
            entry_places.insert(*position, place)?;
        }
    }
    for argument in arguments {
        let parameter = primitive_parameters
            .get(&argument.argument_index)
            .copied()
            .ok_or(TerminalInterpretError::StructuralPrimitiveValueInvalid {
                argument_index: argument.argument_index,
            })?;
        let Some(StructuralTypeShape::PrimitiveScalar(expected)) = structural_types
            .get(&parameter.structural_type)
            .map(|declaration| &declaration.shape)
        else {
            return Err(TerminalInterpretError::StructuralPrimitiveValueInvalid {
                argument_index: argument.argument_index,
            });
        };
        if argument.value.scalar_type() != *expected
            || !terminal_scalar_belongs_to_type(&argument.value)
        {
            return Err(TerminalInterpretError::StructuralPrimitiveValueType {
                argument_index: argument.argument_index,
                expected: *expected,
                actual: argument.value.scalar_type(),
            });
        }
        let view =
            crate::engine::custody::verified_structural_place(structural_values, parameter.place)?;
        let place = StructuralRuntimePlace::from(view);
        if entry_places
            .insert(argument.argument_index, place.clone())?
            .is_some()
            || storage.insert(place, argument.value.clone())?.is_some()
        {
            return Err(TerminalInterpretError::StructuralPrimitiveValueInvalid {
                argument_index: argument.argument_index,
            });
        }
    }
    Ok((storage, entry_places))
}
