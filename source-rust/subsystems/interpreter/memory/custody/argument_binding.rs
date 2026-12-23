#![deny(clippy::wildcard_enum_match_arm)]
// Scalar and structural argument binding, qualification checking, and pairwise aliasing enforcement for calls and machine entry.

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

pub(crate) fn validate_active_structural_arguments(
    parameters: &[StructuralParameterDeclaration],
    arguments: &[TerminalStructuralValue],
    types: &crate::embedding::program::ProgramDeclarations<'_, StructuralTypeDeclaration>,
    cases: &impl CaseSelections,
) -> Result<(), TerminalInterpretError> {
    validate_existing_structural_places(parameters, arguments, &[], &[], None, &|index, path| {
        crate::boundary::structural_inputs::case_membership::case_projection_in_value_is_active(
            types,
            &arguments[index],
            cases,
            path,
        )
    })
}

pub(crate) fn bind_validated_structural_places(
    parameters: &[StructuralParameterDeclaration],
    arguments: Vec<TerminalStructuralValue>,
    account: Option<&EvaluationInvocationAccount>,
) -> Result<
    crate::storage::runtime_rows::DensePlaceRows<TerminalStructuralValue>,
    TerminalInterpretError,
> {
    if arguments.len() != parameters.len() {
        return Err(TerminalInterpretError::StructuralArgumentCount {
            expected: parameters.len(),
            actual: arguments.len(),
        });
    }
    let mut values = crate::storage::runtime_rows::DensePlaceRows::new(account);
    for (parameter, argument) in parameters.iter().zip(arguments) {
        if values.insert(parameter.place, argument)?.is_some() {
            return Err(malformed());
        }
    }
    Ok(values)
}

pub(crate) fn bind_active_structural_arguments_owned(
    parameters: &[StructuralParameterDeclaration],
    arguments: Vec<TerminalStructuralValue>,
    types: &crate::embedding::program::ProgramDeclarations<'_, StructuralTypeDeclaration>,
    cases: &impl CaseSelections,
    account: Option<&EvaluationInvocationAccount>,
) -> Result<
    crate::storage::runtime_rows::DensePlaceRows<TerminalStructuralValue>,
    TerminalInterpretError,
> {
    validate_existing_structural_places(parameters, &arguments, &[], &[], None, &|index, path| {
        crate::boundary::structural_inputs::case_membership::case_projection_in_value_is_active(
            types,
            &arguments[index],
            cases,
            path,
        )
    })?;
    bind_validated_structural_places(parameters, arguments, account)
}

pub(crate) fn bind_active_structural_arguments(
    parameters: &[StructuralParameterDeclaration],
    arguments: &[TerminalStructuralValue],
    types: &crate::embedding::program::ProgramDeclarations<'_, StructuralTypeDeclaration>,
    cases: &impl CaseSelections,
    account: Option<&EvaluationInvocationAccount>,
) -> Result<
    crate::storage::runtime_rows::DensePlaceRows<TerminalStructuralValue>,
    TerminalInterpretError,
> {
    bind_existing_structural_places(
        parameters,
        arguments,
        &[],
        &[],
        None,
        account,
        &|index, path| {
            crate::boundary::structural_inputs::case_membership::case_projection_in_value_is_active(
                types,
                &arguments[index],
                cases,
                path,
            )
        },
    )
}

#[derive(Default)]
pub(crate) struct StructuralArgumentProvenance<'a> {
    pub(crate) parameter: Option<&'a StructuralParameterDeclaration>, // Owning parameter in the caller frame when the argument comes directly from a parameter place.
    pub(crate) reference_projection: Option<StructuralRuntimePlace>, // Resolved referent place when a borrowed argument traverses `Referent`.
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
                    .map(|projection| StructuralRuntimePlace {
                        opaque_identity: projection.value.opaque_identity,
                        path: projection.value.path,
                    })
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
    is_active: &impl Fn(usize, &[StructuralPathSegment]) -> Result<bool, TerminalInterpretError>,
    types: &crate::embedding::program::ProgramDeclarations<'_, StructuralTypeDeclaration>,
    account: Option<&EvaluationInvocationAccount>,
) -> Result<
    crate::storage::runtime_rows::DensePlaceRows<TerminalStructuralValue>,
    TerminalInterpretError,
> {
    if sources.len() != parameters.len() || provenance.len() != parameters.len() {
        return Err(malformed());
    }
    bind_existing_structural_places(
        parameters,
        arguments,
        sources,
        provenance,
        Some(types),
        account,
        is_active,
    )
}

fn first_missing_active_qualification(
    parameters: &[StructuralParameterDeclaration],
    arguments: &[TerminalStructuralValue],
    is_active: &impl Fn(usize, &[StructuralPathSegment]) -> Result<bool, TerminalInterpretError>,
) -> Result<Option<usize>, TerminalInterpretError> {
    // Resolve every case before binding. A later case error takes precedence
    // over an earlier missing qualification, type mismatch or alias.
    let mut first_missing = None;
    for (index, (parameter, argument)) in parameters.iter().zip(arguments).enumerate() {
        for required in &parameter.projected_qualifications {
            if is_active(index, &required.path)?
                && first_missing.is_none()
                && !argument.projected_qualifications.contains(required)
            {
                first_missing = Some(index);
            }
        }
    }
    Ok(first_missing)
}

pub(crate) fn bind_structural_arguments(
    parameters: &[StructuralParameterDeclaration],
    arguments: &[TerminalStructuralValue],
    account: Option<&EvaluationInvocationAccount>,
) -> Result<
    crate::storage::runtime_rows::DensePlaceRows<TerminalStructuralValue>,
    TerminalInterpretError,
> {
    bind_existing_structural_places(parameters, arguments, &[], &[], None, account, &|_, _| {
        Ok(true)
    })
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
                    Some(_) | None => continue,
                }
            }
            StructuralAccess::Owned
            | StructuralAccess::SharedBorrow
            | StructuralAccess::MutableBorrow
            | StructuralAccess::WriteOnlyBorrow => continue,
        };
        if (!retained_mutable
            && (!lender_source.path.is_empty()
                || !arguments[child].path.starts_with(&arguments[lender].path)))
            || child_source.access != parameters[child].access
            || !crate::storage::reference::access_covers(lender_access, parameters[child].access)
        {
            continue;
        }
        if lender_source.place == child_source.place {
            return true;
        }
        let Some(child_provenance) = provenance.get(child) else {
            continue;
        };
        if child_provenance
            .reference_projection
            .as_ref()
            .is_some_and(|projection| {
                projection.opaque_identity == arguments[child].opaque_identity
                    && projection.path == arguments[child].path
            })
        {
            return true;
        }
        if lender_parameter.is_some_and(|source| {
            source.access == lender_access
                && (source.access != StructuralAccess::Owned
                    || source.multiplicity == StructuralMultiplicity::Affine)
        }) && child_provenance.parameter.is_some_and(|source| {
            source.access != StructuralAccess::Owned
                && source.multiplicity == StructuralMultiplicity::Unrestricted
                && crate::storage::reference::access_covers(source.access, child_source.access)
        }) {
            return true;
        }
    }
    false
}

fn validate_existing_structural_places(
    parameters: &[StructuralParameterDeclaration],
    arguments: &[TerminalStructuralValue],
    sources: &[terminal_psi::StructuralArgument],
    provenance: &[StructuralArgumentProvenance<'_>],
    types: Option<&crate::embedding::program::ProgramDeclarations<'_, StructuralTypeDeclaration>>,
    is_active: &impl Fn(usize, &[StructuralPathSegment]) -> Result<bool, TerminalInterpretError>,
) -> Result<(), TerminalInterpretError> {
    if arguments.len() != parameters.len() {
        return Err(TerminalInterpretError::StructuralArgumentCount {
            expected: parameters.len(),
            actual: arguments.len(),
        });
    }
    let missing_projection = first_missing_active_qualification(parameters, arguments, is_active)?;
    for (argument_index, (parameter, argument)) in parameters.iter().zip(arguments).enumerate() {
        // Qualifications must already be strictly sorted and deduplicated.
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
            || missing_projection == Some(argument_index)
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
            if previous_parameter.place == parameter.place {
                return Err(malformed());
            }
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
            // Reject overlapping paths when either side is exclusive or non-unrestricted, unless
            // `retains_source_lender` proves one argument is a valid derived borrow of the other.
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
    }
    Ok(())
}

fn bind_existing_structural_places(
    parameters: &[StructuralParameterDeclaration],
    arguments: &[TerminalStructuralValue],
    sources: &[terminal_psi::StructuralArgument],
    provenance: &[StructuralArgumentProvenance<'_>],
    types: Option<&crate::embedding::program::ProgramDeclarations<'_, StructuralTypeDeclaration>>,
    account: Option<&EvaluationInvocationAccount>,
    is_active: &impl Fn(usize, &[StructuralPathSegment]) -> Result<bool, TerminalInterpretError>,
) -> Result<
    crate::storage::runtime_rows::DensePlaceRows<TerminalStructuralValue>,
    TerminalInterpretError,
> {
    validate_existing_structural_places(
        parameters, arguments, sources, provenance, types, is_active,
    )?;
    let mut values = crate::storage::runtime_rows::DensePlaceRows::new(account);
    for (parameter, argument) in parameters.iter().zip(arguments) {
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
    structural_values: &crate::storage::runtime_rows::DensePlaceRows<TerminalStructuralValue>,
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
    let parameters = &machine.structural_parameters;
    let primitive_type = |parameter: &StructuralParameterDeclaration| {
        let declaration = structural_types.get(&parameter.structural_type)?;
        match &declaration.shape {
            StructuralTypeShape::PrimitiveScalar(scalar) => Some(*scalar),
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::ElementView { .. }
            | StructuralTypeShape::Record { .. }
            | StructuralTypeShape::FixedArray { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. }
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => None,
        }
    };
    let primitive_slots = parameters
        .iter()
        .enumerate()
        .filter(|(_, parameter)| primitive_type(parameter).is_some());
    let expected = primitive_slots
        .clone()
        .filter(|(index, _)| !zero_initialized_arguments.contains(&(*index as u32)))
        .count();
    if expected != arguments.len() {
        return Err(TerminalInterpretError::StructuralPrimitiveValueCount {
            expected,
            actual: arguments.len(),
        });
    }

    let mut entry_places = RuntimeRows::new(account);
    if !zero_initialized_arguments.is_empty() {
        for (index, parameter) in primitive_slots {
            let position = index as u32;
            if !zero_initialized_arguments.contains(&position) {
                continue;
            }
            let root = structural_values.require(&parameter.place)?;
            let place = StructuralRuntimePlace::from(root);
            if !storage.contains_key(&place) {
                return Err(malformed());
            }
            entry_places.insert(position, place)?;
        }
    }
    for argument in arguments {
        let invalid = || TerminalInterpretError::StructuralPrimitiveValueInvalid {
            argument_index: argument.argument_index,
        };
        let parameter = parameters
            .get(argument.argument_index as usize)
            .ok_or_else(invalid)?;
        let expected = primitive_type(parameter).ok_or_else(invalid)?;
        if argument.value.scalar_type() != expected
            || !terminal_scalar_belongs_to_type(&argument.value)
        {
            return Err(TerminalInterpretError::StructuralPrimitiveValueType {
                argument_index: argument.argument_index,
                expected,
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
            return Err(invalid());
        }
    }
    Ok((storage, entry_places))
}
