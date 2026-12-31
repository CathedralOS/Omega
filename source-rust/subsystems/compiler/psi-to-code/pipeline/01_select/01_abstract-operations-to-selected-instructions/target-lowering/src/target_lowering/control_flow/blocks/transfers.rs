// Validates block-parameter definitions and successor edge bindings (`validate_parameters`, `validate_successors`), populates block-entry scalar bindings (`enter`), and re-homes bound references across edges (`re_home_bound_references`).

use super::{KnownUnitInteger, LiveDefinitions, references};
use crate::target_lowering::LoweringError;
use crate::target_lowering::structural_type_lookup::StructuralTypeLookup;
use abstract_operations::{AbstractOperation, ValueBinding};
use semantic_vocabulary::{BlockId, ScalarType, ValueId};
use structural_storage_queries::address_joins::is_static_projection;
use target_operations::TargetScalarBlockValue;
use terminal_semantics::descriptor_results::result_access;

pub(crate) fn validate_parameters(
    function: &optimization_unit::PsiOptimizationFunction,
    definitions: &mut arena::IdSet<ValueId>,
) -> Result<(), LoweringError> {
    for block in function
        .blocks
        .iter()
        .filter(|block| block.id != function.entry)
    {
        for parameter in &block.parameters {
            if calling_conventions::ValueShape::for_internal_scalar(parameter.scalar_type).is_none()
            {
                return Err(LoweringError::ValueTypeMismatch(parameter.value));
            }
            if !definitions.insert(parameter.value) {
                return Err(LoweringError::DuplicateValue(parameter.value));
            }
        }
    }
    Ok(())
}

pub(crate) fn re_home_bound_references(
    function: &optimization_unit::PsiOptimizationFunction,
    types: &StructuralTypeLookup<'_>,
    bindings: &[abstract_operations::AbstractStructuralBinding],
    parameters: &[terminal_psi::StructuralParameterDeclaration],
    live: &mut LiveDefinitions<'_>,
) -> Result<(), LoweringError> {
    if bindings.len() != parameters.len() {
        return Err(LoweringError::unsupported_control_flow(function.machine));
    }
    if bindings.is_empty() {
        return Ok(());
    }
    let borrowed_sources =
        references::capture_borrowed_arrivals(function, live, types, bindings, parameters)?;
    let mut captured = Vec::new();
    let mut selected_sources = Vec::new();
    let mut destinations = Vec::new();
    for (binding, parameter) in bindings.iter().zip(parameters) {
        if binding.parameter != parameter.place {
            return Err(LoweringError::unsupported_control_flow(function.machine));
        }
        if parameter.access != terminal_psi::StructuralAccess::Owned
            || binding.argument.access != terminal_psi::StructuralAccess::Owned
        {
            continue;
        }
        let copies = parameter.multiplicity == terminal_psi::StructuralMultiplicity::Unrestricted;
        if copies {
            // Copying a descriptor value does not acquire its backing. The same
            // live value-input judgment used by fields retains exact descriptor
            // establishments and their multiplicity, including literal recipes.
            let (_, multiplicity) =
                super::aggregate_results::value_input(function, types, live, &binding.argument)?;
            if multiplicity != terminal_psi::StructuralMultiplicity::Unrestricted {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            }
        }
        for (source, descriptor) in live
            .references
            .entries_for_first_key(&binding.argument.place)
        {
            let Some(relative) = source.1.strip_prefix(binding.argument.path.as_slice()) else {
                continue;
            };
            if relative.contains(&terminal_psi::StructuralPathSegment::Referent) {
                continue;
            }
            let destination = (parameter.place, relative.to_vec());
            let source_insert_index = if copies {
                None
            } else if selected_sources.last().is_none_or(|last| last < source) {
                Some(selected_sources.len())
            } else {
                match selected_sources.binary_search(source) {
                    Ok(_) => return Err(LoweringError::unsupported_control_flow(function.machine)),
                    Err(insert_index) => Some(insert_index),
                }
            };
            let destination_insert_index = if destinations
                .last()
                .is_none_or(|last| last < &destination)
            {
                destinations.len()
            } else {
                match destinations.binary_search(&destination) {
                    Ok(_) => return Err(LoweringError::unsupported_control_flow(function.machine)),
                    Err(insert_index) => insert_index,
                }
            };
            if references::leaf_referent(types, parameter.structural_type, relative)
                != Some(descriptor.referent)
                || (copies
                    && !types
                        .get(descriptor.carrier_type)
                        .is_some_and(|declaration| {
                            matches!(
                                declaration.shape,
                                terminal_psi::StructuralTypeShape::Reference {
                                    access: terminal_psi::StructuralAccess::SharedBorrow,
                                    ..
                                }
                            )
                        }))
            {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            }
            if let Some(insert_index) = source_insert_index {
                selected_sources.insert(insert_index, source.clone());
            }
            destinations.insert(destination_insert_index, destination.clone());
            captured.push((
                source.clone(),
                destination,
                descriptor.clone(),
                references::leaf_type(types, parameter.structural_type, relative)
                    .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?,
            ));
        }
    }
    // Clear any prior reference entries rooted at owned destination parameters before
    // inserting the newly captured ones so stale entries cannot leak across edges.
    let mut owned_parameter_places = arena::IdSet::new();
    for parameter in parameters {
        if parameter.access == terminal_psi::StructuralAccess::Owned {
            owned_parameter_places.insert(parameter.place);
        }
    }
    if !owned_parameter_places.is_empty() {
        live.references
            .retain(|(root, _), _| !owned_parameter_places.contains(*root));
    }
    for source in &selected_sources {
        live.references.remove(source);
    }
    for (_, destination, mut storage, carrier_type) in captured {
        storage.carrier_type = carrier_type;
        live.references.insert(destination, storage);
    }
    live.borrowed_reference_sources = borrowed_sources;
    Ok(())
}

pub(crate) fn enter(block: &optimization_unit::OptimizationBlock, live: &mut LiveDefinitions<'_>) {
    for parameter in &block.parameters {
        match parameter.scalar_type {
            ScalarType::Integer(scalar_type) => {
                live.integers.insert(
                    parameter.value,
                    KnownUnitInteger::BlockParameter {
                        block: block.id,
                        value: parameter.value,
                        scalar_type,
                    },
                );
            }
            ScalarType::Callable(_)
            | ScalarType::UnsizedBoolean
            | ScalarType::BooleanBits(_)
            | ScalarType::IeeeFloat(_) => {
                live.scalar_block_parameters.insert(
                    parameter.value,
                    TargetScalarBlockValue {
                        block: block.id,
                        value: parameter.value,
                        scalar_type: parameter.scalar_type,
                    },
                );
            }
        }
    }
}

pub(crate) fn is_address_join(
    parameter: &terminal_psi::StructuralParameterDeclaration,
    structural_types: &StructuralTypeLookup<'_>,
) -> bool {
    structural_storage_queries::address_joins::is_address_join(parameter, |identity| {
        structural_types.get(identity).copied()
    })
}

pub(crate) fn address_parameter<'a>(
    function: &'a optimization_unit::PsiOptimizationFunction,
    live: &LiveDefinitions<'_>,
    place: semantic_vocabulary::PlaceId,
) -> Option<&'a terminal_psi::StructuralParameterDeclaration> {
    if !live.address_joins.contains(place) {
        return None;
    }
    function.block_structural_parameter(place)
}

fn address_join_argument(
    function: &optimization_unit::PsiOptimizationFunction,
    live: &LiveDefinitions<'_>,
    structural_types: &StructuralTypeLookup<'_>,
    binding: &abstract_operations::AbstractStructuralBinding,
    parameter: &terminal_psi::StructuralParameterDeclaration,
) -> bool {
    let argument = &binding.argument;
    if argument.access != parameter.access
        || !structural_storage_queries::address_joins::is_address_projection(&argument.path)
    {
        return false;
    }
    let accessible = |root, multiplicity, access| {
        terminal_semantics::reference_source_projection_accessible(
            structural_types.declarations(),
            root,
            multiplicity,
            access,
            &argument.path,
            argument.access,
        )
    };
    let root_type = if let Some(home) = live.structural_homes.get(&argument.place) {
        (home.place() == argument.place
            && (parameter.access == terminal_psi::StructuralAccess::SharedBorrow
                || home.access() == terminal_psi::StructuralAccess::Owned)
            && accessible(home.structural_type(), home.multiplicity(), home.access()))
        .then(|| home.structural_type())
    } else if let Some(source) = function.structural_parameter(argument.place) {
        (structural_storage_queries::address_joins::loan_access_permitted(
            structural_types.declarations(),
            source.structural_type,
            &argument.path,
            source.access,
            parameter.access,
        ) && accessible(source.structural_type, source.multiplicity, source.access))
        .then_some(source.structural_type)
    } else if live.address_joins.contains(argument.place)
        || live.block_views.contains(argument.place)
    {
        function
            .block_structural_parameter(argument.place)
            .filter(|source| {
                structural_storage_queries::address_joins::loan_access_permitted(
                    structural_types.declarations(),
                    source.structural_type,
                    &argument.path,
                    source.access,
                    parameter.access,
                ) && accessible(source.structural_type, source.multiplicity, source.access)
            })
            .map(|source| source.structural_type)
    } else {
        (parameter.access == terminal_psi::StructuralAccess::SharedBorrow)
            .then_some(())
            .and_then(|_| {
                let (producer, structural_type) = live.views.get(&argument.place)?;
                let (_, result) = function
                    .operations()
                    .find(|operation| operation.psi_operation() == Some(*producer))?
                    .structural_result()?;
                let access = result_access(structural_types.declarations(), result)?;
                (result.structural_type == *structural_type
                    && accessible(*structural_type, result.multiplicity, access))
                .then_some(*structural_type)
            })
    };
    root_type.and_then(|root| {
        structural_storage_queries::address_joins::borrowed_referent_type(
            structural_types.declarations(),
            root,
            &argument.path,
            argument.access,
            Some(parameter.structural_type),
        )
    }) == Some(parameter.structural_type)
}

pub(crate) fn validate_successors(
    operation: &AbstractOperation,
    function: &optimization_unit::PsiOptimizationFunction,
    live: &LiveDefinitions<'_>,
    structural_types: &StructuralTypeLookup<'_>,
) -> Result<(), LoweringError> {
    let validate =
        |target: BlockId,
         bindings: &[ValueBinding],
         structural: &[abstract_operations::AbstractStructuralBinding]| {
            let block = function
                .block(target)
                .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
            if bindings.len() != block.parameters.len() {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            }
            if structural.len() != block.structural_parameters.len() {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            }
            for (binding, parameter) in structural.iter().zip(&block.structural_parameters) {
                if is_address_join(parameter, structural_types) {
                    if binding.parameter != parameter.place
                        || !address_join_argument(
                            function,
                            live,
                            structural_types,
                            binding,
                            parameter,
                        )
                    {
                        return Err(LoweringError::StructuralStateBindingMismatch {
                            machine: function.machine,
                            reason: format!(
                                "borrowed address edge to {target:?}: binding {binding:?} does not satisfy {parameter:?}; live home {:?}; address arrival {}",
                                live.structural_homes
                                    .get(&binding.argument.place)
                                    .map(|home| (
                                        home.structural_type(),
                                        home.access(),
                                        home.multiplicity(),
                                        home.has_claims(),
                                    )),
                                live.address_joins.contains(binding.argument.place),
                            )
                            .into(),
                        });
                    }
                    continue;
                }
                if structural_storage_queries::address_joins::is_descriptor_join(
                    parameter,
                    |identity| structural_types.get(identity).copied(),
                ) {
                    let selected =
                        crate::target_lowering::scalar::descriptor_operands::descriptor_projection(
                            function,
                            structural_types,
                            live.element_view_backings(),
                            &binding.argument,
                        )?;
                    let invalid = |reason| LoweringError::DescriptorStateBindingMismatch {
                        machine: function.machine,
                        source: binding.argument.place,
                        parameter: parameter.place,
                        supplied_type: selected.0,
                        required_type: parameter.structural_type,
                        supplied_access: binding.argument.access,
                        required_access: parameter.access,
                        reason,
                    };
                    if binding.parameter != parameter.place {
                        return Err(invalid("descriptor edge names a different parameter"));
                    }
                    if binding.argument.access != parameter.access {
                        return Err(invalid("descriptor edge changes its admitted access"));
                    }
                    if selected.0 != parameter.structural_type
                        && !crate::target_lowering::scalar::descriptor_operands::storage_backs_view_parameter(
                            selected.0,
                            &binding.argument.path,
                            parameter,
                            structural_types,
                        )
                    {
                        return Err(invalid(
                            "descriptor edge changes its value representation",
                        ));
                    }
                    continue;
                }
                if references::contains_reference(structural_types, parameter.structural_type)
                    && (parameter.access != terminal_psi::StructuralAccess::Owned
                        || binding.argument.access != terminal_psi::StructuralAccess::Owned)
                {
                    return Err(LoweringError::unsupported_control_flow(function.machine));
                }
                let place = binding.argument.place;
                let source_type = function
                    .structural_parameter(place)
                    .map(|source| source.structural_type)
                    .or_else(|| {
                        live.structural_homes
                            .get(&place)
                            .map(|home| home.structural_type())
                    })
                    .or_else(|| {
                        live.views
                            .get(&place)
                            .map(|(_, structural_type)| *structural_type)
                    })
                    .or_else(|| {
                        (live.block_views.contains(place) || live.owned_arrivals.contains(place))
                            .then(|| {
                                function
                                    .block_structural_parameters()
                                    .find(|source| source.place == place)
                                    .map(|source| source.structural_type)
                            })
                            .flatten()
                    });
                // State arrivals transport the same owned values as field inputs.
                // A live view recipe owns its descriptor while retaining the
                // producer's original backing, access and multiplicity.
                let value_source = if parameter.access == terminal_psi::StructuralAccess::Owned {
                    Some(super::aggregate_results::value_input(
                        function,
                        structural_types,
                        live,
                        &binding.argument,
                    )?)
                } else {
                    None
                };
                let source_storage_contract = value_source.map(|(_, multiplicity)| {
                    !binding.argument.path.is_empty() || multiplicity == parameter.multiplicity
                });
                let argument_type = value_source.map(|(selected, _)| selected).or_else(|| {
                    source_type.and_then(|root| {
                        if binding.argument.path.is_empty() {
                            Some(root)
                        } else {
                            structural_types.subtree(root, &binding.argument.path)
                        }
                    })
                });
                let crosses_loan_leaf = live.references.entries_for_first_key(&place).iter().any(
                    |((_, leaf_path), _)| {
                        binding.argument.path.len() > leaf_path.len()
                            && binding.argument.path.starts_with(leaf_path)
                    },
                );
                if binding.parameter != parameter.place
                    || (parameter.access == terminal_psi::StructuralAccess::Owned
                        && source_storage_contract != Some(true))
                    || !argument_type.is_some_and(|actual| {
                        if parameter.access == terminal_psi::StructuralAccess::Owned {
                            actual == parameter.structural_type
                                || terminal_semantics::descriptor_value_transfer_matches(
                                    structural_types.declarations(),
                                    actual,
                                    parameter.structural_type,
                                    parameter.multiplicity,
                                )
                        } else {
                            terminal_semantics::borrowed_referent_matches(
                                structural_types.declarations(),
                                actual,
                                parameter.structural_type,
                            )
                        }
                    })
                    || binding.argument.access != parameter.access
                    || crosses_loan_leaf
                    || (!binding.argument.path.is_empty()
                        && (!is_static_projection(&binding.argument.path)
                            || (parameter.access != terminal_psi::StructuralAccess::Owned
                                && !structural_types.get(parameter.structural_type).is_some_and(
                                    |declaration| {
                                        declaration.shape.is_bounded_owned_byte_sequence()
                                    },
                                ))))
                    || !matches!(
                        parameter.access,
                        terminal_psi::StructuralAccess::SharedBorrow
                            | terminal_psi::StructuralAccess::MutableBorrow
                            | terminal_psi::StructuralAccess::Owned
                    )
                {
                    return Err(LoweringError::StructuralStateBindingMismatch {
                        machine: function.machine,
                        reason: format!(
                            "binding={binding:?}; parameter={parameter:?}; source_type={source_type:?}; argument_type={argument_type:?}; source_storage_contract={source_storage_contract:?}; crosses_loan_leaf={crosses_loan_leaf}",
                        )
                        .into(),
                    });
                }
            }
            for (binding, parameter) in bindings.iter().zip(&block.parameters) {
                let scalar_type = live
                    .integers
                    .get(&binding.argument)
                    .map(|known| ScalarType::Integer(known.scalar_type()))
                    .or_else(|| {
                        live.scalar_homes
                            .get(&binding.argument)
                            .map(|home| home.scalar_type)
                    })
                    .or_else(|| {
                        live.booleans
                            .get(&binding.argument)
                            .map(|(_, _, scalar_type)| *scalar_type)
                    })
                    .or_else(|| {
                        live.scalar_block_parameters
                            .get(&binding.argument)
                            .map(|source| source.scalar_type)
                    })
                    .or_else(|| {
                        live.ieee_float_constants
                            .get(&binding.argument)
                            .map(|(_, value)| ScalarType::IeeeFloat(value.format()))
                    })
                    .or_else(|| {
                        function
                            .parameters
                            .iter()
                            .find(|parameter| parameter.value == binding.argument)
                            .map(|parameter| parameter.scalar_type)
                    });
                if binding.parameter != parameter.value
                    || binding.scalar_type != parameter.scalar_type
                    || scalar_type != Some(parameter.scalar_type)
                {
                    return Err(LoweringError::unsupported_control_flow(function.machine));
                }
            }
            Ok(())
        };
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 100+ variant operation catalog"
    )]
    match operation {
        AbstractOperation::Jump {
            target,
            bindings,
            structural_bindings,
            ..
        } => validate(*target, bindings, structural_bindings),
        AbstractOperation::Conditional {
            when_true,
            when_false,
            ..
        } => {
            validate(
                when_true.target,
                &when_true.bindings,
                &when_true.structural_bindings,
            )?;
            validate(
                when_false.target,
                &when_false.bindings,
                &when_false.structural_bindings,
            )
        }
        AbstractOperation::Return { .. }
        | AbstractOperation::InvokeNoNormal { .. }
        | AbstractOperation::ExternalCompletion { .. }
        | AbstractOperation::EliminateEmpty { .. }
        | AbstractOperation::Crash { .. }
        | AbstractOperation::PrivilegeExit { .. }
        | AbstractOperation::ReturnStructural { .. }
        | AbstractOperation::ReturnUnit { .. }
        | AbstractOperation::StructuralCase { .. } => Ok(()),
        _ => Err(LoweringError::unsupported_control_flow(function.machine)),
    }
}
