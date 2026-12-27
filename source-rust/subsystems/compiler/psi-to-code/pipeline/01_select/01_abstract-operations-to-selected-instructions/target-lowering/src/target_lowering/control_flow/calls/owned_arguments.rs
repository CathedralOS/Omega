// Lowers owned structural call arguments from live homes, zero-sized trivial
// affine locals, or owned entry parameters into `TargetStructuralArgument`s.

use super::LiveDefinitions;
use crate::target_lowering::LoweringError;
use crate::target_lowering::structural_layout::runtime_projection;
use calling_conventions::terminal_layout::StructuralLayouts;
use target_operations::{TargetStructuralArgument, TargetStructuralParameter};
use terminal_psi::{StructuralAccess, StructuralMultiplicity};

pub(crate) fn is_owned_parameter(
    parameter: &terminal_psi::StructuralParameterDeclaration,
    types: &StructuralLayouts<'_>,
) -> bool {
    parameter.access == StructuralAccess::Owned
        && super::aggregate_results::value_home_layout(parameter.structural_type, types).is_ok()
}

pub(crate) fn argument(
    destination_policy: calling_conventions::CallingPolicy,
    argument: &terminal_psi::StructuralArgument,
    declaration: &terminal_psi::StructuralParameterDeclaration,
    destination: &TargetStructuralParameter,
    function: &optimization_unit::PsiOptimizationFunction,
    prepared: &crate::target_lowering::function_signature::PreparedFunctionSignature,
    live: &LiveDefinitions<'_>,
    types: &crate::target_lowering::structural_type_lookup::StructuralTypeLookup<'_>,
) -> Result<TargetStructuralArgument, LoweringError> {
    let invalid = |reason| LoweringError::InvalidOwnedStructuralArgument {
        source: argument.place,
        parameter: declaration.place,
        structural_type: declaration.structural_type,
        reason,
    };
    let expected_layout =
        super::aggregate_results::lookup_home_layout(declaration.structural_type, types)?;
    // `expected_storage_shape` is the in-memory layout (checked for projected
    // sub-fields), whereas `expected_shape` is the ABI transport shape (checked
    // for whole-parameter moves and the destination placement).
    let expected_storage_shape = expected_layout.shape();
    let expected_shape = types.internal_owned_value_shape(
        declaration.structural_type,
        destination_policy,
        expected_storage_shape,
    );
    if declaration.access != StructuralAccess::Owned
        || argument.access != StructuralAccess::Owned
        || destination.shape != expected_shape
    {
        return Err(invalid(
            "argument access or destination layout differs from its owned formal",
        ));
    }
    let (source, root_structural_type, source_byte_offset, index_runs) =
        if let Some(home) = live.structural_homes.get(&argument.place) {
            if home.access() != StructuralAccess::Owned {
                return Err(invalid("source home is not owned"));
            }
            let (offset, indices) = if argument.path.is_empty() {
                if home.structural_type() != declaration.structural_type
                    || !home.matches_layout(&expected_layout, types)
                {
                    return Err(invalid(
                        "source home type or layout differs from its formal",
                    ));
                }
                if home.multiplicity() != declaration.multiplicity {
                    return Err(invalid("source home multiplicity differs from its formal"));
                }
                (0, Vec::new())
            } else {
                let (selected, shape, offset, indices) =
                    runtime_projection(home.structural_type(), &argument.path, types)?;
                if selected != declaration.structural_type || shape != expected_storage_shape {
                    return Err(invalid(
                        "source home projection type or layout differs from its formal",
                    ));
                }
                (offset, indices)
            };
            let source = home.argument_source();
            (source, home.structural_type(), offset, indices)
        } else if let Some((establishment, structural_type)) =
            live.trivial_affine_locals.get(&argument.place)
        {
            if !argument.path.is_empty()
                || *structural_type != declaration.structural_type
                || declaration.multiplicity != StructuralMultiplicity::Affine
                || expected_shape.byte_size != 0
            {
                return Err(invalid("empty affine local does not match its formal"));
            }
            (
                target_operations::TargetStructuralArgumentSource::StructuralHome {
                    psi_operation: *establishment,
                },
                *structural_type,
                0,
                Vec::new(),
            )
        } else {
            let parameter = prepared
                .parameter(argument.place)
                .ok_or_else(|| invalid("source has no home or ingress parameter"))?;
            if parameter.access != StructuralAccess::Owned {
                return Err(invalid("source parameter is not owned"));
            }
            let (offset, indices) = if argument.path.is_empty() {
                if parameter.multiplicity != declaration.multiplicity
                    || parameter.structural_type != declaration.structural_type
                    || parameter.shape
                        != types.internal_owned_value_shape(
                            declaration.structural_type,
                            prepared.call_plan.policy,
                            expected_storage_shape,
                        )
                {
                    return Err(invalid(
                        "source parameter custody, type or layout differs from its formal",
                    ));
                }
                (0, Vec::new())
            } else {
                let (selected, shape, offset, indices) =
                    runtime_projection(parameter.structural_type, &argument.path, types)?;
                if selected != declaration.structural_type || shape != expected_storage_shape {
                    return Err(invalid(
                        "source parameter projection type or layout differs from its formal",
                    ));
                }
                (offset, indices)
            };
            (
                parameter.placement.clone().into(),
                parameter.structural_type,
                offset,
                indices,
            )
        };
    Ok(TargetStructuralArgument {
        derivation: target_operations::StructuralArgumentDerivation::Owned,
        opened_referent: None,
        place: argument.place,
        access: argument.access,
        path: argument.path.clone().into(),
        root_structural_type,
        structural_type: declaration.structural_type,
        shape: expected_shape,
        source_byte_offset,
        fixed_array_length: None,
        element_stride: None,
        indices: super::scalar_sources::runtime_indices(
            index_runs,
            function,
            &super::scalar_sources::ScalarSources::from(live),
            types,
        )?
        .into(),
        source,
        destination: destination.placement.clone(),
    })
}
