// Lowers borrowed aggregate (`Record`, `Sum`, `Mixed`, `TargetSum`) call
// arguments from live owned homes, owned entry parameters, or forwarded
// borrowed arrivals.

use super::LiveDefinitions;
use crate::target_lowering::LoweringError;
use crate::target_lowering::structural_layout::structural_shape;
use crate::target_lowering::structural_type_lookup::StructuralTypeLookup;
use target_operations::{TargetStructuralArgument, TargetStructuralParameter};
use terminal_psi::{StructuralAccess, StructuralMultiplicity, StructuralTypeShape};

pub(crate) fn is_reference(
    parameter: &terminal_psi::StructuralParameterDeclaration,
    types: &StructuralTypeLookup<'_>,
) -> bool {
    matches!(
        parameter.access,
        StructuralAccess::SharedBorrow
            | StructuralAccess::MutableBorrow
            | StructuralAccess::WriteOnlyBorrow
    ) && parameter.multiplicity == StructuralMultiplicity::Unrestricted
        && matches!(
            types
                .get(parameter.structural_type)
                .map(|declaration| &declaration.shape),
            Some(
                StructuralTypeShape::Record { .. }
                    | StructuralTypeShape::Sum { .. }
                    | StructuralTypeShape::Mixed { .. }
                    | StructuralTypeShape::TargetSum { .. }
            )
        )
}

pub(crate) fn argument(
    argument: &terminal_psi::StructuralArgument,
    declaration: &terminal_psi::StructuralParameterDeclaration,
    destination: &TargetStructuralParameter,
    function: &optimization_unit::PsiOptimizationFunction,
    prepared: &crate::target_lowering::function_signature::PreparedFunctionSignature,
    live: &LiveDefinitions<'_>,
    types: &StructuralTypeLookup<'_>,
) -> Result<TargetStructuralArgument, LoweringError> {
    let invalid = || LoweringError::UnknownStructuralType(declaration.structural_type);
    if !is_reference(declaration, types) || argument.access != declaration.access {
        return Err(invalid());
    }
    let ingress = prepared.parameter(argument.place);
    if live.address_joins.contains(argument.place)
        || live.block_views.contains(argument.place)
        || ingress.is_some_and(|parameter| parameter.access != StructuralAccess::Owned)
    {
        return super::borrowed_calls::storage_argument(
            argument,
            declaration,
            destination,
            function,
            prepared,
            live,
            types,
        );
    }
    let (root_type, source) = if let Some(home) = live.structural_homes.get(&argument.place) {
        if home.access() != StructuralAccess::Owned {
            return Err(invalid());
        }
        let source = home.argument_source();
        (home.structural_type(), source)
    } else {
        let parameter = ingress.ok_or_else(invalid)?;
        if parameter.access != StructuralAccess::Owned {
            return Err(invalid());
        }
        (
            parameter.structural_type,
            parameter.placement.clone().into(),
        )
    };
    let (selected, shape, offset, indices) = if argument.path.is_empty() {
        (
            root_type,
            structural_shape(root_type, types)?,
            0,
            Vec::new(),
        )
    } else if argument
        .path
        .iter()
        .all(|segment| matches!(segment, terminal_psi::StructuralPathSegment::Field(_)))
    {
        let (selected, shape, offset) =
            crate::target_lowering::structural_layout::resolve_structural_projection_path(
                root_type,
                &argument.path,
                types,
            )?;
        (selected, shape, offset, Vec::new())
    } else {
        let (selected, shape, offset, runs) =
            crate::target_lowering::structural_layout::runtime_projection(
                root_type,
                &argument.path,
                types,
            )?;
        let indices = super::scalar_sources::runtime_indices(
            runs,
            function,
            &super::scalar_sources::ScalarSources::from(live),
            types,
        )?;
        (selected, shape, offset, indices)
    };
    if selected != declaration.structural_type {
        return Err(invalid());
    }
    Ok(TargetStructuralArgument {
        opened_referent: None,
        place: argument.place,
        access: argument.access,
        path: argument.path.clone(),
        root_structural_type: root_type,
        structural_type: selected,
        shape:
            crate::target_lowering::structural_signature::StructuralCallSignature::parameter_shape(
                crate::target_lowering::structural_signature::ParameterLane::Internal,
                selected,
                shape,
                argument.access,
                types,
            ),
        source_byte_offset: offset,
        fixed_array_length: None,
        element_stride: None,
        indices,
        source,
        destination: destination.placement.clone(),
    })
}
