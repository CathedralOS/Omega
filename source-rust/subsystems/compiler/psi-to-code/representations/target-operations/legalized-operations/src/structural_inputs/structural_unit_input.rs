// Verifies that a function's structural parameter contracts match its evaluated `CallPlan` and locates owned indirect-copy pointers.

use crate::structural_inputs::structural_reference_input::{parameter_shape, stored_value_shape};
use calling_conventions::{CallPlan, IndirectPointerLocation, ValueLocation, ValuePlacement};
use terminal_psi::StructuralAccess;

#[derive(Clone, Copy)]
pub struct Parameter<'a> {
    pub semantic: &'a terminal_psi::StructuralParameterDeclaration,
    pub target: &'a target_vocabulary::TargetStructuralParameter,
}

pub fn parameter_views(contract: &crate::LegalizedStructuralContract) -> Vec<Parameter<'_>> {
    contract
        .parameters
        .iter()
        .map(|parameter| Parameter {
            semantic: &parameter.semantic,
            target: &parameter.target,
        })
        .collect()
}

pub fn accepts_graph(
    call_plan: &CallPlan,
    parameters: &[Parameter<'_>],
    structural_types: &crate::native_geometry::NativeGeometry<'_>,
) -> bool {
    // Structural parameters always follow scalar parameters in `call_plan.parameters`.
    let Some(scalar_count) = call_plan.parameters.len().checked_sub(parameters.len()) else {
        return false;
    };
    let private = call_plan.uses_direct_only_inputs();
    let mut shapes = Vec::with_capacity(call_plan.parameters.len());
    shapes.extend(
        call_plan.parameters[..scalar_count]
            .iter()
            .map(|placement| placement.shape),
    );
    for (position, parameter) in parameters.iter().enumerate() {
        let semantic = parameter.semantic;
        let Some(shape) = (if semantic.access == StructuralAccess::Owned {
            stored_value_shape(semantic.structural_type, structural_types).map(|referent| {
                structural_types.internal_owned_value_shape(
                    semantic.structural_type,
                    call_plan.policy,
                    referent,
                )
            })
        } else {
            parameter_shape(semantic, structural_types)
        }) else {
            return false;
        };
        if semantic.position as usize != position
            || parameters[..position]
                .iter()
                .any(|previous| previous.semantic.place == semantic.place)
            || parameter.target.place != semantic.place
            || parameter.target.structural_type != semantic.structural_type
            || parameter.target.access != semantic.access
            || parameter.target.multiplicity != semantic.multiplicity
            || parameter.target.projected_qualifications.as_ref()
                != semantic.projected_qualifications.as_slice()
            || parameter.target.shape != shape
            || parameter.target.placement != call_plan.parameters[scalar_count + position]
        {
            return false;
        }
        let physical = parameter.target.placement.shape;
        if physical != shape
            && !(call_plan.policy == calling_conventions::CallingPolicy::SystemVAMD64
                && physical == calling_conventions::ValueShape::integer(16, 8)
                && structural_types
                    .declaration(semantic.structural_type)
                    .is_ok_and(|declaration| {
                        calling_conventions::terminal_layout::direct_slice_parameter(
                            &declaration.shape,
                            semantic.access,
                            shape,
                        )
                    }))
        {
            return false;
        }
        shapes.push(physical);
    }
    // Lowering has selected the convention for this entry. Replay the entire
    // plan, including spills and results, against the selected convention.
    let evaluate = if private {
        calling_conventions::evaluate_direct_only_call_plan
    } else {
        calling_conventions::evaluate_call_plan
    };
    evaluate(
        call_plan.policy,
        &calling_conventions::CallSignature {
            parameters: shapes,
            result: call_plan.result.as_ref().map(|placement| placement.shape),
        },
    )
    .is_ok_and(|expected| expected == *call_plan)
}

// Returns the indirect pointer location only for owned, non-empty,
// integer-class values passed via a caller-allocated copy slot whose size and
// alignment match the parameter's ABI shape.
pub fn owned_indirect_pointer(
    parameter: &terminal_psi::StructuralParameterDeclaration,
    placement: &ValuePlacement,
) -> Option<IndirectPointerLocation> {
    if parameter.access != StructuralAccess::Owned
        || !placement.shape.class.is_integer()
        || placement.shape.byte_size == 0
    {
        return None;
    }
    let [
        ValueLocation::Indirect {
            pointer,
            copy_stack_byte_offset: Some(_),
            byte_size,
            alignment,
        },
    ] = placement.locations.as_slice()
    else {
        return None;
    };
    (*byte_size == placement.shape.byte_size && *alignment == placement.shape.alignment)
        .then_some(*pointer)
}
