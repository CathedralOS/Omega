//! Project current Abstract/optimization operations into the shared code-value query.

use std::borrow::Cow;

use abstract_operations::{AbstractCallTarget, AbstractOperation as O};
use optimization_unit::{PsiOptimizationFunction, PsiOptimizationUnit};
use terminal_semantics::callable_values::{
    CallableDefinition, CallableInvocationSite, CallableInvocationTarget, CallableValueBody,
    CallableValueProgram, CallableValueResult, PackageReferenceInitializer,
    opened_stored_callable_definition, project_callable_invocation,
    project_owned_cleanup_invocation, stored_callable_definition,
};

pub fn optimized_callable_values(
    unit: &PsiOptimizationUnit,
) -> CallableValueResult<CallableValueProgram<'_>> {
    project(
        &unit.callables,
        unit.structural_types.as_slice(),
        &unit.boundary_machines,
        &unit.dynamic_dispatch,
        &unit.functions,
    )
}

fn project<'a>(
    catalog: &'a terminal_psi::TerminalCallableCatalog,
    structural_types: &'a [terminal_psi::StructuralTypeDeclaration],
    boundaries: &[terminal_psi::BoundaryMachineDeclaration],
    dynamic: &terminal_psi::TerminalDynamicDispatchCatalog,
    functions: &[PsiOptimizationFunction],
) -> CallableValueResult<CallableValueProgram<'a>> {
    let graph = crate::descriptor_results::optimized_reference_catalog_graph(
        functions,
        boundaries,
        structural_types,
        dynamic,
        catalog,
        |_, node| Some(Cow::Borrowed(&node.operation)),
    )
    .ok_or("callable provenance cannot reconstruct current Abstract storage flow")?;
    let mut bodies: Vec<(semantic_vocabulary::MachineId, CallableValueBody)> =
        Vec::with_capacity(functions.len());
    let mut cleanups = Vec::new();
    let mut package_initializers = Vec::new();
    for function in functions {
        let mut reference_fields = Vec::new();
        let flow = graph
            .iter()
            .find(|row| row.id == function.machine)
            .ok_or("callable provenance function lost its current Abstract storage flow")?;
        let mut body = CallableValueBody {
            scalar_result: function.result.scalar().map(|result| result.scalar_type),
            structural_result: function
                .result
                .structural()
                .map(|result| result.structural_type),
            structural_parameters: function
                .structural_parameters
                .iter()
                .map(|parameter| (parameter.structural_type, parameter.access))
                .collect(),
            ..Default::default()
        };
        for (position, parameter) in function.parameters.iter().enumerate() {
            body.scalar_parameters
                .push((parameter.value, parameter.scalar_type));
            body.insert_value(
                parameter.value,
                parameter.scalar_type,
                CallableDefinition::Formal(position),
                false,
            )?;
        }
        for block in &function.blocks {
            for parameter in &block.parameters {
                body.insert_value(
                    parameter.value,
                    parameter.scalar_type,
                    CallableDefinition::Incoming(block.id),
                    block.id == function.entry,
                )?;
            }
            for (index, node) in block.nodes.iter().enumerate() {
                let position = (
                    block.id,
                    u32::try_from(index).map_err(|_| "callable Abstract position overflow")?,
                );
                match &node.operation {
                    O::EstablishRecord {
                        result,
                        instantiated,
                        fields,
                        ..
                    } => {
                        for (field, actual) in instantiated.fields() {
                            if let Some(reference) = actual.as_structural()
                                && terminal_psi::find_structural_type(structural_types, reference)
                                    .is_some_and(|ty| {
                                        matches!(
                                            ty.shape,
                                            terminal_psi::StructuralTypeShape::Reference {
                                                access:
                                                    terminal_psi::StructuralAccess::MutableBorrow,
                                                ..
                                            }
                                        )
                                    })
                                && let Some(input) = fields
                                    .iter()
                                    .find(|init| init.field == *field)
                                    .and_then(|init| init.value.as_structural())
                            {
                                reference_fields.push(PackageReferenceInitializer {
                                    at: position,
                                    record: result.structural_type,
                                    field: *field,
                                    reference,
                                    input,
                                });
                            }
                            body.package_sites.record_field(
                                structural_types,
                                position,
                                result,
                                *field,
                                actual,
                            )?;
                        }
                    }
                    O::StructuralScalarFieldStore {
                        destination,
                        path,
                        field,
                        opened_callable: Some(opened),
                        value,
                        ..
                    } => {
                        let actual = semantic_vocabulary::ScalarType::Callable(*opened);
                        if value.scalar_type != actual {
                            return Err(
                                "package callable store changed its checked value contract",
                            );
                        }
                        body.package_sites.stored_field(
                            structural_types,
                            position,
                            (destination.place(), destination.structural_type()),
                            (path, *field),
                            &terminal_psi::StructuralFieldType::Scalar(actual),
                        )?;
                    }
                    O::CallStructural {
                        psi_operation,
                        callee: AbstractCallTarget::Callable { contract, .. },
                        opening: Some(opening),
                        ..
                    } => {
                        body.package_sites.opened_call(
                            catalog,
                            *psi_operation,
                            *contract,
                            opening.admitted_contracts.clone(),
                            opening.stored_arguments.iter().copied(),
                        )?;
                    }
                    _ => {}
                }
                if let Some((_, result)) = node.operation.structural_result() {
                    body.retain_structural_result(position, result.place);
                }
                if let Some((target, scalar, structural)) = invocation(&node.operation) {
                    let site = match node.operation {
                        O::InvokeNoNormal { psi_edge, .. } => {
                            semantic_vocabulary::InvocationSite::InvokeNoNormal(psi_edge)
                        }
                        O::ExternalCompletion { psi_edge, .. } => {
                            semantic_vocabulary::InvocationSite::ExternalCompletion(psi_edge)
                        }
                        _ => semantic_vocabulary::InvocationSite::Operation(
                            node.operation.psi_operation().ok_or(
                                "callable Abstract invocation lost its operation identity",
                            )?,
                        ),
                    };
                    let site = CallableInvocationSite::Invocation(site);
                    match project_callable_invocation(
                        structural_types,
                        flow,
                        site,
                        match node.operation {
                            O::BoundaryCall { boundary, .. }
                            | O::ExternalCompletion { boundary, .. } => Some(boundary),
                            _ => None,
                        },
                        position,
                        target,
                        scalar,
                        structural,
                    ) {
                        Ok(call) => {
                            body.retain_invocation(site, position, Ok(call))?;
                        }
                        Err(reason) => {
                            body.retain_invocation(site, position, Err(reason))?;
                        }
                    }
                }
                for result in &node.definitions {
                    let definition = match &node.operation {
                        O::SelectMachine { descriptor, .. } => {
                            CallableDefinition::Constructed(*descriptor)
                        }
                        O::PrimitiveScalarRead { storage_scalar, .. }
                            if *storage_scalar != result.scalar_type =>
                        {
                            let definition = opened_stored_callable_definition(
                                structural_types,
                                flow,
                                position,
                                result.value,
                            )?;
                            if !matches!(&definition, CallableDefinition::Stored { storage_contract: Some(public), .. }
                                if semantic_vocabulary::ScalarType::Callable(*public) == *storage_scalar)
                            {
                                return Err("opened callable read changed its stored contract");
                            }
                            definition
                        }
                        _ if body.has_primary_invocation(position) => {
                            CallableDefinition::Invocation(position)
                        }
                        _ => stored_callable_definition(flow, position, result.value)
                            .unwrap_or(CallableDefinition::Unsupported),
                    };
                    body.insert_value(result.value, result.scalar_type, definition, false)?;
                }
                for (edge, actions) in node.operation.cleanup_rosters() {
                    if body
                        .retain_cleanup_actions(edge, actions.to_vec())
                        .is_some()
                    {
                        return Err("callable cleanup has an ambiguous owning edge");
                    }
                    let successor = node
                        .successors
                        .iter()
                        .position(|successor| successor.psi_edge == edge);
                    for (ordinal, action) in actions.iter().enumerate() {
                        if let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(cleanup) =
                            action
                        {
                            cleanups.push((
                                function.machine,
                                position,
                                edge,
                                successor,
                                u32::try_from(ordinal)
                                    .map_err(|_| "callable cleanup ordinal overflow")?,
                                cleanup.clone(),
                            ));
                        }
                    }
                }
                match &node.operation {
                    O::Return { value, .. } => body.scalar_returns.push(*value),
                    O::ReturnStructural { source, .. } => {
                        body.structural_returns.push((position, *source))
                    }
                    _ => {}
                }
            }
        }
        body.retain_unexposed_call_inputs(flow, catalog, |(id, index)| {
            let node = function.block(id)?.nodes.get(index as usize)?;
            let mut operands =
                crate::unit_validation::function_structure::operation_place_inputs(&node.operation);
            for edge in &node.successors {
                operands.extend(
                    edge.structural_bindings
                        .iter()
                        .map(|binding| binding.argument.place),
                );
                operands.extend(edge.cleanup_actions.iter().map(|action| action.place()));
            }
            Some(operands)
        });
        let Err(position) = bodies.binary_search_by_key(&function.machine, |(id, _)| *id) else {
            return Err("callable provenance has duplicate Abstract machine identities");
        };
        bodies.insert(position, (function.machine, body));
        if !reference_fields.is_empty() {
            package_initializers.push((function.machine, reference_fields));
        }
    }
    for (caller, position, edge, successor, ordinal, cleanup) in cleanups {
        let flow = graph
            .iter()
            .find(|row| row.id == caller)
            .ok_or("callable cleanup lost its current Abstract storage flow")?;
        let site = CallableInvocationSite::CleanupAction {
            edge,
            action_ordinal: ordinal,
        };
        let call = project_owned_cleanup_invocation(
            structural_types,
            flow,
            position,
            edge,
            successor,
            ordinal,
            &cleanup,
        );
        let body_position = bodies
            .binary_search_by_key(&caller, |(id, _)| *id)
            .map_err(|_| "callable cleanup lost its caller")?;
        let body = &mut bodies[body_position].1;
        match call {
            Ok(call) => {
                body.retain_invocation(site, position, Ok(call))?;
            }
            Err(reason) => {
                body.retain_invocation(site, position, Err(reason))?;
            }
        }
    }
    let mut program = CallableValueProgram {
        catalog,
        structural_types,
        graph,
        bodies,
    };
    package_initializers.sort_unstable_by_key(|row| row.0);
    program.refine_local_package_arguments(&package_initializers);
    Ok(program)
}

fn invocation(
    kind: &O,
) -> Option<(
    CallableInvocationTarget,
    &[semantic_vocabulary::ValueId],
    &[terminal_psi::StructuralArgument],
)> {
    match kind {
        O::Call {
            callee, arguments, ..
        } => Some((CallableInvocationTarget::Machine(*callee), arguments, &[])),
        O::CallStructural {
            callee,
            arguments,
            structural_arguments,
            ..
        } => {
            let target = match *callee {
                AbstractCallTarget::Machine(machine) => CallableInvocationTarget::Machine(machine),
                AbstractCallTarget::Callable { callee, contract } => {
                    CallableInvocationTarget::Value(callee, contract)
                }
                AbstractCallTarget::Dynamic { .. } => CallableInvocationTarget::Opaque,
            };
            Some((target, arguments, structural_arguments))
        }
        O::InvokeNoNormal {
            callee,
            arguments,
            structural_arguments,
            ..
        } => Some((
            CallableInvocationTarget::Machine(*callee),
            arguments,
            structural_arguments,
        )),
        O::BoundaryCall {
            arguments,
            structural_arguments,
            ..
        }
        | O::ExternalCompletion {
            arguments,
            structural_arguments,
            ..
        } => Some((
            CallableInvocationTarget::Opaque,
            arguments,
            structural_arguments,
        )),
        _ => None,
    }
}

#[cfg(test)]
mod tests;
