// Project optimized invocations and callable provenance in function order.
// Static calls still need exact scalar and structural actual types. Other
// non-callable definitions need only a local SSA uniqueness check.
//
// Tests in callable_values/tests.rs exercise the production projection.

use crate::descriptor_results::{CallableFlow, CallableReferenceFlows};
use abstract_operations::{AbstractCallTarget, AbstractOperation as O};
use optimization_unit::function_ranges::{FunctionRanges, SingleRange};
use optimization_unit::{PsiOptimizationFunction, PsiOptimizationUnit};
use semantic_vocabulary::{MachineId, ScalarType, ValueId};
use terminal_semantics::callable_values::{
    CallableDefinition, CallableInvocationSite, CallableInvocationTarget, CallableValueBody,
    CallableValueProgram, CallableValueResult, PackageReferenceInitializer,
    opened_stored_callable_definition, project_callable_invocation_indexed,
    project_owned_cleanup_invocation_indexed, stored_callable_definition,
};
use terminal_semantics::descriptor_results::DescriptorMachine;

pub fn optimized_callable_values(
    unit: &PsiOptimizationUnit,
) -> CallableValueResult<CallableValueProgram<'_>> {
    optimized_callable_values_reusing::<SingleRange>(unit, None, &[])
}

pub fn optimized_callable_values_reusing<'unit, Workers: FunctionRanges>(
    unit: &'unit PsiOptimizationUnit,
    reusable: Option<crate::descriptor_results::ReusableReferenceGraph>,
    invalidated_machines: &[semantic_vocabulary::MachineId],
) -> CallableValueResult<CallableValueProgram<'unit>> {
    project::<Workers>(
        &unit.callables,
        unit.structural_types.as_slice(),
        &unit.boundary_machines,
        &unit.functions,
        reusable,
        invalidated_machines,
    )
}

fn project<'a, Workers: FunctionRanges>(
    catalog: &'a terminal_psi::TerminalCallableCatalog,
    structural_types: &'a [terminal_psi::StructuralTypeDeclaration],
    boundaries: &[terminal_psi::BoundaryMachineDeclaration],
    functions: &[PsiOptimizationFunction],
    mut reusable: Option<crate::descriptor_results::ReusableReferenceGraph>,
    invalidated_machines: &[semantic_vocabulary::MachineId],
) -> CallableValueResult<CallableValueProgram<'a>> {
    let prepared = CallableReferenceFlows::prepare::<Workers>(
        functions,
        boundaries,
        structural_types,
        catalog,
    )
    .ok_or(INVALID_FLOW)?;
    // Even without contracts, constant predicates and InvokeOwned edges
    // still require checked control flow. The classifier selects minimal
    // actual-place rows for ordinary machines.
    let ranges = prepared.ranges(reusable.as_mut(), invalidated_machines);
    let parts = Workers::map(ranges, |range| {
        let indices = range.indices.clone();
        let result = project_range(
            catalog,
            structural_types,
            &functions[indices.clone()],
            prepared.type_index(),
            prepared.rows(range),
        );
        (indices, result)
    });
    if let Some(graph) = reusable {
        crate::descriptor_results::release_reference_graph::<Workers>(graph.into_machines());
    }
    let mut graph = Vec::with_capacity(functions.len());
    let mut bodies = Vec::with_capacity(functions.len());
    let mut package_initializers = Vec::new();
    for (indices, result) in parts {
        assert_eq!(
            indices.start,
            graph.len(),
            "callable projection changed range order"
        );
        let (local_graph, local_bodies, local_initializers) = result?;
        assert_eq!(
            local_graph.len(),
            indices.len(),
            "callable projection omitted a flow"
        );
        graph.extend(local_graph);
        bodies.extend(local_bodies);
        package_initializers.extend(local_initializers);
    }
    assert_eq!(
        graph.len(),
        functions.len(),
        "callable projection omitted a range"
    );
    if !bodies.is_sorted_by_key(|row| row.0) {
        bodies.sort_unstable_by_key(|row| row.0);
    }
    if bodies.windows(2).any(|pair| pair[0].0 == pair[1].0) {
        return Err("callable provenance has duplicate Abstract machine identities");
    }
    if graph.len() > 1 && !graph.is_sorted_by_key(|row| row.id) {
        graph.sort_unstable_by_key(|row| row.id);
    }
    let mut program = CallableValueProgram {
        catalog,
        structural_types,
        graph,
        bodies,
    };
    if catalog.contracts.is_empty() {
        return Ok(program);
    }
    package_initializers.sort_unstable_by_key(|row| row.0);
    program.refine_local_package_arguments(&package_initializers);
    Ok(program)
}

const INVALID_FLOW: &str = "callable provenance cannot reconstruct current Abstract storage flow";

type ProjectionRows<'function> = (
    Vec<DescriptorMachine>,
    Vec<(MachineId, CallableValueBody)>,
    Vec<(MachineId, Vec<PackageReferenceInitializer<'function>>)>,
);

fn project_range<'function>(
    catalog: &terminal_psi::TerminalCallableCatalog,
    structural_types: &[terminal_psi::StructuralTypeDeclaration],
    functions: &'function [PsiOptimizationFunction],
    type_index: &terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>,
    flows: impl ExactSizeIterator<Item = Option<CallableFlow>>,
) -> CallableValueResult<ProjectionRows<'function>> {
    let mut graph = Vec::with_capacity(functions.len());
    let mut bodies = Vec::with_capacity(functions.len());
    let mut package_initializers = Vec::new();
    let mut scratch = ProjectionScratch::default();
    for (function, flow) in functions.iter().zip(flows) {
        let CallableFlow {
            graph: mut flow,
            minimal: is_minimal,
            retain_storage,
        } = flow.ok_or(INVALID_FLOW)?;
        if flow.id != function.machine {
            return Err("callable provenance function lost its current Abstract storage flow");
        }
        // Without a callable contract no scalar or storage query can be
        // formed. Full adaptation still checks boundaries, predicates and
        // owned cleanups before we discard their temporary storage tables.
        let control_only = !retain_storage || catalog.contracts.is_empty();
        let mut reference_fields = Vec::new();
        let mut cleanups = Vec::new();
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
        scratch.begin(function)?;
        body.scalar_parameters.reserve(function.parameters.len());
        for (position, parameter) in function.parameters.iter().enumerate() {
            body.scalar_parameters
                .push((parameter.value, parameter.scalar_type));
            if scratch.retain(parameter.value, parameter.scalar_type) {
                body.insert_value(
                    parameter.value,
                    parameter.scalar_type,
                    CallableDefinition::Formal(position),
                    false,
                )?;
            }
        }
        for block in &function.blocks {
            for parameter in &block.parameters {
                if block.id == function.entry
                    && body
                        .scalar_parameters
                        .contains(&(parameter.value, parameter.scalar_type))
                {
                    // An entry block can repeat a formal, but cannot retype it.
                    continue;
                }
                if scratch.retain(parameter.value, parameter.scalar_type) {
                    body.insert_value(
                        parameter.value,
                        parameter.scalar_type,
                        CallableDefinition::Incoming(block.id),
                        false,
                    )?;
                }
            }
            for (index, node) in block.nodes().enumerate() {
                let position = (
                    block.id,
                    u32::try_from(index).map_err(|_| "callable Abstract position overflow")?,
                );
                if let O::EstablishRecord {
                    result,
                    instantiated,
                    fields,
                    ..
                } = node.operation
                {
                    for (field, actual) in instantiated.fields() {
                        if !control_only
                            && let Some(reference) = actual.as_structural()
                            && type_index.find(reference).is_some_and(|ty| {
                                matches!(
                                    ty.shape,
                                    terminal_psi::StructuralTypeShape::Reference {
                                        access: terminal_psi::StructuralAccess::MutableBorrow
                                            | terminal_psi::StructuralAccess::SharedBorrow,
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
                } else if let O::StructuralScalarFieldStore {
                    destination,
                    path,
                    field,
                    opened_callable: Some(opened),
                    value,
                    ..
                } = node.operation
                {
                    let actual = semantic_vocabulary::ScalarType::Callable(*opened);
                    if value.scalar_type != actual {
                        return Err("package callable store changed its checked value contract");
                    }
                    body.package_sites.stored_field(
                        structural_types,
                        position,
                        (destination.place(), destination.structural_type()),
                        (path, *field),
                        &terminal_psi::StructuralFieldType::Scalar(actual),
                    )?;
                } else if let O::CallStructural {
                    psi_operation,
                    callee: AbstractCallTarget::Callable { contract, .. },
                    opening: Some(opening),
                    ..
                } = node.operation
                {
                    body.package_sites.opened_call(
                        catalog,
                        *psi_operation,
                        *contract,
                        opening.admitted_contracts.clone(),
                        opening.stored_arguments.iter().copied(),
                    )?;
                }
                if !is_minimal && let Some((_, result)) = node.operation.structural_result() {
                    body.retain_structural_result(position, result.place);
                }
                let mut is_primary_invocation = false;
                if let Some(call_info) = invocation(node.operation)? {
                    let site = CallableInvocationSite::Invocation(call_info.site);
                    let projected = project_callable_invocation_indexed(
                        structural_types,
                        type_index,
                        &flow,
                        site,
                        call_info.boundary,
                        position,
                        call_info.target,
                        call_info.scalar,
                        call_info.structural,
                    );
                    is_primary_invocation = true;
                    body.retain_invocation(site, position, projected)?;
                }
                for result in &node.definitions {
                    let definition = if let O::SelectMachine { descriptor, .. } = node.operation {
                        CallableDefinition::Constructed(*descriptor)
                    } else if let O::PrimitiveScalarRead { storage_scalar, .. } = node.operation
                        && *storage_scalar != result.scalar_type
                    {
                        // An opened read narrows a public stored callable contract to a concrete
                        // result contract; verify the storage flow still reports that exact public
                        // contract so rewrites cannot silently widen or drop it.
                        let definition = opened_stored_callable_definition(
                            structural_types,
                            &flow,
                            position,
                            result.value,
                        )?;
                        if !matches!(&definition, CallableDefinition::Stored { storage_contract: Some(public), .. }
                            if semantic_vocabulary::ScalarType::Callable(*public) == *storage_scalar)
                        {
                            return Err("opened callable read changed its stored contract");
                        }
                        definition
                    } else if is_primary_invocation {
                        CallableDefinition::Invocation(position)
                    } else if is_minimal
                        || !matches!(
                            result.scalar_type,
                            semantic_vocabulary::ScalarType::Callable(_)
                        )
                    {
                        CallableDefinition::Unsupported
                    } else {
                        stored_callable_definition(&flow, position, result.value)
                            .unwrap_or(CallableDefinition::Unsupported)
                    };
                    if scratch.retain(result.value, result.scalar_type) {
                        body.insert_value(result.value, result.scalar_type, definition, false)?;
                    }
                }
                for (edge, actions) in node.operation.cleanup_rosters() {
                    if is_minimal {
                        scratch.cleanup_edges.push(edge);
                        continue;
                    }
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
                                cleanup,
                            ));
                        }
                    }
                }
                if is_minimal {
                    continue;
                }
                if let O::Return { value, .. } = node.operation {
                    body.scalar_returns.push(*value);
                } else if let O::ReturnStructural { source, .. } = node.operation {
                    body.structural_returns.push((position, *source));
                }
            }
        }
        scratch.validate()?;
        if !control_only {
            body.retain_unexposed_call_inputs(&flow, catalog, |(id, index)| {
                let node = function.block(id)?.node(index as usize)?;
                let mut operands = Vec::new();
                crate::unit_validation::function_structure::visit_operation_place_inputs(
                    node.operation,
                    |place| operands.push(place),
                );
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
        }
        let has_cleanup_successor = cleanups
            .iter()
            .any(|(_, _, _, successor, _, _)| successor.is_some());
        for (_, position, edge, successor, ordinal, cleanup) in cleanups {
            let site = CallableInvocationSite::CleanupAction {
                edge,
                action_ordinal: ordinal,
            };
            let call = project_owned_cleanup_invocation_indexed(
                structural_types,
                type_index,
                &flow,
                position,
                edge,
                successor,
                ordinal,
                cleanup,
            );
            body.retain_invocation(site, position, call)?;
        }
        if control_only {
            scratch
                .sites
                .extend(body.invocations.iter().map(|site| site.position));
            flow = crate::descriptor_results::invocation_control_flow(
                function,
                flow,
                &mut scratch.sites,
                has_cleanup_successor,
            )
            .ok_or(INVALID_FLOW)?;
        } else if !reference_fields.is_empty() {
            package_initializers.push((function.machine, reference_fields));
        }
        graph.push(flow);
        bodies.push((function.machine, body));
    }
    Ok((graph, bodies, package_initializers))
}

// Each worker reuses these tables. Only invocation operands and callable
// values are queried by the solver, but even discarded definitions and empty
// cleanup rosters must still have unique identities.
#[derive(Default)]
struct ProjectionScratch {
    sites: Vec<(semantic_vocabulary::BlockId, u32)>,
    actuals: Vec<ValueId>,
    definitions: Vec<ValueId>,
    cleanup_edges: Vec<semantic_vocabulary::EdgeId>,
}

impl ProjectionScratch {
    fn begin(&mut self, function: &PsiOptimizationFunction) -> CallableValueResult<()> {
        self.sites.clear();
        self.actuals.clear();
        self.definitions.clear();
        self.cleanup_edges.clear();
        for operation in function.operations() {
            if let Some(call) = invocation(operation)? {
                self.actuals.extend_from_slice(call.scalar);
            }
        }
        self.actuals.sort_unstable();
        self.actuals.dedup();
        Ok(())
    }

    fn retain(&mut self, value: ValueId, scalar_type: ScalarType) -> bool {
        self.definitions.push(value);
        matches!(scalar_type, ScalarType::Callable(_)) || self.actuals.binary_search(&value).is_ok()
    }

    fn validate(&mut self) -> CallableValueResult<()> {
        self.definitions.sort_unstable();
        if self.definitions.windows(2).any(|pair| pair[0] == pair[1]) {
            return Err("callable provenance has a missing or ambiguous SSA definition");
        }
        self.cleanup_edges.sort_unstable();
        if self.cleanup_edges.windows(2).any(|pair| pair[0] == pair[1]) {
            return Err("callable cleanup has an ambiguous owning edge");
        }
        Ok(())
    }
}

struct CallableInvocation<'operation> {
    site: semantic_vocabulary::InvocationSite,
    boundary: Option<semantic_vocabulary::BoundaryMachineId>,
    target: CallableInvocationTarget,
    scalar: &'operation [semantic_vocabulary::ValueId],
    structural: &'operation [terminal_psi::StructuralArgument],
}

fn invocation(kind: &O) -> CallableValueResult<Option<CallableInvocation<'_>>> {
    let operation_site =
        |operation: &O| -> CallableValueResult<semantic_vocabulary::InvocationSite> {
            Ok(semantic_vocabulary::InvocationSite::Operation(
                operation
                    .psi_operation()
                    .ok_or("callable Abstract invocation lost its operation identity")?,
            ))
        };
    match kind {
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
            };
            Ok(Some(CallableInvocation {
                site: operation_site(kind)?,
                boundary: None,
                target,
                scalar: arguments,
                structural: structural_arguments,
            }))
        }
        O::InvokeNoNormal {
            psi_edge,
            callee,
            arguments,
            structural_arguments,
            ..
        } => Ok(Some(CallableInvocation {
            site: semantic_vocabulary::InvocationSite::InvokeNoNormal(*psi_edge),
            boundary: None,
            target: CallableInvocationTarget::Machine(*callee),
            scalar: arguments,
            structural: structural_arguments,
        })),
        O::BoundaryCall {
            boundary,
            arguments,
            structural_arguments,
            ..
        } => Ok(Some(CallableInvocation {
            site: operation_site(kind)?,
            boundary: Some(*boundary),
            target: CallableInvocationTarget::Opaque,
            scalar: arguments,
            structural: structural_arguments,
        })),
        O::ExternalCompletion {
            psi_edge,
            boundary,
            arguments,
            structural_arguments,
            ..
        } => Ok(Some(CallableInvocation {
            site: semantic_vocabulary::InvocationSite::ExternalCompletion(*psi_edge),
            boundary: Some(*boundary),
            target: CallableInvocationTarget::Opaque,
            scalar: arguments,
            structural: structural_arguments,
        })),
        O::EstablishActivationClaim { .. }
        | O::ReleaseActivationClaim { .. }
        | O::SplitActivationClaim { .. }
        | O::MergeActivationClaim { .. }
        | O::EstablishNativeCodeLayout { .. }
        | O::MachineAddress { .. }
        | O::ActivateTaskRegister { .. }
        | O::ReloadSegmentDescriptors { .. }
        | O::ReadSegmentSelector { .. }
        | O::ReadTaskRegister { .. }
        | O::GlobalDescriptorTable { .. }
        | O::FxState { .. }
        | O::ObserveStorageLocation { .. }
        | O::EstablishScalarArray { .. }
        | O::EstablishStructuralArray { .. }
        | O::EstablishPrimitiveLocal { .. }
        | O::PrimitiveLocalStore { .. }
        | O::PrimitiveScalarRead { .. }
        | O::StructuralCaseMembership { .. }
        | O::ByteSequenceSubslice { .. }
        | O::ByteSequenceRead { .. }
        | O::ByteSequencePredicate { .. }
        | O::ByteSequenceEqual { .. }
        | O::ByteSequenceWrite { .. }
        | O::StructuralByteSequenceFieldByteStore { .. }
        | O::ByteSequenceStore { .. }
        | O::StructuralByteSequenceFieldStore { .. }
        | O::StructuralByteViewFieldStore { .. }
        | O::StructuralByteSequenceFieldRead { .. }
        | O::StructuralByteSequenceFieldLength { .. }
        | O::ByteSequenceLength { .. }
        | O::EstablishElementView { .. }
        | O::ElementViewLength { .. }
        | O::ElementViewRead { .. }
        | O::ElementViewWrite { .. }
        | O::ElementViewSubslice { .. }
        | O::ElementViewFixedArray { .. }
        | O::WriteOnlyPrimitiveStore { .. }
        | O::StructuralScalarFieldStore { .. }
        | O::MoveStructuralField { .. }
        | O::MoveStructuralValue { .. }
        | O::DecomposeStructuralValue { .. }
        | O::TransformContent { .. }
        | O::PackedIntegerUnary { .. }
        | O::PackedIntegerBinary { .. }
        | O::PackedFloatUnary { .. }
        | O::PackedFloatBinary { .. }
        | O::PackedIntegerTernary { .. }
        | O::PackedFloatTernary { .. }
        | O::StructuralLeafCopy { .. }
        | O::StoreStructuralField { .. }
        | O::AtomicEvent { .. }
        | O::EstablishCase { .. }
        | O::EstablishByteSequenceConcatenation { .. }
        | O::EstablishByteSequenceLiteral { .. }
        | O::EstablishTrivialAffineLocal { .. }
        | O::EstablishZeroedStructural { .. }
        | O::EstablishStructuralLocal { .. }
        | O::EstablishRecord { .. }
        | O::SelectMachine { .. }
        | O::PortWrite { .. }
        | O::RegisterAccess { .. }
        | O::IntegerConstant { .. }
        | O::WideIntegerConstant { .. }
        | O::IeeeFloatConstant { .. }
        | O::FloatResultPolicy { .. }
        | O::NearestIeeeFloatFusedMultiplyAdd { .. }
        | O::IeeeFloatCompare { .. }
        | O::BooleanConstant { .. }
        | O::StructuralScalarFieldRead { .. }
        | O::BooleanNot { .. }
        | O::BooleanEqual { .. }
        | O::IntegerEqual { .. }
        | O::IntegerLessThan { .. }
        | O::IntegerLessOrEqual { .. }
        | O::IntegerBitwiseNot { .. }
        | O::IntegerBitOp { .. }
        | O::IntegerWiden { .. }
        | O::IntegerExactCast { .. }
        | O::ScalarRepresentationView { .. }
        | O::ScalarSelect { .. }
        | O::ScalarClassify { .. }
        | O::ScalarDeclassify { .. }
        | O::IntegerBitwiseAnd { .. }
        | O::IntegerBitwiseOr { .. }
        | O::IntegerBitwiseXor { .. }
        | O::IntegerShift { .. }
        | O::IntegerArithmetic { .. }
        | O::TrappingInteger { .. }
        | O::Jump { .. }
        | O::Conditional { .. }
        | O::StructuralCase { .. }
        | O::Return { .. }
        | O::ReturnUnit { .. }
        | O::ReturnStructural { .. }
        | O::EstablishAccessReference { .. }
        | O::BorrowAt { .. }
        | O::UpgradeMutability { .. }
        | O::EstablishReference { .. }
        | O::ReleaseReference { .. }
        | O::EliminateEmpty { .. }
        | O::Crash { .. }
        | O::PrivilegeExit { .. } => Ok(None),
    }
}

#[cfg(test)]
mod tests;
