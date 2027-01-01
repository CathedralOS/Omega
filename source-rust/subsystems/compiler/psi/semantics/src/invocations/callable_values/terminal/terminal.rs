// Projects lowered `TerminalModule` operations, terminators, and cleanup
// rosters into `CallableValueProgram` / `CallableValueRows` and computes
// boundary-call reach.
//
// `project_callable_values` starts from the module's reference descriptor
// graph, narrows conservative package-call write footprints via
// `local_call_writes::refine_package_writes`, and then projects each machine
// sequentially into a `CallableValueBody` holding
// its SSA definitions, call invocations, cleanup calls, package sites, and
// unexposed exclusive inputs. `boundary_call_reach` and `boundary_call_reach_in`
// run `reachable_callable_invocations` over that projection to report the exact
// reached machines and boundary demands under a set of provider bindings.
//
// `CallableValuePreparationError` preserves structured `DescriptorGraphError`
// coordinates so callers can classify a missing boundary at the exact failed
// `(block, index)` operation without searching by a possibly duplicate
// `OperationId`.

// This module adapts already-lowered `TerminalPsi` into the shared
// `callable_values` representation and reports boundary demand. It does not
// admit provider selections or check callable contract refinement (those live
// in `callable_envelopes` and build admission).

use super::*;
use terminal_psi::{OperationKind as O, TerminalModule, Terminator};

mod local_call_writes;

/// Follow selected providers through the same actuals and returned code values
/// as ordinary calls. Making their bodies independent entry roots would lose
/// that substitution and could activate code the caller never invokes.
pub(crate) fn terminal_callable_values_with_boundary_implementations<'a>(
    module: &'a TerminalModule,
    implementations: &[CallableBoundaryImplementation],
) -> Result<CallableValueProgram<'a>, String> {
    check_declared_implementations(module, implementations)?;
    terminal_callable_values(module)?
        .with_boundary_implementations(implementations)
        .map_err(str::to_owned)
}

/// Apply the bindings to an already built program, refusing them with the
/// same reasons and in the same order as
/// `terminal_callable_values_with_boundary_implementations`.
pub(crate) fn bind_declared_implementations<'p>(
    module: &TerminalModule,
    program: Result<CallableValueView<'p>, &CallableValuePreparationError>,
    implementations: &[CallableBoundaryImplementation],
) -> Result<BoundCallableValues<'p>, String> {
    check_declared_implementations(module, implementations)?;
    let program = program.map_err(|error| error.clone().in_module(module))?;
    BoundCallableValues::new(program, implementations).map_err(str::to_owned)
}

fn check_declared_implementations(
    module: &TerminalModule,
    implementations: &[CallableBoundaryImplementation],
) -> Result<(), String> {
    if implementations.iter().any(|binding| {
        module.boundary_machine(binding.boundary).is_none()
            || module.machine(binding.machine).is_none()
    }) {
        return Err("callable boundary implementation has an absent requirement or body".into());
    }
    Ok(())
}

/// Boundary demand and the exact machines invoked by the same callable analysis.
/// A directly invoked selected body can be reached without its boundary ID.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReachedBoundaryCalls {
    pub boundaries: Vec<BoundaryMachineId>, // Sorted deduplicated boundary requirements reached from entry.
    pub reached_machines: Vec<MachineId>, // Sorted machine bodies reached from entry (including bound providers).
}

/// Find actual boundary invocations from an entry, including selected code,
/// terminal edges and cleanup calls. Retaining a boundary header or descriptor
/// alone does not make it a demand for executable supply.
pub fn reached_boundary_calls(
    module: &TerminalModule,
    entry: MachineId,
    implementations: &[CallableBoundaryImplementation],
) -> Result<Vec<BoundaryMachineId>, String> {
    Ok(boundary_call_reach(module, entry, implementations)?.boundaries)
}

/// Keep machine reach and boundary demand paired to one actual-argument query.
pub fn boundary_call_reach(
    module: &TerminalModule,
    entry: MachineId,
    implementations: &[CallableBoundaryImplementation],
) -> Result<ReachedBoundaryCalls, String> {
    check_declared_implementations(module, implementations)?;
    let program = terminal_callable_values(module)?;
    let values = BoundCallableValues::new(&program, implementations).map_err(str::to_owned)?;
    boundary_call_reach_in(module, &values, entry)
}

// A foreign registrar enters a callback without passing its own actuals.
// Bind each admitted entry to its exact call site, not to every use of the
// boundary declaration. Several callback slots can share one registrar.
pub fn callback_roots(module: &TerminalModule) -> Result<CallableInvocationRoots, String> {
    // Installed entries have a separate roster. Their provider demand begins
    // at the reached installation, just as for an ordinary registrar. Keep
    // the owning machine and operation together when grouping the arrivals.
    let mut callbacks: Vec<_> = module
        .interfaces
        .callback_applications
        .iter()
        .chain(
            module
                .interfaces
                .installed_interrupt_registrations
                .iter()
                .flat_map(|registration| &registration.callbacks),
        )
        .filter(|callback| callback.entry_admitted && callback.boundary.is_some())
        .collect();
    callbacks.sort_unstable_by_key(|callback| (callback.registrar_machine, callback.registrar));
    let mut roots = CallableInvocationRoots::new();
    for group in callbacks.chunk_by(|left, right| {
        (left.registrar_machine, left.registrar) == (right.registrar_machine, right.registrar)
    }) {
        let mut entries = Vec::with_capacity(group.len());
        for callback in group {
            let mut bodies = module
                .machines
                .iter()
                .filter(|machine| machine.declaration.as_ref() == Some(&callback.body));
            let (Some(body), None) = (bodies.next(), bodies.next()) else {
                return Err("admitted callback has no unique entry machine".into());
            };
            entries.push(body.id);
        }
        entries.sort_unstable();
        entries.dedup();
        roots.push(CallableInvocationRoot {
            caller: group[0].registrar_machine,
            operation: group[0].registrar,
            entries,
        });
    }
    Ok(roots)
}

/// `boundary_call_reach` over a program the caller already built and bound.
/// Callers that ask about many entries under one binding set build the
/// program once instead of once per entry.
pub fn boundary_call_reach_in<'p>(
    module: &TerminalModule,
    values: impl Into<CallableValueView<'p>>,
    entry: MachineId,
) -> Result<ReachedBoundaryCalls, String> {
    let callbacks = callback_roots(module)?;
    boundary_call_reach_in_with_callbacks(module, values, entry, &callbacks)
}

/// `boundary_call_reach_in` reusing callback roots computed once for `module`.
pub fn boundary_call_reach_in_with_callbacks<'p>(
    module: &TerminalModule,
    values: impl Into<CallableValueView<'p>>,
    entry: MachineId,
    callbacks: &CallableInvocationRoots,
) -> Result<ReachedBoundaryCalls, String> {
    let values = values.into();
    let mut roots = vec![entry];
    // A step enters its worker with the arguments retained by preparation.
    // Keep these roots separate from ordinary calls with immediate actuals.
    let reached = loop {
        let reached =
            reachable_callable_invocations_with_roots(values, roots.iter().copied(), callbacks)?;
        let previous = roots.len();
        for row in &reached.invocations {
            let Some(id) = row.invocation.boundary else {
                continue;
            };
            let declaration = module
                .boundary_machine(id)
                .ok_or("reached invocation has no exact boundary declaration")?;
            if let Some(worker) = crate::calls::owned_activation::step_worker(module, declaration)?
                && !roots.contains(&worker)
            {
                roots.push(worker);
            }
        }
        if roots.len() == previous {
            break reached;
        }
    };
    let mut boundaries = Vec::new();
    for row in &reached.invocations {
        if let Some(boundary) = row.invocation.boundary {
            boundaries.push(boundary);
        }
        match &row.target {
            ReachedCallableTarget::Callable(values) => {
                for ceiling in &values.unresolved_ceilings {
                    let contract = module
                        .execution
                        .callables
                        .contract(*ceiling)
                        .ok_or("reached callable has no exact unresolved contract")?;
                    if !contract.envelope.invocations.is_empty() {
                        return Err("unresolved callable arrivals need their complete boundary demand representation".into());
                    }
                }
            }
            ReachedCallableTarget::Opaque if row.invocation.boundary.is_none() => {
                return Err(
                    "reached opaque invocation has no boundary or callable contract".into(),
                );
            }
            ReachedCallableTarget::Declaration(_) | ReachedCallableTarget::Opaque => {}
        }
    }
    if !boundaries.is_sorted() {
        boundaries.sort_unstable();
    }
    boundaries.dedup();
    Ok(ReachedBoundaryCalls {
        boundaries,
        reached_machines: reached.reached_machines,
    })
}

/// Keep the failed storage site until the caller chooses its diagnostic.
/// Projection failures still carry their existing text; neither variant grants
/// execution or skips the shared eager graph preparation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CallableValuePreparationError {
    StorageFlow(crate::descriptor_results::DescriptorGraphError),
    Projection(std::borrow::Cow<'static, str>),
}

impl CallableValuePreparationError {
    /// Classify only an absent declaration at the exact failed operation.
    /// The public graph-error guard retains its unique machine/block rules.
    /// Index the retained point rather than searching by a possibly duplicate
    /// operation ID, and reuse the operation's ordinary invocation decoder.
    pub fn missing_boundary(&self, module: &TerminalModule) -> Option<BoundaryMachineId> {
        let Self::StorageFlow(error) = self else {
            return None;
        };
        let _ = error.operation(module)?;
        let (block, index) = error.position()?;
        let operation = module
            .machine(error.machine())?
            .block(&block)?
            .operations
            .get(usize::try_from(index).ok()?)?;
        let terminal_psi::TargetMachineCallable::Boundary(boundary) =
            operation.declared_invocation()?.callee
        else {
            return None;
        };
        module
            .boundary_machine(boundary)
            .is_none()
            .then_some(boundary)
    }

    /// Preserve the established String API's exact failure description.
    pub fn in_module(self, module: &TerminalModule) -> String {
        match self {
            Self::StorageFlow(error) => format!(
                "callable provenance cannot reconstruct current Terminal storage flow: {}",
                error.in_module(module),
            ),
            Self::Projection(message) => message.into_owned(),
        }
    }
}

impl From<String> for CallableValuePreparationError {
    fn from(message: String) -> Self {
        Self::Projection(std::borrow::Cow::Owned(message))
    }
}

impl From<&str> for CallableValuePreparationError {
    fn from(message: &str) -> Self {
        Self::Projection(std::borrow::Cow::Owned(message.to_owned()))
    }
}

/// Project current executable Terminal operations into the shared value query.
pub fn terminal_callable_values(
    module: &TerminalModule,
) -> Result<CallableValueProgram<'_>, String> {
    terminal_callable_values_with_error_context(module).map_err(|error| error.in_module(module))
}

/// The same projection with its structured preparation failure retained.
fn terminal_callable_values_with_error_context(
    module: &TerminalModule,
) -> Result<CallableValueProgram<'_>, CallableValuePreparationError> {
    let graph = crate::descriptor_results::terminal_reference_graph_from(
        module,
        module.machines.iter().map(|machine| machine.id),
    )
    .map_err(CallableValuePreparationError::StorageFlow)?;
    let type_index =
        crate::descriptor_lifetimes::StructuralTypeIndex::new(&module.types.structural_types);
    let packages = crate::packages::check_package_sites_indexed(module, &type_index)?;
    project_callable_values(module, &type_index, graph, &packages)
}

/// The same projection, adapting the reference rows with the shared
/// analyses' sorted machines and zeroed-case table instead of preparing them
/// again.
///
/// The program owns its rows because the native compiler builds the same
/// type from rows it owns, and a row cannot be copied out of the shared
/// family. The rows are the ones `terminal_reference_graph_from` returns for
/// every machine.
/// Build the module's owned callable-value rows once through a shared
/// `ModuleAnalyses` bundle while preserving structured preparation errors.
pub fn prepare_callable_value_rows(
    module: &TerminalModule,
) -> Result<CallableValueRows, CallableValuePreparationError> {
    let analyses = crate::module_analyses::ModuleAnalyses::new(module)
        .map_err(CallableValuePreparationError::StorageFlow)?;
    terminal_callable_values_in(&analyses).map(CallableValueProgram::into_rows)
}

pub(crate) fn terminal_callable_values_in<'m>(
    analyses: &crate::module_analyses::ModuleAnalyses<'m>,
) -> Result<CallableValueProgram<'m>, CallableValuePreparationError> {
    let module = analyses.module();
    let graph = analyses
        .callable_reference_rows()
        .into_iter()
        .collect::<Result<Vec<_>, _>>()
        .map_err(CallableValuePreparationError::StorageFlow)?;
    project_callable_values(module, analyses.types(), graph, analyses.package_sites()?)
}

fn project_callable_values<'m>(
    module: &'m TerminalModule,
    type_index: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    mut graph: Vec<DescriptorMachine>,
    packages: &crate::packages::CheckedPackageSites,
) -> Result<CallableValueProgram<'m>, CallableValuePreparationError> {
    local_call_writes::refine_package_writes(module, type_index, &mut graph, packages);
    // Each machine and each cleanup caller looks up its row by identity.
    // Sorting (identity, position) pairs keeps the first row for an identity
    // first, which is the row a front-to-back search would return.
    let mut flow_positions = graph
        .iter()
        .enumerate()
        .map(|(position, row)| (row.id, position))
        .collect::<Vec<_>>();
    if !flow_positions.is_sorted() {
        flow_positions.sort_unstable();
    }
    let flow_of = |machine: semantic_vocabulary::MachineId| {
        let first = flow_positions.partition_point(|(id, _)| *id < machine);
        flow_positions
            .get(first)
            .filter(|(id, _)| *id == machine)
            .map(|(_, position)| &graph[*position])
    };
    let project_machine = |machine: &terminal_psi::TerminalMachine| -> Result<
        (semantic_vocabulary::MachineId, CallableValueBody),
        CallableValuePreparationError,
    > {
        let flow = flow_of(machine.id)
            .ok_or("callable provenance machine lost its current Terminal storage flow")?;
        let mut body = CallableValueBody {
            scalar_result: machine.result.scalar().map(|result| result.scalar_type),
            structural_result: machine
                .result
                .structural()
                .map(|result| result.structural_type),
            structural_parameters: machine
                .structural_parameters
                .iter()
                .map(|parameter| (parameter.structural_type, parameter.access))
                .collect(),
            ..Default::default()
        };
        let mut cleanups = Vec::new();
        for (position, parameter) in machine.parameters.iter().enumerate() {
            body.scalar_parameters
                .push((parameter.id, parameter.scalar_type));
            body.insert_value(
                parameter.id,
                parameter.scalar_type,
                CallableDefinition::Formal(position),
                false,
            )?;
        }
        for block in &machine.blocks {
            for parameter in &block.parameters {
                body.insert_value(
                    parameter.id,
                    parameter.scalar_type,
                    CallableDefinition::Incoming(block.id),
                    block.id == machine.entry,
                )?;
            }
            for (index, operation) in block.operations.iter().enumerate() {
                let position = (
                    block.id,
                    u32::try_from(index).map_err(|_| "callable Terminal position overflow")?,
                );
                match &operation.kind {
                    O::EstablishRecord { fields } => {
                        for field in fields {
                            if let Some(actual) =
                                packages.field_type(machine.id, operation.id, field.field)
                            {
                                let record = operation
                                    .result
                                    .as_structural()
                                    .ok_or("package construction lost its result")?;
                                body.package_sites.record_field(
                                    &module.types.structural_types,
                                    position,
                                    record,
                                    field.field,
                                    actual,
                                )?;
                            }
                        }
                    }
                    O::StructuralScalarFieldStore {
                        destination,
                        path,
                        field,
                        ..
                    } => {
                        if let Some(actual) = packages.stored_field_type(machine.id, operation.id) {
                            let root = machine
                                .structural_place_type(*destination)
                                .ok_or("package callable store lost its destination type")?;
                            body.package_sites.stored_field(
                                &module.types.structural_types,
                                position,
                                (*destination, root),
                                (path, *field),
                                actual,
                            )?;
                        }
                    }
                    O::CallMachine {
                        structural_arguments,
                        ..
                    } => {
                        if let Some(contract) =
                            packages.invocation_contract(machine.id, operation.id)
                        {
                            let arguments =
                                (0..structural_arguments.len()).filter_map(|argument_index| {
                                    packages
                                        .invocation_argument(
                                            machine.id,
                                            operation.id,
                                            argument_index,
                                        )
                                        .map(|argument_type| (argument_index, argument_type))
                                });
                            body.package_sites.opened_call(
                                &module.execution.callables,
                                operation.id,
                                contract,
                                packages
                                    .admitted_invocation_contracts(module, machine.id, operation.id)
                                    .ok_or("package call lacks its checked witness tuple")?,
                                arguments,
                            )?;
                        }
                    }
                    O::CpuSupports { .. }
                    | O::ActivateTaskRegister { .. }
                    | O::PackedIntegerUnary { .. }
                    | O::PackedIntegerBinary { .. }
                    | O::PackedIntegerTernary { .. }
                    | O::PackedFloatUnary { .. }
                    | O::PackedFloatBinary { .. }
                    | O::PackedFloatTernary { .. }
                    | O::ReadTaskRegister { .. }
                    | O::ReloadSegmentDescriptors { .. }
                    | O::ReadSegmentSelector { .. }
                    | O::ReadScalarApplication { .. }
                    | O::EstablishNativeCodeLayout { .. }
                    | O::MachineAddress { .. }
                    | O::BorrowAt { .. }
                    | O::UpgradeMutability { .. }
                    | O::StorageAddress { .. }
                    | O::StorageAlignment { .. }
                    | O::FixedArrayLength { .. }
                    | O::GlobalDescriptorTable { .. }
                    | O::FxState { .. }
                    | O::EstablishAccessReference { .. }
                    | O::EstablishReference { .. }
                    | O::ReleaseReference { .. }
                    | O::EstablishScalarArray { .. }
                    | O::EstablishActivationClaim { .. }
                    | O::ReleaseActivationClaim { .. }
                    | O::SplitActivationClaim { .. }
                    | O::MergeActivationClaim { .. }
                    | O::EstablishStructuralArray { .. }
                    | O::EstablishZeroedStructural { .. }
                    | O::EstablishStructuralLocal { .. }
                    | O::EstablishPrimitiveLocal { .. }
                    | O::PrimitiveScalarRead { .. }
                    | O::StructuralByteSequenceFieldLength { .. }
                    | O::StructuralByteSequenceFieldByteStore { .. }
                    | O::WriteOnlyPrimitiveStore { .. }
                    | O::ByteSequenceStore { .. }
                    | O::StructuralByteSequenceFieldStore { .. }
                    | O::StructuralByteViewFieldStore { .. }
                    | O::StructuralByteSequenceFieldRead { .. }
                    | O::MoveStructuralField { .. }
                    | O::StoreStructuralField { .. }
                    | O::EstablishScalarCase { .. }
                    | O::EstablishStructuralCase { .. }
                    | O::StructuralCaseMembership { .. }
                    | O::MoveStructuralValue { .. }
                    | O::DecomposeStructuralValue { .. }
                    | O::TransformContent { .. }
                    | O::StructuralLeafCopy { .. }
                    | O::StructuralCaseLeafCopy { .. }
                    | O::EstablishByteSequenceConcatenation { .. }
                    | O::EstablishByteSequenceLiteral { .. }
                    | O::ByteSequenceLength { .. }
                    | O::ByteSequenceRead { .. }
                    | O::ByteSequenceWrite { .. }
                    | O::ByteSequenceSubslice { .. }
                    | O::ByteSequencePredicate { .. }
                    | O::ByteSequenceEqual { .. }
                    | O::EstablishElementView { .. }
                    | O::EstablishMutableElementView { .. }
                    | O::ElementViewLength { .. }
                    | O::ElementViewRead { .. }
                    | O::ElementViewSubslice { .. }
                    | O::ElementViewFixedArray { .. }
                    | O::ElementViewWrite { .. }
                    | O::EstablishTrivialAffineLocal { .. }
                    | O::SelectMachine { .. }
                    | O::Call { .. }
                    | O::CallUnit { .. }
                    | O::CallStructuralScalar { .. }
                    | O::CallStructural { .. }
                    | O::CallStructuralWithScalarArguments { .. }
                    | O::BoundaryCall { .. }
                    | O::PortWrite { .. }
                    | O::RegisterAccess { .. }
                    | O::IntegerConstant { .. }
                    | O::BooleanConstant { .. }
                    | O::IeeeFloatConstant { .. }
                    | O::FloatResultPolicy { .. }
                    | O::IeeeFloatCompare { .. }
                    | O::ScalarRepresentationView { .. }
                    | O::NearestIeeeFloatFusedMultiplyAdd { .. }
                    | O::ScalarStructuralField { .. }
                    | O::BooleanNot { .. }
                    | O::BooleanEqual { .. }
                    | O::IntegerEqual { .. }
                    | O::IntegerLessThan { .. }
                    | O::IntegerLessOrEqual { .. }
                    | O::IntegerBitwiseNot { .. }
                    | O::IntegerBitOp { .. }
                    | O::IntegerWiden { .. }
                    | O::IntegerExactCast { .. }
                    | O::IntegerBitwiseAnd { .. }
                    | O::IntegerBitwiseOr { .. }
                    | O::IntegerBitwiseXor { .. }
                    | O::WrappingIntegerShiftLeft { .. }
                    | O::WrappingIntegerShiftRight { .. }
                    | O::ExactIntegerShiftLeft { .. }
                    | O::ExactIntegerShiftRight { .. }
                    | O::ExactIntegerAdd { .. }
                    | O::ExactIntegerSubtract { .. }
                    | O::ExactIntegerMultiply { .. }
                    | O::ExactIntegerDivide { .. }
                    | O::ExactIntegerRemainder { .. }
                    | O::WrappingIntegerDivide { .. }
                    | O::WrappingIntegerRemainder { .. }
                    | O::SaturatingIntegerDivide { .. }
                    | O::SaturatingIntegerRemainder { .. }
                    | O::WrappingIntegerAdd { .. }
                    | O::SaturatingIntegerAdd { .. }
                    | O::WrappingIntegerSubtract { .. }
                    | O::SaturatingIntegerSubtract { .. }
                    | O::WrappingIntegerMultiply { .. }
                    | O::SaturatingIntegerMultiply { .. }
                    | O::TrappingInteger { .. }
                    | O::AtomicAccess { .. }
                    | O::AtomicFence { .. }
                    | O::ScalarSelect { .. }
                    | O::ScalarClassify { .. }
                    | O::ScalarDeclassify { .. }
                    | O::ReclassifyStorage { .. } => {}
                }
                if let Some(result) = operation.result.as_structural() {
                    body.retain_structural_result(position, result.place);
                }
                if let Some((target, scalar, structural)) = invocation(&operation.kind) {
                    let site =
                        CallableInvocationSite::Invocation(InvocationSite::Operation(operation.id));
                    match project_callable_invocation_indexed(
                        &module.types.structural_types,
                        type_index,
                        flow,
                        site,
                        match operation.kind {
                            O::BoundaryCall { boundary, .. } => Some(boundary),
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
                let Some(result) = operation.result.as_scalar() else {
                    continue;
                };
                let definition = match &operation.kind {
                    O::SelectMachine { descriptor } => CallableDefinition::Constructed(*descriptor),
                    O::PrimitiveScalarRead { .. }
                        if packages.projected_field(machine.id, operation.id).is_some() =>
                    {
                        opened_stored_callable_definition(
                            &module.types.structural_types,
                            flow,
                            position,
                            result.id,
                        )?
                    }
                    O::ElementViewRead {
                        source,
                        index,
                        obligation,
                        path,
                        ..
                    } if matches!(result.scalar_type, ScalarType::Callable(_)) => {
                        let root = *flow
                            .place_types
                            .get(&source.place)
                            .ok_or("callable element view read lost its structural type")?;
                        let index_segment = terminal_psi::StructuralPathSegment::RuntimeIndex {
                            index: *index,
                            obligation: *obligation,
                        };
                        let resolved = if source.path.is_empty() && path.is_empty() {
                            crate::resolved_structural_path(
                                type_index,
                                root,
                                std::slice::from_ref(&index_segment),
                            )?
                        } else {
                            let mut selected =
                                Vec::with_capacity(source.path.len() + 1 + path.len());
                            selected.extend_from_slice(&source.path);
                            selected.push(index_segment);
                            selected.extend_from_slice(path);
                            crate::resolved_structural_path(type_index, root, &selected)?
                        };
                        CallableDefinition::Stored {
                            position,
                            location: DescriptorLocation {
                                root: source.place,
                                path: resolved,
                            },
                            storage_contract: None,
                        }
                    }
                    _ if body.has_primary_invocation(position) => {
                        CallableDefinition::Invocation(position)
                    }
                    O::BoundaryCall { .. } => CallableDefinition::Opaque,
                    _ => stored_callable_definition(flow, position, result.id)
                        .unwrap_or(CallableDefinition::Unsupported),
                };
                body.insert_value(result.id, result.scalar_type, definition, false)?;
            }
            let position = (
                block.id,
                u32::try_from(block.operations.len())
                    .map_err(|_| "callable Terminal return position overflow")?,
            );
            let terminal_call = match &block.terminator {
                Terminator::InvokeNoNormal {
                    edge,
                    callee,
                    arguments,
                    structural_arguments,
                    ..
                } => Some((
                    CallableInvocationSite::Invocation(InvocationSite::InvokeNoNormal(*edge)),
                    CallableInvocationTarget::Machine(*callee),
                    None,
                    arguments.as_slice(),
                    structural_arguments.as_slice(),
                )),
                Terminator::ExternalCompletion {
                    edge,
                    boundary,
                    arguments,
                    structural_arguments,
                    ..
                } => Some((
                    CallableInvocationSite::Invocation(InvocationSite::ExternalCompletion(*edge)),
                    CallableInvocationTarget::Opaque,
                    Some(*boundary),
                    arguments.as_slice(),
                    structural_arguments.as_slice(),
                )),
                _ => None,
            };
            if let Some((site, target, boundary, scalar, structural)) = terminal_call {
                match project_callable_invocation_indexed(
                    &module.types.structural_types,
                    type_index,
                    flow,
                    site,
                    boundary,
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
            let mut successor_edges: Option<Vec<(EdgeId, BlockId)>> = None;
            for (edge, actions) in block.terminator.cleanup_rosters() {
                if body
                    .retain_cleanup_actions(edge, actions.to_vec())
                    .is_some()
                {
                    return Err("callable cleanup has an ambiguous owning edge".into());
                }
                for (ordinal, action) in actions.iter().enumerate() {
                    if let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(cleanup) = action
                    {
                        let edges = successor_edges
                            .get_or_insert_with(|| block.terminator.successor_edges());
                        let successor = edges.iter().position(|(id, _)| *id == edge);
                        cleanups.push((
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
            match block.terminator {
                Terminator::Return { value, .. } => body.scalar_returns.push(value),
                Terminator::ReturnStructural { source, .. } => {
                    body.structural_returns.push((position, source))
                }
                Terminator::EliminateEmpty { .. }
                | Terminator::InvokeNoNormal { .. }
                | Terminator::ExternalCompletion { .. }
                | Terminator::Jump { .. }
                | Terminator::Conditional { .. }
                | Terminator::StructuralCase { .. }
                | Terminator::ReturnUnit { .. }
                | Terminator::Crash { .. }
                | Terminator::PrivilegeExit { .. } => {}
            }
        }
        let sorted_blocks: std::cell::OnceCell<Vec<(BlockId, usize)>> = std::cell::OnceCell::new();
        body.retain_unexposed_call_inputs(flow, &module.execution.callables, |(id, index)| {
            let block = if machine.blocks.len() > 8 {
                let entries = sorted_blocks.get_or_init(|| {
                    let mut entries: Vec<_> = machine
                        .blocks
                        .iter()
                        .enumerate()
                        .map(|(position, block)| (block.id, position))
                        .collect();
                    if !entries.is_sorted_by_key(|(entry_id, _)| *entry_id) {
                        entries.sort_unstable_by_key(|(entry_id, _)| *entry_id);
                    }
                    entries
                });
                let first = entries.partition_point(|(entry_id, _)| *entry_id < id);
                entries
                    .get(first)
                    .filter(|(entry_id, _)| *entry_id == id)
                    .map(|(_, position)| &machine.blocks[*position])?
            } else {
                machine.block(&id)?
            };
            if let Some(operation) = block.operations.get(index as usize) {
                let mut roots = Vec::new();
                operation.kind.visit_storage_uses_with_arguments(
                    |_| true,
                    |storage, _| roots.extend(crate::storage::storage_use_root(storage)),
                );
                Some(roots)
            } else if index as usize == block.operations.len() {
                let mut roots = Vec::new();
                block.terminator.visit_storage_uses_with_arguments(
                    |_| true,
                    |projection| roots.push(projection.root),
                );
                Some(roots)
            } else {
                None
            }
        });
        for (position, edge, successor, ordinal, cleanup) in cleanups {
            let site = CallableInvocationSite::CleanupAction {
                edge,
                action_ordinal: ordinal,
            };
            let call = project_owned_cleanup_invocation_indexed(
                &module.types.structural_types,
                type_index,
                flow,
                position,
                edge,
                successor,
                ordinal,
                cleanup,
            );
            match call {
                Ok(call) => {
                    body.retain_invocation(site, position, Ok(call))?;
                }
                Err(reason) => {
                    body.retain_invocation(site, position, Err(reason))?;
                }
            }
        }
        Ok((machine.id, body))
    };
    let mut bodies = module
        .machines
        .iter()
        .map(project_machine)
        .collect::<Result<Vec<_>, _>>()?;
    if !bodies.is_sorted_by_key(|(id, _)| *id) {
        bodies.sort_unstable_by_key(|(id, _)| *id);
    }
    if bodies.windows(2).any(|pair| pair[0].0 == pair[1].0) {
        return Err("callable provenance has duplicate Terminal machine identities".into());
    }
    if graph.len() > 1 && !graph.is_sorted_by_key(|row| row.id) {
        graph.sort_unstable_by_key(|row| row.id);
    }
    Ok(CallableValueProgram {
        catalog: &module.execution.callables,
        structural_types: &module.types.structural_types,
        graph,
        bodies,
    })
}

fn invocation(
    kind: &O,
) -> Option<(
    CallableInvocationTarget,
    &[ValueId],
    &[terminal_psi::StructuralArgument],
)> {
    match kind {
        O::Call {
            callee, arguments, ..
        } => Some((CallableInvocationTarget::Machine(*callee), arguments, &[])),
        O::CallUnit {
            callee,
            arguments,
            structural_arguments,
            ..
        }
        | O::CallStructuralScalar {
            callee,
            arguments,
            structural_arguments,
            ..
        }
        | O::CallStructuralWithScalarArguments {
            callee,
            arguments,
            structural_arguments,
            ..
        } => Some((
            CallableInvocationTarget::Machine(*callee),
            arguments,
            structural_arguments,
        )),
        O::CallStructural {
            callee,
            structural_arguments,
            ..
        } => Some((
            CallableInvocationTarget::Machine(*callee),
            &[],
            structural_arguments,
        )),
        O::CallMachine {
            callee,
            contract,
            arguments,
            structural_arguments,
            ..
        } => Some((
            CallableInvocationTarget::Value(*callee, *contract),
            arguments,
            structural_arguments,
        )),
        O::BoundaryCall {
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

pub fn project_callable_invocation(
    types: &[StructuralTypeDeclaration],
    flow: &DescriptorMachine,
    site: CallableInvocationSite,
    boundary: Option<BoundaryMachineId>,
    position: DescriptorPosition,
    target: CallableInvocationTarget,
    scalar_arguments: &[ValueId],
    structural_arguments: &[terminal_psi::StructuralArgument],
) -> CallableValueResult<CallableInvocation> {
    project_callable_invocation_with(
        types,
        None,
        flow,
        site,
        boundary,
        position,
        target,
        scalar_arguments,
        structural_arguments,
    )
}

pub fn project_callable_invocation_indexed(
    types: &[StructuralTypeDeclaration],
    type_index: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    flow: &DescriptorMachine,
    site: CallableInvocationSite,
    boundary: Option<BoundaryMachineId>,
    position: DescriptorPosition,
    target: CallableInvocationTarget,
    scalar_arguments: &[ValueId],
    structural_arguments: &[terminal_psi::StructuralArgument],
) -> CallableValueResult<CallableInvocation> {
    project_callable_invocation_with(
        types,
        Some(type_index),
        flow,
        site,
        boundary,
        position,
        target,
        scalar_arguments,
        structural_arguments,
    )
}

fn project_callable_invocation_with(
    types: &[StructuralTypeDeclaration],
    type_index: Option<&crate::descriptor_lifetimes::StructuralTypeIndex<'_>>,
    flow: &DescriptorMachine,
    site: CallableInvocationSite,
    boundary: Option<BoundaryMachineId>,
    position: DescriptorPosition,
    target: CallableInvocationTarget,
    scalar_arguments: &[ValueId],
    structural_arguments: &[terminal_psi::StructuralArgument],
) -> CallableValueResult<CallableInvocation> {
    let mut locations = Vec::with_capacity(structural_arguments.len());
    let mut structural_actual_types = Vec::with_capacity(structural_arguments.len());
    for actual in structural_arguments {
        let root = *flow
            .place_types
            .get(&actual.place)
            .ok_or("callable actual lost its exact structural declaration")?;
        // A lent element of a byte sequence has no declaration of its own; its
        // actual type is the primitive carrier the borrowed formal declares.
        let projected = match type_index {
            Some(indexed) => crate::runtime_structural_path_tip(indexed, root, &actual.path)
                .map(|selected| selected.id)
                .or_else(|| {
                    crate::borrowed_projection_type(types.iter(), root, &actual.path, None)
                }),
            None => crate::borrowed_projection_type(types.iter(), root, &actual.path, None),
        }
        .ok_or("callable actual has no exact structural type")?;
        // The invocation records its actual at this evaluation point. A
        // query that substitutes a stored callable must separately resolve
        // the descriptor contents at that point.
        let resolved_path = match type_index {
            Some(indexed) => crate::resolved_structural_path(indexed, root, &actual.path)?,
            None => crate::resolved_structural_path(types.iter(), root, &actual.path)?,
        };
        locations.push(DescriptorLocation {
            root: actual.place,
            path: resolved_path,
        });
        structural_actual_types.push((projected, actual.access));
    }
    Ok(CallableInvocation {
        operation: site.operation(),
        site,
        boundary,
        position,
        successor: None,
        target,
        scalar_arguments: scalar_arguments.to_vec(),
        structural_arguments: locations,
        structural_actual_types,
    })
}

/// Project the exact ordinary owned call already retained by the descriptor
/// graph. Its producer validates carrier selection, formal ownership and the
/// source actual; this query does not manufacture a special cleanup signature.
pub fn project_owned_cleanup_invocation(
    types: &[StructuralTypeDeclaration],
    flow: &DescriptorMachine,
    position: DescriptorPosition,
    edge: EdgeId,
    successor: Option<usize>,
    action_ordinal: u32,
    cleanup: &terminal_psi::OwnedCleanupInvocation,
) -> CallableValueResult<CallableInvocation> {
    project_owned_cleanup_invocation_with(
        types,
        None,
        flow,
        position,
        edge,
        successor,
        action_ordinal,
        cleanup,
    )
}

pub fn project_owned_cleanup_invocation_indexed(
    types: &[StructuralTypeDeclaration],
    type_index: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    flow: &DescriptorMachine,
    position: DescriptorPosition,
    edge: EdgeId,
    successor: Option<usize>,
    action_ordinal: u32,
    cleanup: &terminal_psi::OwnedCleanupInvocation,
) -> CallableValueResult<CallableInvocation> {
    project_owned_cleanup_invocation_with(
        types,
        Some(type_index),
        flow,
        position,
        edge,
        successor,
        action_ordinal,
        cleanup,
    )
}

fn project_owned_cleanup_invocation_with(
    types: &[StructuralTypeDeclaration],
    type_index: Option<&crate::descriptor_lifetimes::StructuralTypeIndex<'_>>,
    flow: &DescriptorMachine,
    position: DescriptorPosition,
    edge: EdgeId,
    successor: Option<usize>,
    action_ordinal: u32,
    cleanup: &terminal_psi::OwnedCleanupInvocation,
) -> CallableValueResult<CallableInvocation> {
    let retained = flow
        .invocation(
            position,
            crate::descriptor_results::DescriptorInvocationOwner::Cleanup {
                edge,
                action_ordinal,
            },
        )
        .ok_or("callable cleanup lost its exact retained owned call")?;
    let actuals = cleanup.module_invocation();
    let mut invocation = project_callable_invocation_with(
        types,
        type_index,
        flow,
        CallableInvocationSite::CleanupAction {
            edge,
            action_ordinal,
        },
        None,
        position,
        CallableInvocationTarget::Machine(actuals.callee),
        actuals.arguments,
        actuals.structural_arguments,
    )?;
    if retained.callee() != Some(actuals.callee)
        || !retained.scalar_arguments.is_empty()
        || retained.arguments.len() != invocation.structural_arguments.len()
        || !retained
            .arguments
            .iter()
            .zip(&invocation.structural_arguments)
            .all(|(retained, actual)| retained.as_ref() == Some(actual))
        || invocation.structural_actual_types
            != [(
                cleanup.structural_type,
                terminal_psi::StructuralAccess::Owned,
            )]
    {
        return Err("callable cleanup differs from its retained owned actual call");
    }
    invocation.successor = successor;
    Ok(invocation)
}

pub fn stored_callable_definition(
    flow: &DescriptorMachine,
    position: DescriptorPosition,
    value: ValueId,
) -> Option<CallableDefinition> {
    let mut reads =
        flow.scalar_payload_reads
            .get(&position)?
            .iter()
            .filter_map(|(location, term)| {
                matches!(term, ScalarTerm::Value { id, .. } if *id == value).then_some(location)
            });
    let location = reads.next()?;
    reads.next().is_none().then(|| CallableDefinition::Stored {
        position,
        location: location.clone(),
        storage_contract: None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{
        ContractId, IntegerSign, IntegerType, ObligationId, ScalarQualificationSetId,
        StructuralPlaceKind,
    };
    use terminal_psi::{
        ArrayExtent, Block, BoundaryMachineResult, ElementViewRegion, MachineContract, Operation,
        OperationResult, RegisterTargetApplicability, StructuralArgument, StructuralMultiplicity,
        StructuralOperationResult, StructuralPlaceDeclaration, StructuralTypeDeclaration,
        StructuralTypeShape, TerminalCallableContract, TerminalCallableEnvelope,
        TerminalCallableTermination, TerminalIdentityIndex, TerminalMachine,
        TerminalMachineDescriptor, TerminalMachineDescriptorOrigin, TerminalMachineResult,
        ValueDeclaration,
    };

    fn base_module() -> TerminalModule {
        let contract = CallableContractId::new(1).unwrap();
        let mut module = TerminalModule::for_entry(MachineId::new(1).unwrap());
        module
            .execution
            .callables
            .contracts
            .push(TerminalCallableContract {
                id: contract,
                identity: TerminalIdentityIndex(1),
                requirement: None,
                scalar_parameters: Vec::new(),
                parameter_order: Vec::new(),
                structural_parameters: Vec::new(),
                result: BoundaryMachineResult::Unit,
                proof_result: TerminalMachineResult::Unit,
                entry_claim_paths: Vec::new(),
                result_claim_paths: Vec::new(),
                proof: MachineContract::empty(ContractId::new(1).unwrap()),
                evidence_contract: Vec::new(),
                envelope: TerminalCallableEnvelope {
                    service_reach: Vec::new(),
                    invocations: Vec::new(),
                    suspends: false,
                    blocks: false,
                    termination: TerminalCallableTermination::NotGuaranteed,
                },
            });
        for (descriptor, target) in [(1, 2), (2, 3)] {
            module
                .execution
                .callables
                .descriptors
                .push(TerminalMachineDescriptor {
                    id: MachineDescriptorId::new(descriptor).unwrap(),
                    contract,
                    machine: MachineId::new(target).unwrap(),
                    origin: TerminalMachineDescriptorOrigin {
                        application: TerminalIdentityIndex(descriptor as u32 + 1),
                        conformance: None,
                        requirement: None,
                    },
                    refinement_obligations: Vec::new(),
                    refinement_evidence: Vec::new(),
                });
        }
        let decl = |id, shape| StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            id: StructuralTypeId::new(id).unwrap(),
            identity: TerminalIdentityIndex(id as u32),
            shape,
            requires: Vec::new(),
            quotient_carrier: None,
            owns_linear_claim: false,
            no_code_affine_cleanup: true,
            multiplicity: StructuralMultiplicity::Unrestricted,
            descriptor_cleanup: true,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
        };
        module.types.structural_types = vec![
            decl(
                1,
                StructuralTypeShape::PrimitiveScalar(ScalarType::Callable(contract)),
            ),
            decl(
                2,
                StructuralTypeShape::FixedArray {
                    element: StructuralTypeId::new(1).unwrap(),
                    length: ArrayExtent::Literal(2),
                },
            ),
            decl(
                3,
                StructuralTypeShape::ElementView {
                    element: StructuralTypeId::new(1).unwrap(),
                    access: Some(StructuralAccess::SharedBorrow),
                },
            ),
        ];
        module
    }

    fn empty_machine(id: u64) -> TerminalMachine {
        let entry = BlockId::new(1).unwrap();
        TerminalMachine {
            assembly_target_requirement: RegisterTargetApplicability::Any,
            assembly_verbatim: false,
            id: MachineId::new(id).unwrap(),
            attachment: None,
            ranked_scc: None,
            structural_places: Default::default(),
            block_entry_claims: Default::default(),
            call_formations: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            entry,
            blocks: vec![Block::plain(
                entry,
                Vec::new(),
                Terminator::ReturnUnit {
                    edge: EdgeId::new(1).unwrap(),
                    cleanup_actions: Vec::new().into(),
                },
            )]
            .into(),
            contract: MachineContract::empty(ContractId::new(1).unwrap()),
        }
    }

    #[test]
    fn element_view_read_of_callable_resolves_to_backing_array_descriptors() {
        let contract = CallableContractId::new(1).unwrap();
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let mut module = base_module();
        let mut main = empty_machine(1);
        let p_array = PlaceId::new(1).unwrap();
        let p_view = PlaceId::new(2).unwrap();
        main.structural_places = vec![
            StructuralPlaceDeclaration {
                id: p_array,
                kind: StructuralPlaceKind::OperationResult {
                    producer: OperationId::new(3).unwrap(),
                    structural_type: StructuralTypeId::new(2).unwrap(),
                },
            },
            StructuralPlaceDeclaration {
                id: p_view,
                kind: StructuralPlaceKind::OperationResult {
                    producer: OperationId::new(4).unwrap(),
                    structural_type: StructuralTypeId::new(3).unwrap(),
                },
            },
        ]
        .into();
        let v_f1 = ValueId::new(1).unwrap();
        let v_f2 = ValueId::new(2).unwrap();
        let v_len = ValueId::new(3).unwrap();
        let v_idx = ValueId::new(4).unwrap();
        let v_read = ValueId::new(5).unwrap();
        main.blocks[0].operations = vec![
            Operation::unsuspended(
                OperationId::new(1).unwrap(),
                OperationResult::Scalar(ValueDeclaration {
                    id: v_f1,
                    scalar_type: ScalarType::Callable(contract),
                    qualifications: ScalarQualificationSetId::ZERO,
                    secrecy: Default::default(),
                }),
                O::SelectMachine {
                    descriptor: MachineDescriptorId::new(1).unwrap(),
                },
            ),
            Operation::unsuspended(
                OperationId::new(2).unwrap(),
                OperationResult::Scalar(ValueDeclaration {
                    id: v_f2,
                    scalar_type: ScalarType::Callable(contract),
                    qualifications: ScalarQualificationSetId::ZERO,
                    secrecy: Default::default(),
                }),
                O::SelectMachine {
                    descriptor: MachineDescriptorId::new(2).unwrap(),
                },
            ),
            Operation::unsuspended(
                OperationId::new(3).unwrap(),
                OperationResult::Structural(terminal_psi::SlabItem::new(
                    StructuralOperationResult {
                        place: p_array,
                        structural_type: StructuralTypeId::new(2).unwrap(),
                        multiplicity: StructuralMultiplicity::Unrestricted,
                        qualifications: Vec::new().into(),
                        projected_qualifications: Vec::new().into(),
                        additional_input_qualifications: Vec::new().into(),
                        qualification_establishments: Vec::new().into(),
                        claims: Vec::new().into(),
                    },
                )),
                O::EstablishScalarArray {
                    elements: vec![v_f1, v_f2],
                },
            ),
            Operation::unsuspended(
                OperationId::new(4).unwrap(),
                OperationResult::Structural(terminal_psi::SlabItem::new(
                    StructuralOperationResult {
                        place: p_view,
                        structural_type: StructuralTypeId::new(3).unwrap(),
                        multiplicity: StructuralMultiplicity::Unrestricted,
                        qualifications: Vec::new().into(),
                        projected_qualifications: Vec::new().into(),
                        additional_input_qualifications: Vec::new().into(),
                        qualification_establishments: Vec::new().into(),
                        claims: Vec::new().into(),
                    },
                )),
                O::EstablishElementView {
                    destination: p_view,
                    source: StructuralArgument {
                        place: p_array,
                        path: Vec::new().into(),
                        access: StructuralAccess::SharedBorrow,
                    },
                    element: StructuralTypeId::new(1).unwrap(),
                    region: ElementViewRegion::WholeCollection,
                },
            ),
            Operation::unsuspended(
                OperationId::new(5).unwrap(),
                OperationResult::Scalar(ValueDeclaration {
                    id: v_len,
                    scalar_type: u64_ty,
                    qualifications: ScalarQualificationSetId::ZERO,
                    secrecy: Default::default(),
                }),
                O::ElementViewLength {
                    source: StructuralArgument {
                        place: p_view,
                        path: Vec::new().into(),
                        access: StructuralAccess::SharedBorrow,
                    },
                },
            ),
            Operation::unsuspended(
                OperationId::new(6).unwrap(),
                OperationResult::Scalar(ValueDeclaration {
                    id: v_idx,
                    scalar_type: u64_ty,
                    qualifications: ScalarQualificationSetId::ZERO,
                    secrecy: Default::default(),
                }),
                O::IntegerConstant {
                    value: semantic_vocabulary::IntegerValue::Unsigned(0),
                },
            ),
            Operation::unsuspended(
                OperationId::new(7).unwrap(),
                OperationResult::Scalar(ValueDeclaration {
                    id: v_read,
                    scalar_type: ScalarType::Callable(contract),
                    qualifications: ScalarQualificationSetId::ZERO,
                    secrecy: Default::default(),
                }),
                O::ElementViewRead {
                    source: StructuralArgument {
                        place: p_view,
                        path: Vec::new().into(),
                        access: StructuralAccess::SharedBorrow,
                    },
                    index: v_idx,
                    length: v_len,
                    obligation: ObligationId::new(1).unwrap(),
                    path: Vec::new(),
                },
            ),
        ]
        .into();
        module.machines = vec![main, empty_machine(2), empty_machine(3)];

        let program = terminal_callable_values(&module).unwrap();
        let resolved = resolve_callable_value(
            &program,
            CallableValueQuery::Scalar {
                machine: MachineId::new(1).unwrap(),
                value: v_read,
                contract,
            },
        )
        .unwrap();
        assert_eq!(
            resolved.descriptors,
            vec![
                MachineDescriptorId::new(1).unwrap(),
                MachineDescriptorId::new(2).unwrap(),
            ]
        );
        assert!(resolved.unresolved_ceilings.is_empty());
    }

    #[test]
    fn non_callable_operation_producing_callable_type_stays_refused() {
        let contract = CallableContractId::new(1).unwrap();
        let mut module = base_module();
        let mut main = empty_machine(1);
        let v_flag = ValueId::new(1).unwrap();
        let v_bad = ValueId::new(2).unwrap();
        main.blocks[0].operations = vec![
            Operation::unsuspended(
                OperationId::new(1).unwrap(),
                OperationResult::Scalar(ValueDeclaration {
                    id: v_flag,
                    scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                    qualifications: ScalarQualificationSetId::ZERO,
                    secrecy: Default::default(),
                }),
                O::BooleanConstant { value: true },
            ),
            Operation::unsuspended(
                OperationId::new(2).unwrap(),
                OperationResult::Scalar(ValueDeclaration {
                    id: v_bad,
                    scalar_type: ScalarType::Callable(contract),
                    qualifications: ScalarQualificationSetId::ZERO,
                    secrecy: Default::default(),
                }),
                O::BooleanNot { operand: v_flag },
            ),
        ]
        .into();
        module.machines = vec![main, empty_machine(2), empty_machine(3)];

        let program = terminal_callable_values(&module).unwrap();
        assert_eq!(
            resolve_callable_value(
                &program,
                CallableValueQuery::Scalar {
                    machine: MachineId::new(1).unwrap(),
                    value: v_bad,
                    contract,
                },
            ),
            Err("callable provenance uses an unsupported scalar definition")
        );
    }
}
