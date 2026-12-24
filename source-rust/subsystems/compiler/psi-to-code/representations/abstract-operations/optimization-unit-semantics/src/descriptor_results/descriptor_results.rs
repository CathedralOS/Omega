// We adapt current abstract and optimization-unit function bodies into cohort
// descriptor flow graphs (`DescriptorMachine`) for views, ordinary references,
// and borrowed storage. For each function we register every structural place
// (parameters, block arrivals, operation results, byte literals, and trivial
// affine locals), walk every node via `UnitFlowAdapter` to record scalar
// observations, payload invalidations, derivations, calls, cleanups, and
// successor edges, then finish by attaching forwarded case-membership
// conditions and index literals.
//
// - `operations`: per-node scalar observations, payload invalidations, and structural operations.
// - `calls`: callable, module, and boundary call adaptation plus scalar call guarantees.
// - `control_and_cleanup`: case successors, cleanup rosters, exit handbacks, and successor edges.
// - `access_results`: access-origin graph queries.
// - `scalar_expressions`: unit-level scalar expression and native-address reconstruction.

// We reconstruct every graph directly from current operations rather than from
// retained source summaries so target lowering and emission still get exact
// returned descriptor origins and access results after transformations mutate
// the unit. Owned-cleanup graph tests live in `owned_cleanup_graph_tests.rs`.

use abstract_operations::{AbstractFunction, AbstractOperation as O, StructuralCopyPath};
use optimization_unit::{
    OptimizationNode, PsiOptimizationFunction, reconstruct_psi_optimization_function_seed,
};
use scalar_expressions::ScalarExpressions;
use semantic_vocabulary::{
    BlockId, MachineId, PlaceId, StructuralFieldId, StructuralPlaceKind, StructuralTypeId, ValueId,
};
use std::borrow::Cow;
use terminal_psi::{
    BoundaryMachineDeclaration, StructuralAccess, StructuralArgument, StructuralPathSegment,
    StructuralTypeDeclaration, StructuralTypeShape,
};
use terminal_semantics::borrowed_storage::Projection;
use terminal_semantics::descriptor_lifetimes::{
    DescriptorFlowBinding, DescriptorFlowEdge, DescriptorFlowSource, DescriptorFlowStep,
    DescriptorLocation, StructuralTypeIndex,
};
use terminal_semantics::descriptor_results::{
    self as kernel, DescriptorDefinition, DescriptorInvocationOwner, DescriptorMachine,
    DescriptorMachineSignature, DescriptorPlace, machine_invocation_for_signature_indexed,
    writable_descriptor_slots_indexed,
};
use terminal_semantics::runtime_structural_path_tip;

/// Drop per-machine flow tables.
pub fn release_reference_graph(graph: Vec<DescriptorMachine>) {
    drop(graph);
}

pub mod access_results;
mod calls;
mod control_and_cleanup;
mod indexed_queries;
mod operations;
pub(crate) mod scalar_expressions;

pub(crate) use calls::scalar_call_guarantees;

pub fn abstract_reference_catalog_graph<'function, 'boundary>(
    functions: impl IntoIterator<Item = &'function AbstractFunction>,
    boundaries: impl IntoIterator<Item = &'boundary BoundaryMachineDeclaration>,
    types: &[StructuralTypeDeclaration],
    callables: &terminal_psi::TerminalCallableCatalog,
) -> Option<Vec<DescriptorMachine>> {
    abstract_graph_with_slots(
        functions,
        boundaries,
        types,
        callables,
        kernel::DescriptorSlotKind::References,
    )
}

fn abstract_graph_with_slots<'function, 'boundary>(
    functions: impl IntoIterator<Item = &'function AbstractFunction>,
    boundaries: impl IntoIterator<Item = &'boundary BoundaryMachineDeclaration>,
    types: &[StructuralTypeDeclaration],
    callables: &terminal_psi::TerminalCallableCatalog,
    slot_kind: kernel::DescriptorSlotKind,
) -> Option<Vec<DescriptorMachine>> {
    let raw_functions = functions.into_iter().collect::<Vec<_>>();
    let functions = raw_functions
        .into_iter()
        .map(reconstruct_psi_optimization_function_seed)
        .collect::<Result<Vec<_>, _>>()
        .ok()?;
    catalog_graph(
        functions.iter(),
        boundaries,
        types,
        callables,
        |_, node| Some(Cow::Borrowed(&node.operation)),
        slot_kind,
        |_, _| false,
    )
}

pub fn optimized_catalog_graph<'function, 'boundary>(
    functions: impl IntoIterator<Item = &'function PsiOptimizationFunction>,
    boundaries: impl IntoIterator<Item = &'boundary BoundaryMachineDeclaration>,
    types: &[StructuralTypeDeclaration],
    callables: &terminal_psi::TerminalCallableCatalog,
    operation: impl for<'node> Fn(
        &PsiOptimizationFunction,
        &'node OptimizationNode,
    ) -> Option<Cow<'node, O>>
    + Sync,
) -> Option<Vec<DescriptorMachine>> {
    optimized_catalog_graph_with_address_effects(
        functions, boundaries, types, callables, operation, None,
    )
}

/// Like `optimized_catalog_graph`, but lets callers that already scanned for
/// `BorrowAt` pass `Some(track_native_address_effects)` to skip a redundant
/// whole-unit scan.
pub fn optimized_catalog_graph_with_address_effects<'function, 'boundary>(
    functions: impl IntoIterator<Item = &'function PsiOptimizationFunction>,
    boundaries: impl IntoIterator<Item = &'boundary BoundaryMachineDeclaration>,
    types: &[StructuralTypeDeclaration],
    callables: &terminal_psi::TerminalCallableCatalog,
    operation: impl for<'node> Fn(
        &PsiOptimizationFunction,
        &'node OptimizationNode,
    ) -> Option<Cow<'node, O>>
    + Sync,
    known_native_address_effects: Option<bool>,
) -> Option<Vec<DescriptorMachine>> {
    catalog_graph_with_address_effects(
        functions,
        boundaries,
        types,
        callables,
        operation,
        // Match DescriptorAnalysis::for_native_returned_views. A later
        // view may be drawn from an earlier call's returned reference.
        kernel::DescriptorSlotKind::BorrowedStorage,
        |_, _| false,
        known_native_address_effects,
    )
}

pub fn optimized_reference_catalog_graph<'function, 'boundary>(
    functions: impl IntoIterator<Item = &'function PsiOptimizationFunction>,
    boundaries: impl IntoIterator<Item = &'boundary BoundaryMachineDeclaration>,
    types: &[StructuralTypeDeclaration],
    callables: &terminal_psi::TerminalCallableCatalog,
    operation: impl for<'node> Fn(
        &PsiOptimizationFunction,
        &'node OptimizationNode,
    ) -> Option<Cow<'node, O>>
    + Sync,
) -> Option<Vec<DescriptorMachine>> {
    optimized_reference_catalog_graph_with_boundary_preservation(
        functions,
        boundaries,
        types,
        callables,
        operation,
        |_, _| false,
    )
}

/// Tracks whether each adapted `DescriptorMachine` had a custom `operation_projection`
/// replacement or custom `preserves_boundary` hit so unmodified entries can be moved
/// straight into downstream reference-slot passes without re-adapting the full unit.
pub struct ReusableReferenceGraph {
    pub machines: Box<[DescriptorMachine]>,
    pub boundary_adjusted: Box<[bool]>,
    pub has_native_address_effects: bool,
}

impl ReusableReferenceGraph {
    pub fn into_machines(self) -> Vec<DescriptorMachine> {
        self.machines.into_vec()
    }
}

pub fn optimized_reference_catalog_graph_with_boundary_preservation_tracked<
    'function,
    'boundary,
>(
    functions: impl IntoIterator<Item = &'function PsiOptimizationFunction>,
    boundaries: impl IntoIterator<Item = &'boundary BoundaryMachineDeclaration>,
    types: &[StructuralTypeDeclaration],
    callables: &terminal_psi::TerminalCallableCatalog,
    operation: impl for<'node> Fn(
        &PsiOptimizationFunction,
        &'node OptimizationNode,
    ) -> Option<Cow<'node, O>>
    + Sync,
    preserves_boundary: impl Fn(&PsiOptimizationFunction, &OptimizationNode) -> bool + Sync,
    known_native_address_effects: Option<bool>,
) -> Option<ReusableReferenceGraph> {
    let (machines, boundary_adjusted, has_native_address_effects) =
        catalog_graph_with_address_effects_and_tracking(
            functions,
            boundaries,
            types,
            callables,
            operation,
            kernel::DescriptorSlotKind::References,
            preserves_boundary,
            known_native_address_effects,
            None,
            &[],
        )?;
    Some(ReusableReferenceGraph {
        machines: machines.into_boxed_slice(),
        boundary_adjusted: boundary_adjusted.into_boxed_slice(),
        has_native_address_effects,
    })
}

pub fn optimized_reference_catalog_graph_for_callables_reusing<'function, 'boundary>(
    functions: impl IntoIterator<Item = &'function PsiOptimizationFunction>,
    boundaries: impl IntoIterator<Item = &'boundary BoundaryMachineDeclaration>,
    types: &[StructuralTypeDeclaration],
    callables: &terminal_psi::TerminalCallableCatalog,
    operation: impl for<'node> Fn(
        &PsiOptimizationFunction,
        &'node OptimizationNode,
    ) -> Option<Cow<'node, O>>
    + Sync,
    reusable: Option<ReusableReferenceGraph>,
    invalidated_machines: &[MachineId],
) -> Option<(Vec<DescriptorMachine>, Vec<bool>)> {
    let functions = functions.into_iter().collect::<Vec<_>>();
    let boundaries = boundaries.into_iter().collect::<Vec<_>>();
    let boundaries_strictly_sorted = boundaries.windows(2).all(|pair| pair[0].id < pair[1].id);
    let sorted_boundaries: Vec<(semantic_vocabulary::BoundaryMachineId, usize)> =
        if boundaries_strictly_sorted {
            Vec::new()
        } else {
            let mut entries: Vec<_> = boundaries
                .iter()
                .enumerate()
                .map(|(boundary_index, declaration)| (declaration.id, boundary_index))
                .collect();
            entries.sort_unstable_by_key(|&(id, _)| id);
            entries
        };
    let functions_sorted = functions
        .windows(2)
        .all(|pair| pair[0].machine < pair[1].machine);
    let sorted_functions: Vec<(MachineId, usize)> = if functions_sorted {
        Vec::new()
    } else {
        let mut entries: Vec<(MachineId, usize)> = functions
            .iter()
            .enumerate()
            .map(|(function_index, function)| (function.machine, function_index))
            .collect();
        entries.sort_unstable_by_key(|&(machine, _)| machine);
        if entries.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return None;
        }
        entries
    };
    let track_native_address_effects = functions.iter().any(|function| {
        function
            .block_nodes()
            .any(|node| matches!(node.operation, O::BorrowAt { .. }))
    });
    let mut reused_slots: Vec<Option<DescriptorMachine>> =
        (0..functions.len()).map(|_| None).collect();
    let mut minimal_flags: Vec<bool> = vec![false; functions.len()];
    let mut pending_indices: Vec<usize> = Vec::new();
    match reusable {
        Some(reusable)
            if reusable.has_native_address_effects == track_native_address_effects
                && reusable.machines.len() == reusable.boundary_adjusted.len()
                && invalidated_machines
                    .windows(2)
                    .all(|pair| pair[0] < pair[1]) =>
        {
            let mut reusable_machines: Vec<Option<DescriptorMachine>> =
                reusable.machines.into_vec().into_iter().map(Some).collect();
            let reusable_ids: Vec<MachineId> = reusable_machines
                .iter()
                .map(|item| item.as_ref().expect("just wrapped in Some").id)
                .collect();
            let reusable_sorted = reusable_ids.windows(2).all(|pair| pair[0] < pair[1]);
            let reusable_index: Vec<(MachineId, usize)> = if reusable_sorted {
                Vec::new()
            } else {
                let mut entries: Vec<(MachineId, usize)> = reusable_ids
                    .iter()
                    .copied()
                    .enumerate()
                    .map(|(pos, id)| (id, pos))
                    .collect();
                entries.sort_unstable_by_key(|&(id, _)| id);
                entries
            };
            let lookup_reusable = |id: MachineId| -> Option<usize> {
                if reusable_sorted {
                    reusable_ids.binary_search(&id).ok()
                } else {
                    reusable_index
                        .binary_search_by_key(&id, |&(machine, _)| machine)
                        .ok()
                        .map(|pos| reusable_index[pos].1)
                }
            };
            for (index, function) in functions.iter().enumerate() {
                if invalidated_machines
                    .binary_search(&function.machine)
                    .is_err()
                    && let Some(pos) = lookup_reusable(function.machine)
                    && !reusable.boundary_adjusted[pos]
                    && let Some(machine) = reusable_machines[pos].take()
                {
                    reused_slots[index] = Some(machine);
                } else {
                    pending_indices.push(index);
                }
            }
            let leftovers: Vec<DescriptorMachine> =
                reusable_machines.into_iter().flatten().collect();
            release_reference_graph(leftovers);
        }
        Some(reusable) => {
            release_reference_graph(reusable.machines.into_vec());
            pending_indices.extend(0..functions.len());
        }
        None => {
            pending_indices.extend(0..functions.len());
        }
    }
    if pending_indices.is_empty() {
        let machines = reused_slots.into_iter().collect::<Option<Vec<_>>>()?;
        return Some((machines, minimal_flags));
    }
    let type_index = StructuralTypeIndex::new(types);
    let callable_bearing = compute_callable_bearing_types(types);
    for index in pending_indices {
        let function = functions[index];
        if is_callable_free_function(function, types, &callable_bearing) {
            let machine = adapt_minimal_callable_flow(function)?;
            reused_slots[index] = Some(machine);
            minimal_flags[index] = true;
            continue;
        }
        let (machine, _) = adapt(
            types,
            &type_index,
            &boundaries,
            boundaries_strictly_sorted,
            &sorted_boundaries,
            callables,
            &functions,
            &sorted_functions,
            function,
            &operation,
            kernel::DescriptorSlotKind::References,
            &|_, _| false,
            track_native_address_effects,
        )?;
        reused_slots[index] = Some(machine);
    }
    let machines = reused_slots.into_iter().collect::<Option<Vec<_>>>()?;
    Some((machines, minimal_flags))
}

struct CallableBearingTypes {
    dense: bool,
    sorted_slots: Vec<(StructuralTypeId, usize)>,
    marked: Vec<bool>,
}

impl CallableBearingTypes {
    fn slot_of(&self, id: StructuralTypeId) -> Option<usize> {
        if self.dense {
            let idx = (id.get() as usize).checked_sub(1)?;
            return (idx < self.marked.len()).then_some(idx);
        }
        self.sorted_slots
            .binary_search_by_key(&id, |&(candidate, _)| candidate)
            .ok()
            .map(|pos| self.sorted_slots[pos].1)
    }

    #[inline]
    fn contains(&self, id: StructuralTypeId) -> bool {
        self.slot_of(id).is_none_or(|slot| self.marked[slot])
    }
}

fn field_type_is_callable_bearing(
    field_type: &terminal_psi::StructuralFieldType,
    marked: &[bool],
    slot_of: &impl Fn(StructuralTypeId) -> Option<usize>,
) -> bool {
    use semantic_vocabulary::ScalarType;
    use terminal_psi::StructuralFieldType;
    match field_type {
        StructuralFieldType::Scalar(ScalarType::Callable(_))
        | StructuralFieldType::Atomic(ScalarType::Callable(_)) => true,
        StructuralFieldType::Erased {
            scalar: Some(ScalarType::Callable(_)),
            ..
        } => true,
        StructuralFieldType::Structural(id) => slot_of(*id).is_none_or(|slot| marked[slot]),
        StructuralFieldType::Scalar(_)
        | StructuralFieldType::Atomic(_)
        | StructuralFieldType::AtomicBoundedInteger(_)
        | StructuralFieldType::BoundedInteger(_)
        | StructuralFieldType::RefinedScalar(_)
        | StructuralFieldType::IeeeFloat(_)
        | StructuralFieldType::ByteSequence(_)
        | StructuralFieldType::PredicateByteSequence { .. }
        | StructuralFieldType::Erased { .. } => false,
    }
}

fn compute_callable_bearing_types(types: &[StructuralTypeDeclaration]) -> CallableBearingTypes {
    let dense = types
        .iter()
        .enumerate()
        .all(|(idx, decl)| decl.id.get() == (idx as u64) + 1);
    let sorted_slots: Vec<(StructuralTypeId, usize)> = if dense {
        Vec::new()
    } else {
        let mut entries: Vec<_> = types
            .iter()
            .enumerate()
            .map(|(idx, decl)| (decl.id, idx))
            .collect();
        entries.sort_unstable_by_key(|&(id, _)| id);
        entries
    };
    let mut marked = vec![false; types.len()];
    let slot_of = |id: StructuralTypeId| -> Option<usize> {
        if dense {
            let idx = (id.get() as usize).checked_sub(1)?;
            return (idx < types.len()).then_some(idx);
        }
        sorted_slots
            .binary_search_by_key(&id, |&(candidate, _)| candidate)
            .ok()
            .map(|pos| sorted_slots[pos].1)
    };
    let mut changed = true;
    while changed {
        changed = false;
        for (slot, decl) in types.iter().enumerate() {
            if marked[slot] {
                continue;
            }
            let bearing = match &decl.shape {
                StructuralTypeShape::Opaque
                | StructuralTypeShape::BorrowingOpaque { .. }
                | StructuralTypeShape::TypeParameter => true,
                StructuralTypeShape::PrimitiveScalar(scalar) => {
                    matches!(scalar, semantic_vocabulary::ScalarType::Callable(_))
                }
                StructuralTypeShape::ByteSequence(_) | StructuralTypeShape::AtomicCell(_) => false,
                StructuralTypeShape::Reference { referent, .. } => {
                    slot_of(*referent).is_none_or(|s| marked[s])
                }
                StructuralTypeShape::ElementView { element, .. }
                | StructuralTypeShape::FixedArray { element, .. } => {
                    slot_of(*element).is_none_or(|s| marked[s])
                }
                StructuralTypeShape::Record { fields, .. } => fields.iter().any(|field| {
                    field_type_is_callable_bearing(&field.field_type, &marked, &slot_of)
                }),
                StructuralTypeShape::Sum { cases } => cases.iter().any(|case| {
                    case.fields.iter().any(|field| {
                        field_type_is_callable_bearing(&field.field_type, &marked, &slot_of)
                    })
                }),
                StructuralTypeShape::Mixed { fields, cases }
                | StructuralTypeShape::TargetSum { fields, cases, .. } => {
                    fields.iter().any(|field| {
                        field_type_is_callable_bearing(&field.field_type, &marked, &slot_of)
                    }) || cases.iter().any(|case| {
                        case.fields.iter().any(|field| {
                            field_type_is_callable_bearing(&field.field_type, &marked, &slot_of)
                        })
                    })
                }
            };
            if bearing {
                marked[slot] = true;
                changed = true;
            }
        }
    }
    CallableBearingTypes {
        dense,
        sorted_slots,
        marked,
    }
}

fn is_callable_free_function(
    function: &PsiOptimizationFunction,
    _types: &[StructuralTypeDeclaration],
    callable_bearing: &CallableBearingTypes,
) -> bool {
    use semantic_vocabulary::ScalarType;
    if function
        .parameters
        .iter()
        .any(|param| matches!(param.scalar_type, ScalarType::Callable(_)))
    {
        return false;
    }
    if function
        .result
        .scalar()
        .is_some_and(|res| matches!(res.scalar_type, ScalarType::Callable(_)))
    {
        return false;
    }
    if function
        .structural_parameters
        .iter()
        .any(|param| callable_bearing.contains(param.structural_type))
    {
        return false;
    }
    if function
        .result
        .structural()
        .is_some_and(|res| callable_bearing.contains(res.structural_type))
    {
        return false;
    }
    for place in &function.structural_places {
        match place.kind {
            StructuralPlaceKind::OperationResult {
                structural_type, ..
            }
            | StructuralPlaceKind::ByteSequenceLiteral {
                structural_type, ..
            }
            | StructuralPlaceKind::TrivialAffineLocal {
                structural_type, ..
            } if callable_bearing.contains(structural_type) => return false,
            StructuralPlaceKind::Parameter { .. }
            | StructuralPlaceKind::BlockParameter { .. }
            | StructuralPlaceKind::Result
            | StructuralPlaceKind::OperationResult { .. }
            | StructuralPlaceKind::ByteSequenceLiteral { .. }
            | StructuralPlaceKind::TrivialAffineLocal { .. }
            | StructuralPlaceKind::ProviderAttachment { .. } => {}
        }
    }
    let mut has_conditional = false;
    let mut has_bool_const = false;
    for block in &function.blocks {
        if block
            .parameters
            .iter()
            .any(|param| matches!(param.scalar_type, ScalarType::Callable(_)))
        {
            return false;
        }
        if block
            .structural_parameters
            .iter()
            .any(|param| callable_bearing.contains(param.structural_type))
        {
            return false;
        }
        for node in &block.nodes {
            if node
                .definitions
                .iter()
                .any(|def| matches!(def.scalar_type, ScalarType::Callable(_)))
            {
                return false;
            }
            match &node.operation {
                O::Conditional { .. } => has_conditional = true,
                O::BooleanConstant { .. } => has_bool_const = true,
                O::SelectMachine { .. }
                | O::BoundaryCall { .. }
                | O::ExternalCompletion { .. }
                | O::InvokeNoNormal { .. } => return false,
                O::CallStructural {
                    callee: abstract_operations::AbstractCallTarget::Callable { .. },
                    ..
                } => return false,
                O::StructuralScalarFieldStore {
                    opened_callable: Some(_),
                    ..
                } => return false,
                O::StructuralScalarFieldStore { value, .. }
                    if matches!(value.scalar_type, ScalarType::Callable(_)) =>
                {
                    return false;
                }
                O::PrimitiveScalarRead {
                    storage_scalar: ScalarType::Callable(_),
                    ..
                } => {
                    return false;
                }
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
                | O::PortWrite { .. }
                | O::RegisterAccess { .. }
                | O::Call { .. }
                | O::IntegerConstant { .. }
                | O::IeeeFloatConstant { .. }
                | O::FloatResultPolicy { .. }
                | O::NearestIeeeFloatFusedMultiplyAdd { .. }
                | O::IeeeFloatCompare { .. }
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
                | O::IntegerBitwiseAnd { .. }
                | O::IntegerBitwiseOr { .. }
                | O::IntegerBitwiseXor { .. }
                | O::IntegerShift { .. }
                | O::IntegerArithmetic { .. }
                | O::TrappingInteger { .. }
                | O::Jump { .. }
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
                | O::PrivilegeExit { .. }
                | O::CallStructural {
                    callee: abstract_operations::AbstractCallTarget::Machine(_),
                    ..
                }
                | O::StructuralScalarFieldStore {
                    opened_callable: None,
                    ..
                }
                | O::PrimitiveScalarRead { .. } => {}
            }
            for (_, actions) in node.operation.cleanup_rosters() {
                if actions.iter().any(|action| {
                    matches!(
                        action,
                        terminal_psi::TerminalAffineCleanupAction::InvokeOwned(_)
                    )
                }) {
                    return false;
                }
            }
            for edge in &node.successors {
                if edge.cleanup_actions.iter().any(|action| {
                    matches!(
                        action,
                        terminal_psi::TerminalAffineCleanupAction::InvokeOwned(_)
                    )
                }) {
                    return false;
                }
            }
        }
    }
    if has_conditional && has_bool_const {
        // Fall back to full adapt only when a constant boolean may prune a dead call edge.
        let mut const_bools = Vec::new();
        for def_block in &function.blocks {
            for def_node in &def_block.nodes {
                if let O::BooleanConstant { result, .. } = &def_node.operation {
                    const_bools.push(*result);
                }
            }
        }
        for check_block in &function.blocks {
            for check_node in &check_block.nodes {
                if let O::Conditional { condition, .. } = &check_node.operation
                    && const_bools.contains(condition)
                {
                    return false;
                }
            }
        }
    }
    true
}

fn adapt_minimal_callable_flow(function: &PsiOptimizationFunction) -> Option<DescriptorMachine> {
    let mut graph = DescriptorMachine {
        id: function.machine,
        entry: (function.entry, 0),
        returns: None,
        places: Vec::new(),
        place_types: Default::default(),
        flow: Default::default(),
        case_constructors: Default::default(),
        zeroed_case_roots: Default::default(),
        case_successors: Default::default(),
        originations: Default::default(),
        projections: Default::default(),
        contents_queries: Default::default(),
        contents_transfers: Default::default(),
        payload_invalidations: Default::default(),
        payload_producers: Default::default(),
        payload_entry_predicates: None,
        scalar_payload_writes: Default::default(),
        scalar_payload_reads: Default::default(),
        unsigned_index_literals: Vec::new(),
        payload_scalar_definitions: Default::default(),
        payload_scalar_postconditions: Default::default(),
        payload_scalar_parameters: Default::default(),
        payload_edge_predicates: Default::default(),
        payload_scalar_bindings: Default::default(),
        private_storage: Default::default(),
        unresolved_contents_writes: Default::default(),
        storage_derivations: Default::default(),
        calls: Default::default(),
        indexed_call_storage: Default::default(),
        normal_exits: Vec::new(),
    };
    for parameter in &function.structural_parameters {
        graph
            .place_types
            .insert(parameter.place, parameter.structural_type);
    }
    for block in &function.blocks {
        for parameter in &block.structural_parameters {
            graph
                .place_types
                .insert(parameter.place, parameter.structural_type);
        }
        let block_len = block.nodes.len();
        for (index, node) in block.nodes.iter().enumerate() {
            let position = (block.id, u32::try_from(index).ok()?);
            if let abstract_operations::byte_literal_establish_pair_pattern!(
                place,
                structural_type,
                ..
            ) = &node.operation
            {
                graph.place_types.insert(place.id, structural_type.id);
            } else if let Some((_, result)) = node.operation.structural_result() {
                graph
                    .place_types
                    .insert(result.place, result.structural_type);
            }
            if matches!(
                node.operation,
                O::Return { .. } | O::ReturnUnit { .. } | O::ReturnStructural { .. }
            ) {
                graph.normal_exits.push(position);
            }

            let mut successors = Vec::new();
            if node.successors.is_empty() {
                if index + 1 < block_len {
                    successors.push(DescriptorFlowEdge {
                        borrowed_header_ends: Box::default(),
                        edge: None,
                        effects: Vec::new(),
                        definitions: Vec::new(),
                        target: (block.id, position.1 + 1),
                        parameters: Vec::new(),
                        bindings: Vec::new(),
                    });
                }
            } else {
                successors.reserve(node.successors.len());
                for edge in &node.successors {
                    successors.push(DescriptorFlowEdge {
                        borrowed_header_ends: Box::default(),
                        edge: Some(edge.psi_edge),
                        effects: Vec::new(),
                        definitions: Vec::new(),
                        target: (edge.target, 0),
                        parameters: Vec::new(),
                        bindings: Vec::new(),
                    });
                }
            }
            graph.flow.insert(
                position,
                DescriptorFlowStep {
                    successors,
                    ..Default::default()
                },
            );
        }
    }
    for place in &function.structural_places {
        if let StructuralPlaceKind::TrivialAffineLocal {
            structural_type, ..
        } = place.kind
            && !graph.place_types.contains_key(&place.id)
        {
            graph.place_types.insert(place.id, structural_type);
        }
    }
    Some(graph)
}

pub fn optimized_reference_catalog_graph_reusing<'function, 'boundary>(
    functions: impl IntoIterator<Item = &'function PsiOptimizationFunction>,
    boundaries: impl IntoIterator<Item = &'boundary BoundaryMachineDeclaration>,
    types: &[StructuralTypeDeclaration],
    callables: &terminal_psi::TerminalCallableCatalog,
    operation: impl for<'node> Fn(
        &PsiOptimizationFunction,
        &'node OptimizationNode,
    ) -> Option<Cow<'node, O>>
    + Sync,
    reusable: Option<ReusableReferenceGraph>,
    invalidated_machines: &[MachineId],
) -> Option<Vec<DescriptorMachine>> {
    let (machines, _, _) = catalog_graph_with_address_effects_and_tracking(
        functions,
        boundaries,
        types,
        callables,
        operation,
        kernel::DescriptorSlotKind::References,
        |_, _| false,
        None,
        reusable,
        invalidated_machines,
    )?;
    Some(machines)
}

pub fn optimized_reference_catalog_graph_with_boundary_preservation<'function, 'boundary>(
    functions: impl IntoIterator<Item = &'function PsiOptimizationFunction>,
    boundaries: impl IntoIterator<Item = &'boundary BoundaryMachineDeclaration>,
    types: &[StructuralTypeDeclaration],
    callables: &terminal_psi::TerminalCallableCatalog,
    operation: impl for<'node> Fn(
        &PsiOptimizationFunction,
        &'node OptimizationNode,
    ) -> Option<Cow<'node, O>>
    + Sync,
    preserves_boundary: impl Fn(&PsiOptimizationFunction, &OptimizationNode) -> bool + Sync,
) -> Option<Vec<DescriptorMachine>> {
    catalog_graph(
        functions,
        boundaries,
        types,
        callables,
        operation,
        kernel::DescriptorSlotKind::References,
        preserves_boundary,
    )
}

fn catalog_graph<'function, 'boundary>(
    functions: impl IntoIterator<Item = &'function PsiOptimizationFunction>,
    boundaries: impl IntoIterator<Item = &'boundary BoundaryMachineDeclaration>,
    types: &[StructuralTypeDeclaration],
    callables: &terminal_psi::TerminalCallableCatalog,
    operation: impl for<'node> Fn(
        &PsiOptimizationFunction,
        &'node OptimizationNode,
    ) -> Option<Cow<'node, O>>
    + Sync,
    slot_kind: kernel::DescriptorSlotKind,
    preserves_boundary: impl Fn(&PsiOptimizationFunction, &OptimizationNode) -> bool + Sync,
) -> Option<Vec<DescriptorMachine>> {
    catalog_graph_with_address_effects(
        functions,
        boundaries,
        types,
        callables,
        operation,
        slot_kind,
        preserves_boundary,
        None,
    )
}

fn catalog_graph_with_address_effects<'function, 'boundary>(
    functions: impl IntoIterator<Item = &'function PsiOptimizationFunction>,
    boundaries: impl IntoIterator<Item = &'boundary BoundaryMachineDeclaration>,
    types: &[StructuralTypeDeclaration],
    callables: &terminal_psi::TerminalCallableCatalog,
    operation: impl for<'node> Fn(
        &PsiOptimizationFunction,
        &'node OptimizationNode,
    ) -> Option<Cow<'node, O>>
    + Sync,
    slot_kind: kernel::DescriptorSlotKind,
    preserves_boundary: impl Fn(&PsiOptimizationFunction, &OptimizationNode) -> bool + Sync,
    known_native_address_effects: Option<bool>,
) -> Option<Vec<DescriptorMachine>> {
    let (machines, _, _) = catalog_graph_with_address_effects_and_tracking(
        functions,
        boundaries,
        types,
        callables,
        operation,
        slot_kind,
        preserves_boundary,
        known_native_address_effects,
        None,
        &[],
    )?;
    Some(machines)
}

#[allow(clippy::too_many_arguments)]
fn catalog_graph_with_address_effects_and_tracking<'function, 'boundary>(
    functions: impl IntoIterator<Item = &'function PsiOptimizationFunction>,
    boundaries: impl IntoIterator<Item = &'boundary BoundaryMachineDeclaration>,
    types: &[StructuralTypeDeclaration],
    callables: &terminal_psi::TerminalCallableCatalog,
    operation: impl for<'node> Fn(
        &PsiOptimizationFunction,
        &'node OptimizationNode,
    ) -> Option<Cow<'node, O>>
    + Sync,
    slot_kind: kernel::DescriptorSlotKind,
    preserves_boundary: impl Fn(&PsiOptimizationFunction, &OptimizationNode) -> bool + Sync,
    known_native_address_effects: Option<bool>,
    reusable: Option<ReusableReferenceGraph>,
    invalidated_machines: &[MachineId],
) -> Option<(Vec<DescriptorMachine>, Vec<bool>, bool)> {
    let functions = functions.into_iter().collect::<Vec<_>>();
    let boundaries = boundaries.into_iter().collect::<Vec<_>>();
    let boundaries_strictly_sorted = boundaries.windows(2).all(|pair| pair[0].id < pair[1].id);
    let sorted_boundaries: Vec<(semantic_vocabulary::BoundaryMachineId, usize)> =
        if boundaries_strictly_sorted {
            Vec::new()
        } else {
            let mut entries: Vec<_> = boundaries
                .iter()
                .enumerate()
                .map(|(boundary_index, declaration)| (declaration.id, boundary_index))
                .collect();
            entries.sort_unstable_by_key(|&(id, _)| id);
            entries
        };
    let functions_sorted = functions
        .windows(2)
        .all(|pair| pair[0].machine < pair[1].machine);
    let sorted_functions: Vec<(MachineId, usize)> = if functions_sorted {
        Vec::new()
    } else {
        let mut entries: Vec<(MachineId, usize)> = functions
            .iter()
            .enumerate()
            .map(|(function_index, function)| (function.machine, function_index))
            .collect();
        entries.sort_unstable_by_key(|&(machine, _)| machine);
        if entries.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return None;
        }
        entries
    };
    let track_native_address_effects = match known_native_address_effects {
        Some(known) => known,
        None => functions.iter().any(|function| {
            function
                .block_nodes()
                .any(|node| matches!(node.operation, O::BorrowAt { .. }))
        }),
    };
    let mut reused_slots: Vec<Option<DescriptorMachine>> =
        (0..functions.len()).map(|_| None).collect();
    let mut reused_flags: Vec<bool> = vec![false; functions.len()];
    let mut pending_indices: Vec<usize> = Vec::new();
    match reusable {
        Some(reusable)
            if reusable.has_native_address_effects == track_native_address_effects
                && reusable.machines.len() == reusable.boundary_adjusted.len()
                && invalidated_machines
                    .windows(2)
                    .all(|pair| pair[0] < pair[1]) =>
        {
            let mut reusable_machines: Vec<Option<DescriptorMachine>> =
                reusable.machines.into_vec().into_iter().map(Some).collect();
            let reusable_ids: Vec<MachineId> = reusable_machines
                .iter()
                .map(|item| item.as_ref().expect("just wrapped in Some").id)
                .collect();
            let reusable_sorted = reusable_ids.windows(2).all(|pair| pair[0] < pair[1]);
            let reusable_index: Vec<(MachineId, usize)> = if reusable_sorted {
                Vec::new()
            } else {
                let mut entries: Vec<(MachineId, usize)> = reusable_ids
                    .iter()
                    .copied()
                    .enumerate()
                    .map(|(pos, id)| (id, pos))
                    .collect();
                entries.sort_unstable_by_key(|&(id, _)| id);
                entries
            };
            let lookup_reusable = |id: MachineId| -> Option<usize> {
                if reusable_sorted {
                    reusable_ids.binary_search(&id).ok()
                } else {
                    reusable_index
                        .binary_search_by_key(&id, |&(machine, _)| machine)
                        .ok()
                        .map(|pos| reusable_index[pos].1)
                }
            };
            for (index, function) in functions.iter().enumerate() {
                if invalidated_machines
                    .binary_search(&function.machine)
                    .is_err()
                    && let Some(pos) = lookup_reusable(function.machine)
                    && !reusable.boundary_adjusted[pos]
                    && let Some(machine) = reusable_machines[pos].take()
                {
                    reused_slots[index] = Some(machine);
                } else {
                    pending_indices.push(index);
                }
            }
            let leftovers: Vec<DescriptorMachine> =
                reusable_machines.into_iter().flatten().collect();
            release_reference_graph(leftovers);
        }
        Some(reusable) => {
            release_reference_graph(reusable.machines.into_vec());
            pending_indices.extend(0..functions.len());
        }
        None => {
            pending_indices.extend(0..functions.len());
        }
    }
    if pending_indices.is_empty() {
        let machines = reused_slots.into_iter().collect::<Option<Vec<_>>>()?;
        return Some((machines, reused_flags, track_native_address_effects));
    }
    let type_index = StructuralTypeIndex::new(types);
    for index in pending_indices {
        let (machine, adjusted) = adapt(
            types,
            &type_index,
            &boundaries,
            boundaries_strictly_sorted,
            &sorted_boundaries,
            callables,
            &functions,
            &sorted_functions,
            functions[index],
            &operation,
            slot_kind,
            &preserves_boundary,
            track_native_address_effects,
        )?;
        reused_slots[index] = Some(machine);
        reused_flags[index] = adjusted;
    }
    let machines = reused_slots.into_iter().collect::<Option<Vec<_>>>()?;
    Some((machines, reused_flags, track_native_address_effects))
}

// :DenseIdFastPath
// IDs are usually dense and 1-based, so we probe `id - 1` before falling back
// to linear or binary search; this keeps common lookups at one bounds-checked
// array load instead of O(log N) comparisons.
#[inline]
pub(super) fn find_boundary_machine_ref<'b>(
    boundaries: &[&'b BoundaryMachineDeclaration],
    boundary: semantic_vocabulary::BoundaryMachineId,
) -> Option<&'b BoundaryMachineDeclaration> {
    if let Some(direct_index) = (boundary.get() as usize).checked_sub(1)
        && let Some(&row) = boundaries.get(direct_index)
        && row.id == boundary
    {
        return Some(row);
    }
    boundaries.iter().copied().find(|row| row.id == boundary)
}

struct UnitFlowAdapter<'a, F, P> {
    types: &'a [StructuralTypeDeclaration],
    type_index: &'a StructuralTypeIndex<'a>,
    boundaries: &'a [&'a BoundaryMachineDeclaration],
    boundaries_strictly_sorted: bool,
    sorted_boundaries: &'a [(semantic_vocabulary::BoundaryMachineId, usize)],
    callables: &'a terminal_psi::TerminalCallableCatalog,
    functions: &'a [&'a PsiOptimizationFunction],
    sorted_functions: &'a [(MachineId, usize)], // Empty when `functions` is already strictly sorted by `MachineId`.
    function: &'a PsiOptimizationFunction,
    blocks_strictly_sorted: bool,
    sorted_blocks: Vec<(BlockId, usize)>,
    operation_projection: &'a F, // Projects each `OptimizationNode` to the `AbstractOperation` view being analyzed.
    slot_kind: kernel::DescriptorSlotKind,
    preserves_boundary: &'a P, // Caller hook for boundary calls known to preserve descriptor storage.
    boundary_adjusted: bool, // True if `operation_projection` returned `Cow::Owned` or `preserves_boundary` returned `true`.
    track_native_address_effects: bool, // Enabled only when at least one function in the cohort contains `BorrowAt`.
    scalar_expressions: ScalarExpressions<'a>,
    graph: DescriptorMachine,
}

impl<'a, F, P> UnitFlowAdapter<'a, F, P> {
    // :DenseIdFastPath
    #[inline]
    pub(super) fn find_function(&self, identity: MachineId) -> Option<&'a PsiOptimizationFunction> {
        if let Some(direct_index) = (identity.get() as usize).checked_sub(1)
            && let Some(&candidate) = self.functions.get(direct_index)
            && candidate.machine == identity
        {
            return Some(candidate);
        }
        if self.sorted_functions.is_empty() {
            self.functions
                .binary_search_by_key(&identity, |candidate| candidate.machine)
                .ok()
                .map(|position| self.functions[position])
        } else {
            self.sorted_functions
                .binary_search_by_key(&identity, |&(machine, _)| machine)
                .ok()
                .map(|position| self.functions[self.sorted_functions[position].1])
        }
    }

    // :DenseIdFastPath
    #[inline]
    pub(super) fn find_unique_boundary(
        &self,
        boundary: semantic_vocabulary::BoundaryMachineId,
    ) -> Option<&'a BoundaryMachineDeclaration> {
        if self.boundaries_strictly_sorted {
            if let Some(direct_index) = (boundary.get() as usize).checked_sub(1)
                && let Some(&row) = self.boundaries.get(direct_index)
                && row.id == boundary
            {
                return Some(row);
            }
            return self
                .boundaries
                .binary_search_by_key(&boundary, |row| row.id)
                .ok()
                .map(|position| self.boundaries[position]);
        }
        let position = self
            .sorted_boundaries
            .binary_search_by_key(&boundary, |&(id, _)| id)
            .ok()?;
        let prev_dup = position > 0 && self.sorted_boundaries[position - 1].0 == boundary;
        let next_dup = position + 1 < self.sorted_boundaries.len()
            && self.sorted_boundaries[position + 1].0 == boundary;
        (!prev_dup && !next_dup).then_some(self.boundaries[self.sorted_boundaries[position].1])
    }

    // :DenseIdFastPath
    #[inline]
    pub(super) fn find_unique_block(
        &self,
        block_id: BlockId,
    ) -> Option<&'a optimization_unit::OptimizationBlock> {
        if self.blocks_strictly_sorted {
            if let Some(direct_index) = (block_id.get() as usize).checked_sub(1)
                && let Some(block) = self.function.blocks.get(direct_index)
                && block.id == block_id
            {
                return Some(block);
            }
            return self
                .function
                .blocks
                .binary_search_by_key(&block_id, |block| block.id)
                .ok()
                .map(|position| &self.function.blocks[position]);
        }
        let position = self
            .sorted_blocks
            .binary_search_by_key(&block_id, |&(id, _)| id)
            .ok()?;
        let prev_dup = position > 0 && self.sorted_blocks[position - 1].0 == block_id;
        let next_dup = position + 1 < self.sorted_blocks.len()
            && self.sorted_blocks[position + 1].0 == block_id;
        (!prev_dup && !next_dup).then_some(&self.function.blocks[self.sorted_blocks[position].1])
    }

    fn selector(&self, value: ValueId) -> Option<semantic_vocabulary::ScalarTerm> {
        kernel::entry_selector(self.scalar_expressions.expression(value)?, |id| {
            self.scalar_expressions.is_formal(id)
        })
    }

    fn location(
        &self,
        root: PlaceId,
        path: &[StructuralPathSegment],
        field: Option<StructuralFieldId>,
    ) -> Option<DescriptorLocation> {
        self.type_index
            .descriptor_location(root, *self.graph.place_types.get(&root)?, path, field)
    }
}

fn adapt<'a>(
    types: &'a [StructuralTypeDeclaration],
    type_index: &'a StructuralTypeIndex<'a>,
    boundaries: &[&BoundaryMachineDeclaration],
    boundaries_strictly_sorted: bool,
    sorted_boundaries: &[(semantic_vocabulary::BoundaryMachineId, usize)],
    callables: &terminal_psi::TerminalCallableCatalog,
    functions: &[&PsiOptimizationFunction],
    sorted_functions: &[(MachineId, usize)],
    function: &PsiOptimizationFunction,
    operation_projection: &impl for<'node> Fn(
        &PsiOptimizationFunction,
        &'node OptimizationNode,
    ) -> Option<Cow<'node, O>>,
    slot_kind: kernel::DescriptorSlotKind,
    preserves_boundary: &impl Fn(&PsiOptimizationFunction, &OptimizationNode) -> bool,
    track_native_address_effects: bool,
) -> Option<(DescriptorMachine, bool)> {
    let scalar_expressions = ScalarExpressions::new(function);
    let mut graph = DescriptorMachine {
        id: function.machine,
        entry: (function.entry, 0),
        returns: function
            .result
            .structural()
            .filter(|result| {
                slot_kind.tracks_returned_value_indexed(
                    type_index,
                    result.place,
                    result.structural_type,
                )
            })
            .map(|_| Vec::new()),
        places: Vec::with_capacity(function.structural_places.len()),
        place_types: Default::default(),
        flow: Default::default(),
        case_constructors: Default::default(),
        zeroed_case_roots: Default::default(),
        case_successors: Default::default(),
        originations: Default::default(),
        projections: Default::default(),
        contents_queries: Default::default(),
        contents_transfers: Default::default(),
        payload_invalidations: Default::default(),
        payload_producers: Default::default(),
        payload_entry_predicates: function.verified_contract.as_ref().and_then(|contract| {
            Some((
                semantic_vocabulary::PropositionContext::from_value_types_and_places(
                    function
                        .parameters
                        .iter()
                        .map(|value| (value.value, value.scalar_type))
                        .chain(
                            contract
                                .erased_scalar_formals
                                .iter()
                                .map(|value| (value.id, value.scalar_type)),
                        ),
                    function
                        .structural_places
                        .iter()
                        .map(|place| (place.id, place.kind)),
                )
                .ok()?,
                contract.requires.clone(),
            ))
        }),
        scalar_payload_writes: Default::default(),
        scalar_payload_reads: Default::default(),
        unsigned_index_literals: Vec::new(),
        payload_scalar_definitions: Default::default(),
        payload_scalar_postconditions: Default::default(),
        payload_scalar_parameters: Default::default(),
        payload_edge_predicates: Default::default(),
        payload_scalar_bindings: Default::default(),
        private_storage: Default::default(),
        unresolved_contents_writes: Default::default(),
        storage_derivations: Default::default(),
        calls: Default::default(),
        indexed_call_storage: Default::default(),
        normal_exits: Vec::new(),
    };
    let places_sorted = function
        .structural_places
        .windows(2)
        .all(|pair| pair[0].id <= pair[1].id);
    let sorted_places: Vec<&terminal_psi::StructuralPlaceDeclaration> = if places_sorted {
        Vec::new()
    } else {
        let mut refs: Vec<_> = function.structural_places.iter().collect();
        refs.sort_unstable_by_key(|row| row.id);
        refs
    };
    let declaration = |place: PlaceId| -> Option<&terminal_psi::StructuralPlaceDeclaration> {
        let direct_index = place.get() as usize;
        if places_sorted {
            let slice = function.structural_places.as_slice();
            let pos = if slice.get(direct_index).is_some_and(|row| row.id == place) {
                direct_index
            } else {
                slice.binary_search_by_key(&place, |row| row.id).ok()?
            };
            let prev_dup = pos > 0 && slice[pos - 1].id == place;
            let next_dup = pos + 1 < slice.len() && slice[pos + 1].id == place;
            (!prev_dup && !next_dup).then_some(&slice[pos])
        } else {
            let pos = if sorted_places
                .get(direct_index)
                .is_some_and(|row| row.id == place)
            {
                direct_index
            } else {
                sorted_places
                    .binary_search_by_key(&place, |row| row.id)
                    .ok()?
            };
            let prev_dup = pos > 0 && sorted_places[pos - 1].id == place;
            let next_dup = pos + 1 < sorted_places.len() && sorted_places[pos + 1].id == place;
            (!prev_dup && !next_dup).then_some(sorted_places[pos])
        }
    };
    for (position, parameter) in function.structural_parameters.iter().enumerate() {
        if declaration(parameter.place)?.kind
            != (StructuralPlaceKind::Parameter {
                position: parameter.position,
            })
        {
            return None;
        }
        if graph
            .place_types
            .insert(parameter.place, parameter.structural_type)
            .is_some()
        {
            return None;
        }
        graph.places.push(DescriptorPlace {
            producer: None,
            place: parameter.place,
            definition: DescriptorDefinition::Parameter {
                position,
                access: parameter.access,
                structural_type: parameter.structural_type,
            },
        });
    }
    for block in &function.blocks {
        if !block.parameters.is_empty() {
            graph.payload_scalar_parameters.insert(
                block.id,
                block.parameters.iter().map(|value| value.value).collect(),
            );
        }
        for (position, parameter) in block.structural_parameters.iter().enumerate() {
            if declaration(parameter.place)?.kind
                != (StructuralPlaceKind::BlockParameter {
                    block: block.id,
                    position: u32::try_from(position).ok()?,
                })
            {
                return None;
            }
            if graph
                .place_types
                .insert(parameter.place, parameter.structural_type)
                .is_some()
            {
                return None;
            }
            graph.places.push(DescriptorPlace {
                producer: None,
                place: parameter.place,
                definition: DescriptorDefinition::Arrival {
                    access: parameter.access,
                },
            });
        }
        for node in &block.nodes {
            if let abstract_operations::byte_literal_establish_pair_pattern!(
                place,
                structural_type,
                ..
            ) = &node.operation
            {
                if declaration(place.id)? != place
                    || graph
                        .place_types
                        .insert(place.id, structural_type.id)
                        .is_some()
                {
                    return None;
                }
                graph.places.push(DescriptorPlace {
                    producer: None,
                    place: place.id,
                    definition: if matches!(node.operation, O::EstablishByteSequenceLiteral { .. })
                    {
                        DescriptorDefinition::Literal
                    } else {
                        DescriptorDefinition::Local
                    },
                });
            } else if let Some((producer, result)) = node.operation.structural_result() {
                if declaration(result.place)?.kind
                    != (StructuralPlaceKind::OperationResult {
                        producer,
                        structural_type: result.structural_type,
                    })
                    || graph
                        .place_types
                        .insert(result.place, result.structural_type)
                        .is_some()
                {
                    return None;
                }
                graph.places.push(DescriptorPlace {
                    producer: None,
                    place: result.place,
                    definition: DescriptorDefinition::Local,
                });
            }
        }
    }
    for place in &function.structural_places {
        if graph.place_types.contains_key(&place.id) {
            continue;
        }
        if let StructuralPlaceKind::TrivialAffineLocal {
            structural_type, ..
        } = place.kind
        {
            type_index.find(structural_type)?;
            graph.place_types.insert(place.id, structural_type);
            graph.places.push(DescriptorPlace {
                producer: None,
                place: place.id,
                definition: DescriptorDefinition::Local,
            });
        }
    }
    if graph.places.len() > 1 && !graph.places.is_sorted_by_key(|row| row.place) {
        graph.places.sort_unstable_by_key(|row| row.place);
    }
    let blocks_strictly_sorted = function
        .blocks
        .windows(2)
        .all(|pair| pair[0].id < pair[1].id);
    let sorted_blocks: Vec<(BlockId, usize)> = if blocks_strictly_sorted {
        Vec::new()
    } else {
        let mut entries: Vec<_> = function
            .blocks
            .iter()
            .enumerate()
            .map(|(block_index, block)| (block.id, block_index))
            .collect();
        entries.sort_unstable_by_key(|&(id, _)| id);
        entries
    };
    let mut adapter = UnitFlowAdapter {
        types,
        type_index,
        boundaries,
        boundaries_strictly_sorted,
        sorted_boundaries,
        callables,
        functions,
        sorted_functions,
        function,
        blocks_strictly_sorted,
        sorted_blocks,
        operation_projection,
        slot_kind,
        preserves_boundary,
        boundary_adjusted: false,
        track_native_address_effects,
        scalar_expressions,
        graph,
    };
    for block in &function.blocks {
        for (index, node) in block.nodes.iter().enumerate() {
            adapter.adapt_node(block, index, node)?;
        }
    }
    adapter
        .scalar_expressions
        .retain_case_conditions(types, &mut adapter.graph);
    let graph = adapter.graph.finish_index_literals()?;
    Some((graph, adapter.boundary_adjusted))
}

#[cfg(test)]
mod owned_cleanup_graph_tests;
