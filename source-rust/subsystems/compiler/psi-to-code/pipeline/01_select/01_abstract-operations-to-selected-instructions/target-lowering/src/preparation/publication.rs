// Captures and verifies `NativePublicationFacts`—source-site ordinals, quoted byte
// literals, read-only constant aggregate pools, boundary owners and call targets—before
// the working `AbstractOperationPlan` is dropped.
//
// In addition to recording explicit `EstablishByteSequenceLiteral` operations,
// `capture_source_publication` lifts read-only constant scalar arrays, packed records,
// and fixed structural arrays into the same `NativeByteLiteral` pool so code emission
// can place them in `.rodata`. To keep that lifting sound without quadratic rescans:
// 1. `analyze_shared_borrow_escapes` propagates address observation, mutability
//    upgrades, boundary calls, and external completions backward over callers and
//    forward over returned borrows in O(V + E) CSR passes.
// 2. `constant_aggregate_literals` topologically evaluates nested constant aggregates
//    through a producer->waiter CSR so each candidate is encoded at most once.
// 3. `ReadOnlyAliasIndex` prebuilds per-function slot->op and alias-edge CSRs and
//    uses generation counters (`query_generation`) to verify each candidate is never
//    mutated, address-observed, or passed to an escaping callee in O(|aliases| + |ops|).
//
// `verify_source_publication` re-derives the exact same sites, literals, and call
// targets from the source plan and checks every row against the sealed facts.

use std::collections::VecDeque;
use std::sync::Arc;

use crate::target_lowering::dense_id_map::{DenseIdMap, DenseIdSet};
use abstract_operations::{
    AbstractFunction, AbstractOperation as Operation, AbstractOperationPlan,
};
use calling_conventions::terminal_layout::StructuralLayouts;
use operation_evidence::provenance::PsiProvenance;
use semantic_vocabulary::{
    ClosedScalarType, IeeeFloatFormat, IeeeFloatValue, IntegerCarrier, IntegerValue, MachineId,
    OperationId, PlaceId, StructuralTypeId, ValueId,
};
use target_vocabulary::{NativeByteLiteral, NativeFunctionPublication, NativePublicationFacts};
use terminal_psi::{
    ByteSequenceCarrier, StructuralAccess, StructuralTypeShape,
    TerminalAffineCleanupAction as CleanupAction,
};

fn is_boundary_occurrence(operation: &Operation) -> bool {
    matches!(
        operation,
        Operation::BoundaryCall { .. } | Operation::ExternalCompletion { .. }
    )
}

#[derive(Copy, Clone)]
enum FunctionOperations<'a> {
    #[cfg(any(test, feature = "test-support"))]
    Abstract(&'a AbstractFunction),
    Unit(&'a optimization_unit::PsiOptimizationFunction),
}

impl<'a> FunctionOperations<'a> {
    fn machine(self) -> MachineId {
        match self {
            #[cfg(any(test, feature = "test-support"))]
            Self::Abstract(function) => function.machine,
            Self::Unit(function) => function.machine,
        }
    }

    fn operation_count(self) -> Option<usize> {
        match self {
            #[cfg(any(test, feature = "test-support"))]
            Self::Abstract(function) => function.blocks.iter().try_fold(0usize, |count, block| {
                count.checked_add(block.operations.len())
            }),
            Self::Unit(function) => function
                .blocks
                .iter()
                .try_fold(0usize, |count, block| count.checked_add(block.nodes.len())),
        }
    }

    fn iter(self) -> FunctionOperationsIter<'a> {
        match self {
            #[cfg(any(test, feature = "test-support"))]
            Self::Abstract(function) => FunctionOperationsIter::Abstract {
                blocks: function.blocks.as_slice(),
                block_index: 0,
                operation_index: 0,
            },
            Self::Unit(function) => FunctionOperationsIter::Unit {
                blocks: function.blocks.as_slice(),
                block_index: 0,
                node_index: 0,
            },
        }
    }
}

enum FunctionOperationsIter<'a> {
    #[cfg(any(test, feature = "test-support"))]
    Abstract {
        blocks: &'a [abstract_operations::AbstractBlock],
        block_index: usize,
        operation_index: usize,
    },
    Unit {
        blocks: &'a [optimization_unit::OptimizationBlock],
        block_index: usize,
        node_index: usize,
    },
}

impl<'a> Iterator for FunctionOperationsIter<'a> {
    type Item = &'a Operation;

    fn next(&mut self) -> Option<Self::Item> {
        match self {
            #[cfg(any(test, feature = "test-support"))]
            Self::Abstract {
                blocks,
                block_index,
                operation_index,
            } => {
                while let Some(block) = blocks.get(*block_index) {
                    if let Some(operation) = block.operations.get(*operation_index) {
                        *operation_index += 1;
                        return Some(operation);
                    }
                    *block_index += 1;
                    *operation_index = 0;
                }
                None
            }
            Self::Unit {
                blocks,
                block_index,
                node_index,
            } => {
                while let Some(block) = blocks.get(*block_index) {
                    if let Some(node) = block.nodes.get(*node_index) {
                        *node_index += 1;
                        return Some(&node.operation);
                    }
                    *block_index += 1;
                    *node_index = 0;
                }
                None
            }
        }
    }
}

#[cfg(any(test, feature = "test-support"))]
pub fn capture_source_publication(
    plan: &AbstractOperationPlan,
) -> Result<NativePublicationFacts, String> {
    let sources: Vec<(&AbstractFunction, FunctionOperations<'_>)> = plan
        .functions
        .iter()
        .map(|function| (function, FunctionOperations::Abstract(function)))
        .collect();
    capture_source_publication_with_sources(plan, &sources)
}

pub fn capture_source_publication_from_unit(
    plan: &AbstractOperationPlan,
    unit: &optimization_unit::PsiOptimizationUnit,
) -> Result<NativePublicationFacts, String> {
    if plan.functions.len() != unit.functions.len() {
        return Err("publication function roster differs from its unit".into());
    }
    let sources: Vec<(&AbstractFunction, FunctionOperations<'_>)> = plan
        .functions
        .iter()
        .zip(&unit.functions)
        .map(|(header, unit_fn)| {
            if header.machine != unit_fn.machine {
                return Err("publication function identity differs from its unit".into());
            }
            Ok((header, FunctionOperations::Unit(unit_fn)))
        })
        .collect::<Result<Vec<_>, String>>()?;
    capture_source_publication_with_sources(plan, &sources)
}

fn capture_source_publication_with_sources(
    plan: &AbstractOperationPlan,
    sources: &[(&AbstractFunction, FunctionOperations<'_>)],
) -> Result<NativePublicationFacts, String> {
    let layouts = StructuralLayouts::new(plan.structural_types.as_slice()).ok();
    let escape_facts = analyze_shared_borrow_escapes(sources);
    let capture_one = |layouts: Option<&StructuralLayouts<'_>>,
                       function: &AbstractFunction,
                       ops: FunctionOperations<'_>|
     -> Result<(NativeFunctionPublication, bool), String> {
        let count = ops
            .operation_count()
            .ok_or("publication operation count overflows")?;
        let operation_count = u32::try_from(count)
            .map_err(|_| "publication operation count exceeds its wire range")?;
        let mut sites = Vec::with_capacity(count);
        let constant_aggregates = if has_poolable_aggregate_candidates(ops) {
            let constants = scalar_constant_definitions(ops);
            constant_aggregate_literals(
                plan,
                function,
                ops,
                layouts,
                constants.as_ref(),
                &escape_facts,
            )
        } else {
            DenseIdMap::new()
        };
        let mut byte_literals = Vec::new();
        let mut call_targets = Vec::new();
        let mut owns_boundary = false;
        for (ordinal, operation) in ops.iter().enumerate() {
            owns_boundary |= is_boundary_occurrence(operation);
            let ordinal = u32::try_from(ordinal)
                .map_err(|_| "publication source ordinal exceeds its wire range")?;
            if let Some(identity) = operation.psi_operation() {
                sites.push((PsiProvenance::Operation(identity), ordinal));
            } else {
                let before = sites.len();
                for (edge, _) in operation.cleanup_rosters() {
                    sites.push((PsiProvenance::Edge(edge), ordinal));
                }
                if sites.len() == before {
                    #[allow(
                        clippy::wildcard_enum_match_arm,
                        reason = "subset dispatch over full 100+ variant operation catalog"
                    )]
                    let edge = match operation {
                        Operation::InvokeNoNormal { psi_edge, .. }
                        | Operation::ExternalCompletion { psi_edge, .. }
                        | Operation::EliminateEmpty { psi_edge, .. }
                        | Operation::Crash { psi_edge, .. }
                        | Operation::PrivilegeExit { psi_edge, .. } => *psi_edge,
                        _ => return Err("publication operation has no semantic occurrence".into()),
                    };
                    sites.push((PsiProvenance::Edge(edge), ordinal));
                }
            }
            if let Operation::EstablishByteSequenceLiteral {
                psi_operation,
                place,
                bytes,
                ..
            } = operation
            {
                byte_literals.push(NativeByteLiteral {
                    operation: *psi_operation,
                    place: place.id,
                    alignment: 1,
                    bytes: Arc::from(bytes.as_slice()),
                });
            } else if !constant_aggregates.is_empty()
                && let Some(psi_operation) = operation.psi_operation()
                && let Some(literal) = constant_aggregates.get(&psi_operation)
            {
                byte_literals.push(literal.clone());
            }
            if let Operation::CallStructural {
                psi_operation,
                callee,
                ..
            } = operation
            {
                call_targets.push((*psi_operation, *callee));
            }
        }
        if sites.len() > 1 {
            if !sites.is_sorted_by_key(|row| row.0) {
                sites.sort_unstable_by_key(|row| row.0);
            }
            // A conditional or case dispatch may repeat one edge within that same
            // source operation. Reusing it at another ordinal remains an error.
            sites.dedup();
        }
        if byte_literals.len() > 1 && !byte_literals.is_sorted_by_key(|row| row.operation) {
            byte_literals.sort_unstable_by_key(|row| row.operation);
        }
        if call_targets.len() > 1 && !call_targets.is_sorted_by_key(|row| row.0) {
            call_targets.sort_unstable_by_key(|row| row.0);
        }
        Ok((
            NativeFunctionPublication {
                machine: function.machine,
                operation_count,
                sites,
                byte_literals,
                call_targets,
            },
            owns_boundary,
        ))
    };
    let captured: Vec<(NativeFunctionPublication, bool)> = sources
        .iter()
        .map(|&(function, ops)| capture_one(layouts.as_ref(), function, ops))
        .collect::<Result<Vec<_>, String>>()?;
    let mut functions = Vec::with_capacity(captured.len());
    let mut boundary_owners = Vec::new();
    for (publication, owns_boundary) in captured {
        if owns_boundary {
            boundary_owners.push(publication.machine);
        }
        functions.push(publication);
    }
    let catalogs = target_vocabulary::NativeCodeCatalogs::seal(plan.callables.clone())
        .map_err(|error| format!("publication code catalogs cannot be encoded: {error}"))?;
    NativePublicationFacts::seal_with_boundary_owners(functions, catalogs, boundary_owners)
        .map_err(str::to_owned)
}

#[cfg(test)]
pub(crate) fn verify_source_publication(
    plan: &AbstractOperationPlan,
    facts: &NativePublicationFacts,
) -> Result<(), &'static str> {
    let sources: Vec<(&AbstractFunction, FunctionOperations<'_>)> = plan
        .functions
        .iter()
        .map(|function| (function, FunctionOperations::Abstract(function)))
        .collect();
    verify_source_publication_with_sources(plan, &sources, facts)
}

pub(crate) fn verify_source_publication_from_unit(
    plan: &AbstractOperationPlan,
    unit: &optimization_unit::PsiOptimizationUnit,
    facts: &NativePublicationFacts,
) -> Result<(), &'static str> {
    if plan.functions.len() != unit.functions.len() {
        return Err("publication function roster differs from its unit");
    }
    let mut sources = Vec::with_capacity(plan.functions.len());
    for (header, unit_fn) in plan.functions.iter().zip(&unit.functions) {
        if header.machine != unit_fn.machine {
            return Err("publication function identity differs from its unit");
        }
        sources.push((header, FunctionOperations::Unit(unit_fn)));
    }
    verify_source_publication_with_sources(plan, &sources, facts)
}

fn verify_source_publication_with_sources(
    plan: &AbstractOperationPlan,
    sources: &[(&AbstractFunction, FunctionOperations<'_>)],
    facts: &NativePublicationFacts,
) -> Result<(), &'static str> {
    if facts.code_catalogs().callables() != &plan.callables {
        return Err("publication code catalogs differ from their source");
    }
    if sources.len() != facts.functions().len() {
        return Err("publication function roster differs from its source");
    }
    let layouts = StructuralLayouts::new(plan.structural_types.as_slice()).ok();
    let escape_facts = analyze_shared_borrow_escapes(sources);
    for (&(source, ops), current) in sources.iter().zip(facts.functions()) {
        let operation_count = ops
            .operation_count()
            .ok_or("publication function or operation count differs from its source")?;
        if source.machine != current.machine
            || usize::try_from(current.operation_count).ok() != Some(operation_count)
        {
            return Err("publication function or operation count differs from its source");
        }
        let constant_aggregates = if has_poolable_aggregate_candidates(ops) {
            let constants = scalar_constant_definitions(ops);
            constant_aggregate_literals(
                plan,
                source,
                ops,
                layouts.as_ref(),
                constants.as_ref(),
                &escape_facts,
            )
        } else {
            DenseIdMap::new()
        };
        let mut expected_site_count = 0usize;
        let mut expected_literal_count = 0usize;
        let mut expected_call_count = 0usize;
        let mut edges = Vec::new();
        let mut owns_boundary = false;
        for (ordinal, operation) in ops.iter().enumerate() {
            owns_boundary |= is_boundary_occurrence(operation);
            let ordinal = u32::try_from(ordinal)
                .map_err(|_| "publication source ordinal exceeds its wire range")?;
            edges.clear();
            if let Operation::CallStructural {
                psi_operation,
                callee,
                ..
            } = operation
            {
                if current.call_target(*psi_operation) != Some(*callee) {
                    return Err("publication call differs from its exact source target");
                }
                expected_call_count += 1;
            }
            if let Some(identity) = operation.psi_operation() {
                if current.ordinal(PsiProvenance::Operation(identity)) != Some(ordinal) {
                    return Err("publication operation site differs from its source ordinal");
                }
                expected_site_count += 1;
            } else {
                #[allow(
                    clippy::wildcard_enum_match_arm,
                    reason = "subset dispatch over full 100+ variant operation catalog"
                )]
                match operation {
                    abstract_operations::return_or_return_unit_pattern!(psi_edge, ..)
                    | Operation::ReturnStructural { psi_edge, .. }
                    | Operation::Jump { psi_edge, .. }
                    | Operation::InvokeNoNormal { psi_edge, .. }
                    | Operation::ExternalCompletion { psi_edge, .. }
                    | Operation::EliminateEmpty { psi_edge, .. }
                    | Operation::Crash { psi_edge, .. }
                    | Operation::PrivilegeExit { psi_edge, .. } => edges.push(*psi_edge),
                    Operation::Conditional {
                        when_true,
                        when_false,
                        ..
                    } => {
                        edges.extend([when_true.psi_edge, when_false.psi_edge]);
                    }
                    Operation::StructuralCase { cases, .. } => {
                        edges.extend(cases.iter().map(|case| case.psi_edge));
                    }
                    _ => return Err("source operation has no publication occurrence"),
                }
                if edges.len() > 1 {
                    if !edges.is_sorted() {
                        edges.sort_unstable();
                    }
                    edges.dedup();
                }
                for edge in &edges {
                    if current.ordinal(PsiProvenance::Edge(*edge)) != Some(ordinal) {
                        return Err("publication edge site differs from its source ordinal");
                    }
                }
                expected_site_count += edges.len();
            }
            if let Operation::EstablishByteSequenceLiteral {
                psi_operation,
                place,
                bytes,
                ..
            } = operation
            {
                let row = current
                    .byte_literal(*psi_operation)
                    .ok_or("publication literal is missing from its source occurrence")?;
                if row.place != place.id
                    || row.alignment != 1
                    || row.bytes.as_ref() != bytes.as_slice()
                {
                    return Err("publication literal differs from its source place or bytes");
                }
                expected_literal_count += 1;
            } else if !constant_aggregates.is_empty()
                && let Some(psi_operation) = operation.psi_operation()
                && let Some(expected) = constant_aggregates.get(&psi_operation)
            {
                let row = current
                    .byte_literal(expected.operation)
                    .ok_or("publication literal is missing from its source occurrence")?;
                if row != expected {
                    return Err("publication literal differs from its source place or bytes");
                }
                expected_literal_count += 1;
            }
        }
        if owns_boundary != facts.owns_boundary(source.machine) {
            return Err("publication boundary ownership differs from its source");
        }
        if expected_site_count != current.sites.len()
            || expected_literal_count != current.byte_literals.len()
        {
            return Err("publication adds or drops a source site or literal");
        }
        if expected_call_count != current.call_targets.len() {
            return Err("publication adds or drops a source call occurrence");
        }
    }
    Ok(())
}

fn has_poolable_aggregate_candidates(ops: FunctionOperations<'_>) -> bool {
    ops.iter().any(|operation| {
        matches!(
            operation,
            Operation::EstablishScalarArray { .. }
                | Operation::EstablishRecord { .. }
                | Operation::EstablishStructuralArray { .. }
        )
    })
}

fn scalar_constant_definitions(
    ops: FunctionOperations<'_>,
) -> Option<DenseIdMap<ValueId, &Operation>> {
    let mut definitions = DenseIdMap::new();
    for operation in ops.iter() {
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "subset dispatch over full 100+ variant operation catalog"
        )]
        let value = match operation {
            Operation::IntegerConstant {
                observed: None,
                result,
                ..
            }
            | Operation::BooleanConstant { result, .. }
            | Operation::IeeeFloatConstant { result, .. } => *result,
            _ => continue,
        };
        if definitions.insert(value, operation).is_some() {
            return None;
        }
    }
    Some(definitions)
}

struct SharedBorrowEscapeFacts {
    escaping_machines: DenseIdSet<MachineId>, // Machines that may observe addresses, upgrade mutability, or cross a boundary/callable, closed backward over callers.
    returned_borrow_escapes: DenseIdSet<MachineId>, // Machines whose returned shared borrows can reach an escaping caller, closed forward over `CallStructural` edges.
}

fn analyze_shared_borrow_escapes(
    sources: &[(&AbstractFunction, FunctionOperations<'_>)],
) -> SharedBorrowEscapeFacts {
    let function_count = sources.len();
    let mut escaping_machines = DenseIdSet::new();
    if function_count == 0 {
        return SharedBorrowEscapeFacts {
            escaping_machines,
            returned_borrow_escapes: DenseIdSet::new(),
        };
    }
    let mut machine_to_index: DenseIdMap<MachineId, u32> = DenseIdMap::new();
    for (function_index, &(_, ops)) in sources.iter().enumerate() {
        machine_to_index.insert(ops.machine(), function_index as u32);
    }
    // Scan all functions to seed directly-escaping machines and extract compact
    // inter-procedural call edges (in parallel when multiple workers are available).
    let scan_function = |ops: FunctionOperations<'_>| {
        let mut directly_escapes = false;
        let mut forward: Vec<MachineId> = Vec::new();
        let mut reverse: Vec<u32> = Vec::new();
        for operation in ops.iter() {
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "subset dispatch over full 100+ variant operation catalog"
            )]
            match operation {
                Operation::ObserveStorageLocation { .. }
                | Operation::UpgradeMutability { .. }
                | Operation::BoundaryCall { .. }
                | Operation::ExternalCompletion { .. } => {
                    directly_escapes = true;
                }
                Operation::CallStructural { callee, .. } => match callee {
                    target_vocabulary::NativeCallTarget::Machine(target) => {
                        forward.push(*target);
                        if let Some(&callee_index) = machine_to_index.get(target) {
                            reverse.push(callee_index);
                        }
                    }
                    _ => {
                        directly_escapes = true;
                    }
                },
                Operation::InvokeNoNormal { callee, .. } => {
                    if let Some(&callee_index) = machine_to_index.get(callee) {
                        reverse.push(callee_index);
                    }
                }
                _ => {}
            }
        }
        (directly_escapes, forward, reverse)
    };
    let scanned: Vec<(bool, Vec<MachineId>, Vec<u32>)> =
        sources.iter().map(|&(_, ops)| scan_function(ops)).collect();
    let mut escape_worklist: Vec<MachineId> = Vec::new();
    let mut reverse_edges: Vec<(u32, MachineId)> = Vec::new();
    let mut forward_offsets: Vec<u32> = Vec::with_capacity(function_count + 1);
    let mut forward_targets: Vec<MachineId> = Vec::new();
    forward_offsets.push(0u32);
    for (&(_, ops), (directly_escapes, forward, reverse)) in sources.iter().zip(scanned) {
        let machine = ops.machine();
        forward_targets.extend(forward);
        forward_offsets.push(forward_targets.len() as u32);
        for callee_index in reverse {
            reverse_edges.push((callee_index, machine));
        }
        if directly_escapes && escaping_machines.insert(machine) {
            escape_worklist.push(machine);
        }
    }
    if escape_worklist.is_empty() {
        return SharedBorrowEscapeFacts {
            escaping_machines,
            returned_borrow_escapes: DenseIdSet::new(),
        };
    }

    // Build flat u32 CSR over reverse edges for O(V + E) backward propagation,
    // reusing `rev_counts` in place as the write cursor.
    let mut rev_counts = vec![0u32; function_count];
    for &(callee_index, _) in &reverse_edges {
        rev_counts[callee_index as usize] += 1;
    }
    let mut rev_offsets: Vec<u32> = Vec::with_capacity(function_count + 1);
    let mut running = 0u32;
    rev_offsets.push(0u32);
    for slot in &mut rev_counts {
        let count = *slot;
        *slot = running;
        running += count;
        rev_offsets.push(running);
    }
    let mut rev_callers = vec![sources[0].1.machine(); reverse_edges.len()];
    for &(callee_index, caller_machine) in &reverse_edges {
        let idx = callee_index as usize;
        let slot = rev_counts[idx] as usize;
        rev_callers[slot] = caller_machine;
        rev_counts[idx] = (slot + 1) as u32;
    }
    while let Some(machine) = escape_worklist.pop() {
        let Some(&callee_u32) = machine_to_index.get(&machine) else {
            continue;
        };
        let callee_index = callee_u32 as usize;
        let start = rev_offsets[callee_index] as usize;
        let end = rev_offsets[callee_index + 1] as usize;
        for &caller_machine in &rev_callers[start..end] {
            if escaping_machines.insert(caller_machine) {
                escape_worklist.push(caller_machine);
            }
        }
    }

    // O(V + E) forward propagation over `CallStructural` edges.
    let mut returned_borrow_escapes = escaping_machines.clone();
    let mut forward_worklist: Vec<u32> = Vec::new();
    for (function_index, &(_, ops)) in sources.iter().enumerate() {
        if returned_borrow_escapes.contains(&ops.machine()) {
            forward_worklist.push(function_index as u32);
        }
    }
    while let Some(caller_u32) = forward_worklist.pop() {
        let caller_index = caller_u32 as usize;
        let start = forward_offsets[caller_index] as usize;
        let end = forward_offsets[caller_index + 1] as usize;
        for &target in &forward_targets[start..end] {
            if returned_borrow_escapes.insert(target)
                && let Some(&target_index) = machine_to_index.get(&target)
            {
                forward_worklist.push(target_index);
            }
        }
    }
    SharedBorrowEscapeFacts {
        escaping_machines,
        returned_borrow_escapes,
    }
}

fn is_plain_poolable_aggregate(
    plan: &AbstractOperationPlan,
    structural_type: StructuralTypeId,
    multiplicity: terminal_psi::StructuralMultiplicity,
    has_claims: bool,
    has_qualification_establishments: bool,
) -> bool {
    if has_claims || has_qualification_establishments {
        return false;
    }
    match multiplicity {
        terminal_psi::StructuralMultiplicity::Unrestricted => true,
        terminal_psi::StructuralMultiplicity::Affine => {
            plan.structural_type(structural_type).is_some_and(|decl| {
                decl.no_code_affine_cleanup
                    && !decl.owns_linear_claim
                    && decl.nominal_cleanup.is_none()
            })
        }
        terminal_psi::StructuralMultiplicity::Linear => false,
    }
}

fn checked_align_up_u32(offset: u32, alignment: u32) -> Option<u32> {
    if !alignment.is_power_of_two() {
        return None;
    }
    let mask = alignment - 1;
    offset.checked_add(mask).map(|v| v & !mask)
}

fn constant_aggregate_literals(
    plan: &AbstractOperationPlan,
    function: &AbstractFunction,
    ops: FunctionOperations<'_>,
    layouts: Option<&StructuralLayouts<'_>>,
    constants: Option<&DenseIdMap<ValueId, &Operation>>,
    escape_facts: &SharedBorrowEscapeFacts,
) -> DenseIdMap<OperationId, NativeByteLiteral> {
    let mut literals = DenseIdMap::new();
    let (Some(layouts), Some(constants)) = (layouts, constants) else {
        return literals;
    };
    let candidates: Vec<(OperationId, &Operation)> = ops
        .iter()
        .filter_map(|operation| {
            let psi_operation = operation.psi_operation()?;
            matches!(
                operation,
                Operation::EstablishScalarArray { .. }
                    | Operation::EstablishRecord { .. }
                    | Operation::EstablishStructuralArray { .. }
                    | Operation::EstablishZeroedStructural { .. }
            )
            .then_some((psi_operation, operation))
        })
        .collect();
    if candidates.is_empty() {
        return literals;
    }

    // Build a candidate dependency CSR (`producer_candidate -> waiting_candidates`)
    // so each constant aggregate candidate is evaluated at most once when all of
    // its nested structural dependencies have joined `constant_places`.
    let candidate_count = candidates.len();
    let mut producer_by_slot: DenseIdMap<PlaceId, u32> = DenseIdMap::new();
    for (candidate_index, &(_, operation)) in candidates.iter().enumerate() {
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "subset dispatch over full 100+ variant operation catalog"
        )]
        let result_place = match operation {
            Operation::EstablishScalarArray { result, .. }
            | Operation::EstablishRecord { result, .. }
            | Operation::EstablishStructuralArray { result, .. }
            | Operation::EstablishZeroedStructural { result, .. } => result.place,
            _ => continue,
        };
        producer_by_slot.insert(result_place, candidate_index as u32);
    }

    let mut remaining_deps = vec![0u32; candidate_count];
    let mut dep_edges: Vec<(u32, u32)> = Vec::new();
    let mut ready_queue: VecDeque<u32> = VecDeque::new();
    let mut seen_producers: Vec<u32> = Vec::new();
    let mut seen_producer_stamp = vec![0u32; candidate_count];
    for (candidate_index, &(_, operation)) in candidates.iter().enumerate() {
        let candidate_u32 = candidate_index as u32;
        seen_producers.clear();
        let producer_stamp = candidate_u32 + 1;
        let mut resolvable = true;
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "subset dispatch over full 100+ variant operation catalog"
        )]
        match operation {
            Operation::EstablishScalarArray { .. }
            | Operation::EstablishZeroedStructural { .. } => {}
            Operation::EstablishRecord { fields, .. } => {
                for field in fields {
                    if let terminal_psi::RecordFieldValue::Structural(arg) = &field.value {
                        if !arg.path.is_empty() || arg.access == StructuralAccess::MutableBorrow {
                            resolvable = false;
                            break;
                        }
                        let Some(&producer_index) = producer_by_slot.get(&arg.place) else {
                            resolvable = false;
                            break;
                        };
                        if producer_index == candidate_u32 {
                            resolvable = false;
                            break;
                        }
                        if seen_producer_stamp[producer_index as usize] != producer_stamp {
                            seen_producer_stamp[producer_index as usize] = producer_stamp;
                            seen_producers.push(producer_index);
                        }
                    }
                }
            }
            Operation::EstablishStructuralArray { elements, .. } => {
                for arg in elements {
                    if !arg.path.is_empty() || arg.access == StructuralAccess::MutableBorrow {
                        resolvable = false;
                        break;
                    }
                    let Some(&producer_index) = producer_by_slot.get(&arg.place) else {
                        resolvable = false;
                        break;
                    };
                    if producer_index == candidate_u32 {
                        resolvable = false;
                        break;
                    }
                    if seen_producer_stamp[producer_index as usize] != producer_stamp {
                        seen_producer_stamp[producer_index as usize] = producer_stamp;
                        seen_producers.push(producer_index);
                    }
                }
            }
            _ => {
                resolvable = false;
            }
        }
        if !resolvable {
            continue;
        }
        remaining_deps[candidate_index] = seen_producers.len() as u32;
        if seen_producers.is_empty() {
            ready_queue.push_back(candidate_u32);
        } else {
            for &producer_index in &seen_producers {
                dep_edges.push((producer_index, candidate_u32));
            }
        }
    }

    let (waiter_offsets, waiter_candidates) = build_u32_csr(candidate_count, &dep_edges);

    let mut constant_places: DenseIdMap<PlaceId, Arc<[u8]>> = DenseIdMap::new();
    let mut read_only_index: Option<ReadOnlyAliasIndex<'_>> = None;
    while let Some(candidate_u32) = ready_queue.pop_front() {
        let candidate_index = candidate_u32 as usize;
        let (psi_operation, operation) = candidates[candidate_index];
        if literals.contains_key(&psi_operation) {
            continue;
        }
        let is_zeroed_only = matches!(operation, Operation::EstablishZeroedStructural { .. });
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "subset dispatch over full 100+ variant operation catalog"
        )]
        let encoded = match operation {
            Operation::EstablishScalarArray {
                result, elements, ..
            } => encode_constant_scalar_array(
                layouts,
                constants,
                result.is_unrestricted_plain(),
                result.place,
                result.structural_type,
                elements,
            ),
            Operation::EstablishRecord {
                result,
                fields,
                instantiated,
                ..
            } => encode_constant_record(
                plan,
                layouts,
                constants,
                &constant_places,
                is_plain_poolable_aggregate(
                    plan,
                    result.structural_type,
                    result.multiplicity,
                    !result.claims.is_empty(),
                    !result.qualification_establishments.is_empty(),
                ),
                result.place,
                result.structural_type,
                fields,
                |field_id| instantiated.get(field_id),
            ),
            Operation::EstablishStructuralArray {
                result, elements, ..
            } => encode_constant_structural_array(
                plan,
                layouts,
                &constant_places,
                is_plain_poolable_aggregate(
                    plan,
                    result.structural_type,
                    result.multiplicity,
                    !result.claims.is_empty(),
                    !result.qualification_establishments.is_empty(),
                ),
                result.place,
                result.structural_type,
                elements,
            ),
            Operation::EstablishZeroedStructural { result, .. } => {
                encode_constant_zeroed_structural(
                    layouts,
                    is_plain_poolable_aggregate(
                        plan,
                        result.structural_type,
                        result.multiplicity,
                        !result.claims.is_empty(),
                        !result.qualification_establishments.is_empty(),
                    ),
                    result.place,
                    result.structural_type,
                )
            }
            _ => None,
        };
        let Some((place, alignment, bytes)) = encoded else {
            continue;
        };
        let index = read_only_index
            .get_or_insert_with(|| ReadOnlyAliasIndex::new(plan, function, ops, escape_facts));
        if !index.is_read_only(psi_operation, place) {
            continue;
        }
        let bytes: Arc<[u8]> = Arc::from(bytes);
        constant_places.insert(place, Arc::clone(&bytes));
        if !is_zeroed_only {
            literals.insert(
                psi_operation,
                NativeByteLiteral {
                    operation: psi_operation,
                    place,
                    alignment,
                    bytes,
                },
            );
        }
        let w_start = waiter_offsets[candidate_index] as usize;
        let w_end = waiter_offsets[candidate_index + 1] as usize;
        for &waiter_u32 in &waiter_candidates[w_start..w_end] {
            let waiter_index = waiter_u32 as usize;
            if remaining_deps[waiter_index] > 0 {
                remaining_deps[waiter_index] -= 1;
                if remaining_deps[waiter_index] == 0 {
                    ready_queue.push_back(waiter_u32);
                }
            }
        }
    }
    literals
}

fn encode_constant_scalar_array(
    layouts: &StructuralLayouts<'_>,
    constants: &DenseIdMap<ValueId, &Operation>,
    is_unrestricted_plain: bool,
    place: PlaceId,
    structural_type: StructuralTypeId,
    elements: &[ValueId],
) -> Option<(PlaceId, u8, Vec<u8>)> {
    if !is_unrestricted_plain || elements.is_empty() {
        return None;
    }
    let storage = layouts.scalar_array_storage(structural_type)?;
    let shape = storage.shape();
    if !storage.matches(structural_type, shape, elements.len())
        || shape.byte_size == 0
        || !shape.alignment.is_power_of_two()
        || shape.alignment > 16
    {
        return None;
    }
    let alignment = u8::try_from(shape.alignment).ok()?;
    let byte_size = usize::try_from(shape.byte_size).ok()?;
    let mut bytes = vec![0u8; byte_size];
    for (ordinal, value) in elements.iter().enumerate() {
        let offset = usize::try_from(storage.element_byte_offset(ordinal)?).ok()?;
        let (width, encoded) = encode_scalar_constant(constants.get(value)?, storage.element())?;
        let end = offset.checked_add(width)?;
        if end > bytes.len() {
            return None;
        }
        bytes[offset..end].copy_from_slice(&encoded[..width]);
    }
    Some((place, alignment, bytes))
}

fn encode_constant_record<'a>(
    plan: &AbstractOperationPlan,
    layouts: &StructuralLayouts<'_>,
    constants: &DenseIdMap<ValueId, &Operation>,
    constant_places: &DenseIdMap<PlaceId, Arc<[u8]>>,
    is_unrestricted_plain: bool,
    place: PlaceId,
    structural_type: StructuralTypeId,
    fields: &[terminal_psi::RecordFieldInitializer],
    instantiated_field: impl Fn(
        semantic_vocabulary::StructuralFieldId,
    ) -> Option<&'a terminal_psi::StructuralFieldType>,
) -> Option<(PlaceId, u8, Vec<u8>)> {
    if !is_unrestricted_plain || fields.is_empty() {
        return None;
    }
    let declaration = plan.structural_type(structural_type)?;
    let StructuralTypeShape::Record {
        fields: expected,
        storage: terminal_psi::StructuralRecordStorage::Packed,
    } = &declaration.shape
    else {
        return None;
    };
    let shape = layouts.shape(structural_type).ok()?;
    if shape.byte_size == 0 || !shape.alignment.is_power_of_two() || shape.alignment > 16 {
        return None;
    }
    let is_live_record_field = |field: &&terminal_psi::StructuralFieldDeclaration| {
        !field.relevance.is_erased()
            && !matches!(
                field.field_type,
                terminal_psi::StructuralFieldType::Erased { .. }
            )
    };
    let live_expected_count = expected.iter().filter(is_live_record_field).count();
    if fields.len() != live_expected_count {
        return None;
    }
    let alignment = u8::try_from(shape.alignment).ok()?;
    let byte_size = usize::try_from(shape.byte_size).ok()?;
    let mut bytes = vec![0u8; byte_size];
    let mut offset = 0u32;
    let mut max_align = 1u16;
    for (field, expected) in fields
        .iter()
        .zip(expected.iter().filter(is_live_record_field))
    {
        if field.field != expected.id {
            return None;
        }
        let field_type = instantiated_field(expected.id).unwrap_or(&expected.field_type);
        let field_shape = layouts.field_shape(field_type, structural_type).ok()?;
        offset = checked_align_up_u32(offset, u32::from(field_shape.alignment))?;
        max_align = max_align.max(field_shape.alignment);
        let start = usize::try_from(offset).ok()?;
        let field_size = usize::try_from(field_shape.byte_size).ok()?;
        let end = start.checked_add(field_size)?;
        if end > bytes.len() {
            return None;
        }
        match (&field.value, field_type) {
            (
                terminal_psi::RecordFieldValue::Scalar { value, .. },
                terminal_psi::StructuralFieldType::Scalar(scalar),
            ) => {
                let closed = ClosedScalarType::try_from(*scalar).ok()?;
                let (width, encoded) = encode_scalar_constant(constants.get(value)?, closed)?;
                if width != field_size {
                    return None;
                }
                bytes[start..end].copy_from_slice(&encoded[..width]);
            }
            (
                terminal_psi::RecordFieldValue::Scalar { value, .. },
                terminal_psi::StructuralFieldType::RefinedScalar(refinement),
            ) => {
                let closed = ClosedScalarType::try_from(refinement.carrier()).ok()?;
                let (width, encoded) = encode_scalar_constant(constants.get(value)?, closed)?;
                if width != field_size {
                    return None;
                }
                bytes[start..end].copy_from_slice(&encoded[..width]);
            }
            (
                terminal_psi::RecordFieldValue::Scalar { value, .. },
                terminal_psi::StructuralFieldType::BoundedInteger(bounds),
            ) => {
                let closed = ClosedScalarType::try_from(semantic_vocabulary::ScalarType::Integer(
                    bounds.integer_type(),
                ))
                .ok()?;
                let (width, encoded) = encode_scalar_constant(constants.get(value)?, closed)?;
                if width != field_size {
                    return None;
                }
                bytes[start..end].copy_from_slice(&encoded[..width]);
            }
            (
                terminal_psi::RecordFieldValue::Scalar { value, .. },
                terminal_psi::StructuralFieldType::IeeeFloat(format),
            ) => {
                let closed = ClosedScalarType::IeeeFloat(*format);
                let (width, encoded) = encode_scalar_constant(constants.get(value)?, closed)?;
                if width != field_size {
                    return None;
                }
                bytes[start..end].copy_from_slice(&encoded[..width]);
            }
            (
                terminal_psi::RecordFieldValue::Structural(arg),
                terminal_psi::StructuralFieldType::Structural(_),
            ) => {
                if !arg.path.is_empty() || arg.access == StructuralAccess::MutableBorrow {
                    return None;
                }
                let nested = constant_places.get(&arg.place)?;
                if nested.len() != field_size {
                    return None;
                }
                bytes[start..end].copy_from_slice(nested);
            }
            _ => return None,
        }
        offset = offset.checked_add(field_shape.byte_size)?;
    }
    if checked_align_up_u32(offset, u32::from(max_align))? != shape.byte_size
        || max_align != shape.alignment
    {
        return None;
    }
    Some((place, alignment, bytes))
}

fn encode_constant_structural_array(
    plan: &AbstractOperationPlan,
    layouts: &StructuralLayouts<'_>,
    constant_places: &DenseIdMap<PlaceId, Arc<[u8]>>,
    is_unrestricted_plain: bool,
    place: PlaceId,
    structural_type: StructuralTypeId,
    elements: &[terminal_psi::StructuralArgument],
) -> Option<(PlaceId, u8, Vec<u8>)> {
    if !is_unrestricted_plain || elements.is_empty() {
        return None;
    }
    let declaration = plan.structural_type(structural_type)?;
    let StructuralTypeShape::FixedArray {
        element,
        length: terminal_psi::ArrayExtent::Literal(length),
    } = declaration.shape
    else {
        return None;
    };
    if u64::try_from(elements.len()).ok() != Some(length) {
        return None;
    }
    let shape = layouts.shape(structural_type).ok()?;
    let element_shape = layouts.shape(element).ok()?;
    let stride = checked_align_up_u32(element_shape.byte_size, u32::from(element_shape.alignment))?;
    if shape.byte_size == 0
        || !shape.alignment.is_power_of_two()
        || shape.alignment > 16
        || u64::from(stride).checked_mul(length) != Some(u64::from(shape.byte_size))
    {
        return None;
    }
    let alignment = u8::try_from(shape.alignment).ok()?;
    let byte_size = usize::try_from(shape.byte_size).ok()?;
    let elem_size = usize::try_from(element_shape.byte_size).ok()?;
    let mut bytes = vec![0u8; byte_size];
    for (ordinal, arg) in elements.iter().enumerate() {
        if !arg.path.is_empty() || arg.access == StructuralAccess::MutableBorrow {
            return None;
        }
        let nested = constant_places.get(&arg.place)?;
        if nested.len() != elem_size {
            return None;
        }
        let start = usize::try_from(u32::try_from(ordinal).ok()?.checked_mul(stride)?).ok()?;
        let end = start.checked_add(elem_size)?;
        if end > bytes.len() {
            return None;
        }
        bytes[start..end].copy_from_slice(nested);
    }
    Some((place, alignment, bytes))
}

fn encode_constant_zeroed_structural(
    layouts: &StructuralLayouts<'_>,
    is_unrestricted_plain: bool,
    place: PlaceId,
    structural_type: StructuralTypeId,
) -> Option<(PlaceId, u8, Vec<u8>)> {
    if !is_unrestricted_plain {
        return None;
    }
    let shape = layouts.shape(structural_type).ok()?;
    if shape.byte_size == 0 || !shape.alignment.is_power_of_two() || shape.alignment > 16 {
        return None;
    }
    let alignment = u8::try_from(shape.alignment).ok()?;
    let byte_size = usize::try_from(shape.byte_size).ok()?;
    Some((place, alignment, vec![0u8; byte_size]))
}

fn encode_scalar_constant(
    operation: &Operation,
    element: ClosedScalarType,
) -> Option<(usize, [u8; 16])> {
    let mut encoded = [0u8; 16];
    match (operation, element) {
        (
            Operation::IntegerConstant {
                observed: None,
                scalar_type,
                value,
                ..
            },
            ClosedScalarType::Integer(int),
        ) if *scalar_type == element.as_checking() && int.carrier() == IntegerCarrier::Fixed => {
            let bits = usize::from(int.bits());
            let width = bits.div_ceil(8);
            if !(1..=16).contains(&width) || bits != width * 8 {
                return None;
            }
            match *value {
                IntegerValue::Signed(signed) => {
                    let fits = if bits == 128 {
                        true
                    } else {
                        let min = -(1i128 << (bits - 1));
                        let max = (1i128 << (bits - 1)) - 1;
                        signed >= min && signed <= max
                    };
                    if !fits {
                        return None;
                    }
                    encoded = signed.to_le_bytes();
                }
                IntegerValue::Unsigned(unsigned) => {
                    let max = if bits == 128 {
                        u128::MAX
                    } else {
                        (1u128 << bits) - 1
                    };
                    if unsigned > max {
                        return None;
                    }
                    encoded = unsigned.to_le_bytes();
                }
            }
            Some((width, encoded))
        }
        (
            Operation::BooleanConstant {
                value, result_type, ..
            },
            ClosedScalarType::BooleanBits(width),
        ) if *result_type == semantic_vocabulary::ScalarType::BooleanBits(width)
            && width.bits() <= 128 =>
        {
            encoded[0] = u8::from(*value);
            Some((usize::from(width.bytes()), encoded))
        }
        (
            Operation::IeeeFloatConstant {
                value: IeeeFloatValue::Binary32(bits),
                ..
            },
            ClosedScalarType::IeeeFloat(IeeeFloatFormat::Binary32),
        ) => {
            encoded[..4].copy_from_slice(&bits.to_le_bytes());
            Some((4, encoded))
        }
        (
            Operation::IeeeFloatConstant {
                value: IeeeFloatValue::Binary64(bits),
                ..
            },
            ClosedScalarType::IeeeFloat(IeeeFloatFormat::Binary64),
        ) => {
            encoded[..8].copy_from_slice(&bits.to_le_bytes());
            Some((8, encoded))
        }
        _ => None,
    }
}

fn is_shared_borrow_type(plan: &AbstractOperationPlan, structural_type: StructuralTypeId) -> bool {
    let Some(declaration) = plan.structural_type(structural_type) else {
        return false;
    };
    matches!(
        declaration.shape,
        StructuralTypeShape::Reference {
            access: StructuralAccess::SharedBorrow,
            ..
        } | StructuralTypeShape::ElementView {
            access: Some(StructuralAccess::SharedBorrow),
            ..
        } | StructuralTypeShape::ByteSequence(
            ByteSequenceCarrier::BorrowedView {
                access: None | Some(StructuralAccess::SharedBorrow),
            } | ByteSequenceCarrier::BoundedView {
                access: None | Some(StructuralAccess::SharedBorrow),
                ..
            },
        )
    )
}

/// Prebuilt per-function CSR index mapping each structural slot to its incident
/// operations and valid monotone alias transfers, turning per-candidate read-only
/// verification from O(K * |ops|) whole-function rescans into O(|aliases| + |incident ops|).
struct ReadOnlyAliasIndex<'a> {
    plan: &'a AbstractOperationPlan,
    function: &'a AbstractFunction,
    escape_facts: &'a SharedBorrowEscapeFacts,
    operations: Vec<&'a Operation>,
    slot_by_id: DenseIdMap<PlaceId, u32>, // Maps each `PlaceId` to a dense `0..slot_count` CSR node index.
    slot_op_offsets: Vec<u32>, // CSR offsets into `slot_op_indices` (length `slot_count + 1`).
    slot_op_indices: Vec<u32>, // Indices into `operations` that touch each slot.
    alias_edge_offsets: Vec<u32>, // CSR offsets into `alias_edge_targets` (length `slot_count + 1`).
    alias_edge_targets: Vec<u32>, // Directed monotone alias edges (shared-borrow transfers and vacant whole moves).
    query_generation: u32, // Monotone stamp avoiding O(|slots| + |ops|) zero-fills per query; resets only on `u32::MAX`.
    slot_alias_gen: Vec<u32>, // `slot_alias_gen[s] == query_generation` iff slot `s` is in the active alias set.
    op_touched_gen: Vec<u32>, // `op_touched_gen[o] == query_generation` iff operation `o` is queued in `touched_ops`.
    bfs_queue: VecDeque<u32>,
    touched_ops: Vec<u32>,
}

impl<'a> ReadOnlyAliasIndex<'a> {
    fn new(
        plan: &'a AbstractOperationPlan,
        function: &'a AbstractFunction,
        ops: FunctionOperations<'a>,
        escape_facts: &'a SharedBorrowEscapeFacts,
    ) -> Self {
        let operations: Vec<&'a Operation> = ops.iter().collect();
        let mut slot_by_id: DenseIdMap<PlaceId, u32> = DenseIdMap::new();
        let mut last_touched_op: Vec<u32> = Vec::new();
        let mut touch_pairs: Vec<(u32, u32)> = Vec::new();
        let mut alias_edges: Vec<(u32, u32)> = Vec::new();

        let intern_and_touch = |slot_by_id: &mut DenseIdMap<PlaceId, u32>,
                                last_touched_op: &mut Vec<u32>,
                                touch_pairs: &mut Vec<(u32, u32)>,
                                id: PlaceId,
                                op_index: u32|
         -> u32 {
            let slot = if let Some(&existing) = slot_by_id.get(&id) {
                existing
            } else {
                let next_slot = last_touched_op.len() as u32;
                slot_by_id.insert(id, next_slot);
                last_touched_op.push(u32::MAX);
                next_slot
            };
            if last_touched_op[slot as usize] != op_index {
                last_touched_op[slot as usize] = op_index;
                touch_pairs.push((slot, op_index));
            }
            slot
        };

        let touch_cleanup = |slot_by_id: &mut DenseIdMap<PlaceId, u32>,
                             last_touched_op: &mut Vec<u32>,
                             touch_pairs: &mut Vec<(u32, u32)>,
                             actions: &[CleanupAction],
                             op_index: u32| {
            for action in actions {
                match action {
                    CleanupAction::DiscardRoot(_) | CleanupAction::RetireHome(_) => {}
                    CleanupAction::DiscardResidual(discard) => {
                        intern_and_touch(
                            slot_by_id,
                            last_touched_op,
                            touch_pairs,
                            discard.place,
                            op_index,
                        );
                    }
                    CleanupAction::InvokeOwned(cleanup) => {
                        intern_and_touch(
                            slot_by_id,
                            last_touched_op,
                            touch_pairs,
                            cleanup.subject.place,
                            op_index,
                        );
                    }
                }
            }
        };

        let record_binding = |slot_by_id: &mut DenseIdMap<PlaceId, u32>,
                              last_touched_op: &mut Vec<u32>,
                              touch_pairs: &mut Vec<(u32, u32)>,
                              alias_edges: &mut Vec<(u32, u32)>,
                              binding: &abstract_operations::AbstractStructuralBinding,
                              op_index: u32| {
            let arg_slot = intern_and_touch(
                slot_by_id,
                last_touched_op,
                touch_pairs,
                binding.argument.place,
                op_index,
            );
            let param_slot = intern_and_touch(
                slot_by_id,
                last_touched_op,
                touch_pairs,
                binding.parameter,
                op_index,
            );
            if binding.argument.access == StructuralAccess::SharedBorrow
                && let Some(param) = function.arrival_parameter(binding.parameter)
                && param.access == StructuralAccess::SharedBorrow
                && is_shared_borrow_type(plan, param.structural_type)
            {
                alias_edges.push((arg_slot, param_slot));
            }
        };

        for (op_index_usize, &operation) in operations.iter().enumerate() {
            let op_index = op_index_usize as u32;
            match operation {
                Operation::EstablishScalarArray { result, .. } => {
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        result.place,
                        op_index,
                    );
                }
                Operation::PrimitiveScalarRead { .. }
                | Operation::StructuralCaseMembership { .. }
                | Operation::StructuralScalarFieldRead { .. }
                | Operation::StructuralByteSequenceFieldLength { .. }
                | Operation::StructuralByteSequenceFieldRead { .. }
                | Operation::ReleaseReference { .. }
                | Operation::EliminateEmpty { .. }
                | Operation::StructuralCase { .. } => {}
                Operation::ObserveStorageLocation { source, .. } => {
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        *source,
                        op_index,
                    );
                }
                Operation::IntegerConstant { observed, .. } => {
                    if let Some(arg) = observed {
                        intern_and_touch(
                            &mut slot_by_id,
                            &mut last_touched_op,
                            &mut touch_pairs,
                            arg.place,
                            op_index,
                        );
                    }
                }
                Operation::ByteSequenceRead { source, .. }
                | Operation::ByteSequenceLength { source, .. }
                | Operation::ElementViewRead { source, .. }
                | Operation::ElementViewLength { source, .. }
                | Operation::PackedIntegerUnary { source, .. }
                | Operation::PackedFloatUnary { source, .. } => {
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        source.place,
                        op_index,
                    );
                }
                Operation::ByteSequencePredicate { operand, .. } => {
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        operand.argument().place,
                        op_index,
                    );
                }
                Operation::ByteSequenceEqual { left, right, .. } => {
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        left.argument().place,
                        op_index,
                    );
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        right.argument().place,
                        op_index,
                    );
                }
                Operation::PackedIntegerBinary { left, right, .. }
                | Operation::PackedFloatBinary { left, right, .. } => {
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        left.place,
                        op_index,
                    );
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        right.place,
                        op_index,
                    );
                }
                Operation::PackedIntegerTernary { a, b, c, .. }
                | Operation::PackedFloatTernary { a, b, c, .. } => {
                    for arg in [a, b, c] {
                        intern_and_touch(
                            &mut slot_by_id,
                            &mut last_touched_op,
                            &mut touch_pairs,
                            arg.place,
                            op_index,
                        );
                    }
                }
                Operation::EstablishReference { result, source, .. }
                | Operation::ByteSequenceSubslice { result, source, .. }
                | Operation::ElementViewSubslice { result, source, .. }
                | Operation::ElementViewFixedArray { result, source, .. } => {
                    let src_slot = intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        source.place,
                        op_index,
                    );
                    let res_slot = intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        result.place,
                        op_index,
                    );
                    if source.access == StructuralAccess::SharedBorrow
                        && is_shared_borrow_type(plan, result.structural_type)
                    {
                        alias_edges.push((src_slot, res_slot));
                    }
                }
                Operation::EstablishElementView {
                    result,
                    destination,
                    source,
                    ..
                } => {
                    let src_slot = intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        source.place,
                        op_index,
                    );
                    let res_slot = intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        result.place,
                        op_index,
                    );
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        *destination,
                        op_index,
                    );
                    if source.access == StructuralAccess::SharedBorrow
                        && is_shared_borrow_type(plan, result.structural_type)
                    {
                        alias_edges.push((src_slot, res_slot));
                    }
                }
                Operation::StructuralLeafCopy { result, .. } => {
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        result.place,
                        op_index,
                    );
                }
                Operation::CallStructural {
                    structural_arguments,
                    result,
                    ..
                } => {
                    for arg in structural_arguments {
                        intern_and_touch(
                            &mut slot_by_id,
                            &mut last_touched_op,
                            &mut touch_pairs,
                            arg.place,
                            op_index,
                        );
                    }
                    if let abstract_operations::AbstractStructuralCallResult::Structural {
                        result,
                        ..
                    } = result
                    {
                        intern_and_touch(
                            &mut slot_by_id,
                            &mut last_touched_op,
                            &mut touch_pairs,
                            result.place,
                            op_index,
                        );
                    }
                }
                Operation::BoundaryCall {
                    structural_arguments,
                    result,
                    ..
                } => {
                    for arg in structural_arguments {
                        intern_and_touch(
                            &mut slot_by_id,
                            &mut last_touched_op,
                            &mut touch_pairs,
                            arg.place,
                            op_index,
                        );
                    }
                    if let abstract_operations::AbstractBoundaryResult::Structural(result) = result
                    {
                        intern_and_touch(
                            &mut slot_by_id,
                            &mut last_touched_op,
                            &mut touch_pairs,
                            result.place,
                            op_index,
                        );
                    }
                }
                Operation::InvokeNoNormal {
                    structural_arguments,
                    ..
                }
                | Operation::ExternalCompletion {
                    structural_arguments,
                    ..
                } => {
                    for arg in structural_arguments {
                        intern_and_touch(
                            &mut slot_by_id,
                            &mut last_touched_op,
                            &mut touch_pairs,
                            arg.place,
                            op_index,
                        );
                    }
                }
                Operation::Jump {
                    structural_bindings,
                    cleanup_actions,
                    ..
                } => {
                    touch_cleanup(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        cleanup_actions,
                        op_index,
                    );
                    for binding in structural_bindings {
                        record_binding(
                            &mut slot_by_id,
                            &mut last_touched_op,
                            &mut touch_pairs,
                            &mut alias_edges,
                            binding,
                            op_index,
                        );
                    }
                }
                Operation::Conditional {
                    when_true,
                    when_false,
                    ..
                } => {
                    for successor in [when_true, when_false] {
                        touch_cleanup(
                            &mut slot_by_id,
                            &mut last_touched_op,
                            &mut touch_pairs,
                            &successor.cleanup_actions,
                            op_index,
                        );
                        for binding in &successor.structural_bindings {
                            record_binding(
                                &mut slot_by_id,
                                &mut last_touched_op,
                                &mut touch_pairs,
                                &mut alias_edges,
                                binding,
                                op_index,
                            );
                        }
                    }
                }
                Operation::Return {
                    cleanup_actions, ..
                }
                | Operation::ReturnUnit {
                    cleanup_actions, ..
                } => {
                    touch_cleanup(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        cleanup_actions,
                        op_index,
                    );
                }
                Operation::ReturnStructural {
                    source,
                    trivial_affine_locals,
                    cleanup_actions,
                    ..
                } => {
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        *source,
                        op_index,
                    );
                    for (_, local_place, _) in trivial_affine_locals {
                        intern_and_touch(
                            &mut slot_by_id,
                            &mut last_touched_op,
                            &mut touch_pairs,
                            local_place.id,
                            op_index,
                        );
                    }
                    touch_cleanup(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        cleanup_actions,
                        op_index,
                    );
                }
                Operation::EstablishActivationClaim { result, .. }
                | Operation::EstablishNativeCodeLayout { result, .. }
                | Operation::EstablishPrimitiveLocal { result, .. }
                | Operation::EstablishZeroedStructural { result, .. }
                | Operation::EstablishStructuralLocal { result, .. } => {
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        result.place,
                        op_index,
                    );
                }
                Operation::EstablishStructuralArray {
                    result, elements, ..
                } => {
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        result.place,
                        op_index,
                    );
                    for arg in elements {
                        intern_and_touch(
                            &mut slot_by_id,
                            &mut last_touched_op,
                            &mut touch_pairs,
                            arg.place,
                            op_index,
                        );
                    }
                }
                Operation::EstablishByteSequenceConcatenation {
                    result,
                    left,
                    right,
                    ..
                } => {
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        result.place,
                        op_index,
                    );
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        left.source(),
                        op_index,
                    );
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        right.source(),
                        op_index,
                    );
                }
                Operation::EstablishByteSequenceLiteral { place, .. }
                | Operation::EstablishTrivialAffineLocal { place, .. } => {
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        place.id,
                        op_index,
                    );
                }
                Operation::EstablishRecord { result, fields, .. }
                | Operation::EstablishCase { result, fields, .. } => {
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        result.place,
                        op_index,
                    );
                    for field in fields {
                        if let terminal_psi::RecordFieldValue::Structural(arg) = &field.value {
                            intern_and_touch(
                                &mut slot_by_id,
                                &mut last_touched_op,
                                &mut touch_pairs,
                                arg.place,
                                op_index,
                            );
                        }
                    }
                }
                Operation::ReleaseActivationClaim { source, .. }
                | Operation::GlobalDescriptorTable { source, .. }
                | Operation::FxState { source, .. }
                | Operation::PrivilegeExit {
                    restored_registers: Some(source),
                    ..
                }
                | Operation::ByteSequenceWrite {
                    destination: source,
                    ..
                }
                | Operation::ElementViewWrite {
                    destination: source,
                    ..
                }
                | Operation::DecomposeStructuralValue {
                    subject: source, ..
                } => {
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        source.place,
                        op_index,
                    );
                }
                Operation::SplitActivationClaim { result, source, .. }
                | Operation::MoveStructuralValue { result, source, .. }
                | Operation::EstablishAccessReference { result, source, .. }
                | Operation::UpgradeMutability { result, source, .. } => {
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        result.place,
                        op_index,
                    );
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        source.place,
                        op_index,
                    );
                }
                Operation::MergeActivationClaim {
                    result,
                    lower,
                    upper,
                    ..
                } => {
                    for place in [result.place, lower.place, upper.place] {
                        intern_and_touch(
                            &mut slot_by_id,
                            &mut last_touched_op,
                            &mut touch_pairs,
                            place,
                            op_index,
                        );
                    }
                }
                Operation::BorrowAt { result, .. } => {
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        result.place,
                        op_index,
                    );
                }
                Operation::ActivateTaskRegister {
                    gdt,
                    task_state,
                    scratch,
                    ..
                } => {
                    for place in [gdt.place, task_state.place, scratch.place] {
                        intern_and_touch(
                            &mut slot_by_id,
                            &mut last_touched_op,
                            &mut touch_pairs,
                            place,
                            op_index,
                        );
                    }
                }
                Operation::ReloadSegmentDescriptors { gdt, scratch, .. } => {
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        gdt.place,
                        op_index,
                    );
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        scratch.place,
                        op_index,
                    );
                }
                Operation::PrimitiveLocalStore { destination, .. }
                | Operation::StructuralByteSequenceFieldByteStore { destination, .. } => {
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        *destination,
                        op_index,
                    );
                }
                Operation::ByteSequenceStore {
                    destination,
                    source,
                    ..
                }
                | Operation::StructuralByteSequenceFieldStore {
                    destination,
                    source,
                    ..
                }
                | Operation::StructuralByteViewFieldStore {
                    destination,
                    source,
                    ..
                } => {
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        *destination,
                        op_index,
                    );
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        *source,
                        op_index,
                    );
                }
                Operation::WriteOnlyPrimitiveStore { destination, .. }
                | Operation::StructuralScalarFieldStore { destination, .. } => {
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        destination.place(),
                        op_index,
                    );
                }
                Operation::MoveStructuralField { result, source, .. } => {
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        result.place,
                        op_index,
                    );
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        source.place(),
                        op_index,
                    );
                }
                Operation::StoreStructuralField {
                    disposition,
                    destination,
                    path,
                    field,
                    value,
                    ..
                } => {
                    let dst_slot = intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        destination.place(),
                        op_index,
                    );
                    let val_slot = intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        value.place,
                        op_index,
                    );
                    if matches!(
                        disposition,
                        terminal_psi::StructuralStoreDisposition::Vacant
                    ) && field.is_none()
                        && path.is_empty()
                        && value.path.is_empty()
                        && value.access == StructuralAccess::Owned
                    {
                        alias_edges.push((val_slot, dst_slot));
                    }
                }
                Operation::TransformContent {
                    result,
                    source,
                    parents,
                    ..
                } => {
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        result.place,
                        op_index,
                    );
                    intern_and_touch(
                        &mut slot_by_id,
                        &mut last_touched_op,
                        &mut touch_pairs,
                        source.place,
                        op_index,
                    );
                    for parent in parents {
                        intern_and_touch(
                            &mut slot_by_id,
                            &mut last_touched_op,
                            &mut touch_pairs,
                            parent.place,
                            op_index,
                        );
                    }
                }
                Operation::AtomicEvent { event, .. } => {
                    if let Some(place) = event.place() {
                        intern_and_touch(
                            &mut slot_by_id,
                            &mut last_touched_op,
                            &mut touch_pairs,
                            place,
                            op_index,
                        );
                    }
                    if let abstract_operations::AbstractAtomicEvent::CompareExchangeOnce {
                        outcome,
                        ..
                    } = event
                    {
                        intern_and_touch(
                            &mut slot_by_id,
                            &mut last_touched_op,
                            &mut touch_pairs,
                            outcome.place,
                            op_index,
                        );
                    }
                }
                Operation::MachineAddress { .. }
                | Operation::ReadSegmentSelector { .. }
                | Operation::ReadTaskRegister { .. }
                | Operation::SelectMachine { .. }
                | Operation::PortWrite { .. }
                | Operation::RegisterAccess { .. }
                | Operation::Call { .. }
                | Operation::IeeeFloatConstant { .. }
                | Operation::FloatResultPolicy { .. }
                | Operation::NearestIeeeFloatFusedMultiplyAdd { .. }
                | Operation::IeeeFloatCompare { .. }
                | Operation::BooleanConstant { .. }
                | Operation::BooleanNot { .. }
                | Operation::BooleanEqual { .. }
                | Operation::IntegerEqual { .. }
                | Operation::IntegerLessThan { .. }
                | Operation::IntegerLessOrEqual { .. }
                | Operation::IntegerBitwiseNot { .. }
                | Operation::IntegerBitOp { .. }
                | Operation::IntegerWiden { .. }
                | Operation::IntegerExactCast { .. }
                | Operation::ScalarRepresentationView { .. }
                | Operation::IntegerBitwiseAnd { .. }
                | Operation::IntegerBitwiseOr { .. }
                | Operation::IntegerBitwiseXor { .. }
                | Operation::IntegerShift { .. }
                | Operation::IntegerArithmetic { .. }
                | Operation::TrappingInteger { .. }
                | Operation::Crash { .. }
                | Operation::PrivilegeExit {
                    restored_registers: None,
                    ..
                } => {}
            }
        }

        let slot_count = last_touched_op.len();
        let (slot_op_offsets, slot_op_indices) = build_u32_csr(slot_count, &touch_pairs);
        let (alias_edge_offsets, alias_edge_targets) = build_u32_csr(slot_count, &alias_edges);
        let op_count = operations.len();
        Self {
            plan,
            function,
            escape_facts,
            operations,
            slot_by_id,
            slot_op_offsets,
            slot_op_indices,
            alias_edge_offsets,
            alias_edge_targets,
            query_generation: 0,
            slot_alias_gen: vec![0; slot_count],
            op_touched_gen: vec![0; op_count],
            bfs_queue: VecDeque::new(),
            touched_ops: Vec::new(),
        }
    }

    fn is_read_only(&mut self, owner_operation: OperationId, root_place: PlaceId) -> bool {
        if self.function.arrival_parameter(root_place).is_some() {
            return false;
        }
        let Some(&root_slot) = self.slot_by_id.get(&root_place) else {
            return true;
        };
        if self.query_generation == u32::MAX {
            self.slot_alias_gen.fill(0);
            self.op_touched_gen.fill(0);
            self.query_generation = 0;
        }
        self.query_generation += 1;
        let active_generation = self.query_generation;

        self.bfs_queue.clear();
        self.touched_ops.clear();
        self.slot_alias_gen[root_slot as usize] = active_generation;
        self.bfs_queue.push_back(root_slot);

        while let Some(slot_u32) = self.bfs_queue.pop_front() {
            let slot = slot_u32 as usize;
            let op_start = self.slot_op_offsets[slot] as usize;
            let op_end = self.slot_op_offsets[slot + 1] as usize;
            for &op_index_u32 in &self.slot_op_indices[op_start..op_end] {
                let op_index = op_index_u32 as usize;
                if self.op_touched_gen[op_index] != active_generation {
                    self.op_touched_gen[op_index] = active_generation;
                    self.touched_ops.push(op_index_u32);
                }
            }
            let edge_start = self.alias_edge_offsets[slot] as usize;
            let edge_end = self.alias_edge_offsets[slot + 1] as usize;
            for &target_slot_u32 in &self.alias_edge_targets[edge_start..edge_end] {
                let target_slot = target_slot_u32 as usize;
                if self.slot_alias_gen[target_slot] != active_generation {
                    self.slot_alias_gen[target_slot] = active_generation;
                    self.bfs_queue.push_back(target_slot_u32);
                }
            }
        }

        let is_alias = |place: &PlaceId| -> bool {
            self.slot_by_id
                .get(place)
                .is_some_and(|&slot| self.slot_alias_gen[slot as usize] == active_generation)
        };
        let check_shared = |arg: &terminal_psi::StructuralArgument| {
            !is_alias(&arg.place) || arg.access == StructuralAccess::SharedBorrow
        };
        let check_cleanup = |actions: &[CleanupAction]| {
            actions.iter().all(|action| match action {
                CleanupAction::DiscardRoot(_) | CleanupAction::RetireHome(_) => true,
                CleanupAction::DiscardResidual(discard) => !is_alias(&discard.place),
                CleanupAction::InvokeOwned(cleanup) => !is_alias(&cleanup.subject.place),
            })
        };
        let check_binding = |binding: &abstract_operations::AbstractStructuralBinding| {
            if !is_alias(&binding.argument.place) {
                return !is_alias(&binding.parameter);
            }
            if binding.argument.access != StructuralAccess::SharedBorrow {
                return false;
            }
            let Some(param) = self.function.arrival_parameter(binding.parameter) else {
                return false;
            };
            param.access == StructuralAccess::SharedBorrow
                && is_shared_borrow_type(self.plan, param.structural_type)
        };

        for &op_index_u32 in &self.touched_ops {
            let operation = self.operations[op_index_u32 as usize];
            match operation {
                Operation::EstablishScalarArray {
                    psi_operation,
                    result,
                    ..
                } => {
                    if *psi_operation != owner_operation && is_alias(&result.place) {
                        return false;
                    }
                }
                Operation::PrimitiveScalarRead { .. }
                | Operation::StructuralCaseMembership { .. }
                | Operation::StructuralScalarFieldRead { .. }
                | Operation::StructuralByteSequenceFieldLength { .. }
                | Operation::StructuralByteSequenceFieldRead { .. }
                | Operation::ReleaseReference { .. }
                | Operation::EliminateEmpty { .. }
                | Operation::StructuralCase { .. } => {}
                Operation::ObserveStorageLocation { source, .. } => {
                    if is_alias(source) {
                        return false;
                    }
                }
                Operation::IntegerConstant { observed, .. } => {
                    if let Some(arg) = observed
                        && !check_shared(arg)
                    {
                        return false;
                    }
                }
                Operation::ByteSequenceRead { source, .. }
                | Operation::ByteSequenceLength { source, .. }
                | Operation::ElementViewRead { source, .. }
                | Operation::ElementViewLength { source, .. }
                | Operation::PackedIntegerUnary { source, .. }
                | Operation::PackedFloatUnary { source, .. } => {
                    if !check_shared(source) {
                        return false;
                    }
                }
                Operation::ByteSequencePredicate { operand, .. } => {
                    if !check_shared(operand.argument()) {
                        return false;
                    }
                }
                Operation::ByteSequenceEqual { left, right, .. } => {
                    if !check_shared(left.argument()) || !check_shared(right.argument()) {
                        return false;
                    }
                }
                Operation::PackedIntegerBinary { left, right, .. }
                | Operation::PackedFloatBinary { left, right, .. } => {
                    if !check_shared(left) || !check_shared(right) {
                        return false;
                    }
                }
                Operation::PackedIntegerTernary { a, b, c, .. }
                | Operation::PackedFloatTernary { a, b, c, .. } => {
                    if !check_shared(a) || !check_shared(b) || !check_shared(c) {
                        return false;
                    }
                }
                Operation::EstablishReference { result, source, .. }
                | Operation::ByteSequenceSubslice { result, source, .. }
                | Operation::ElementViewSubslice { result, source, .. }
                | Operation::ElementViewFixedArray { result, source, .. } => {
                    if is_alias(&source.place) {
                        if source.access != StructuralAccess::SharedBorrow
                            || !is_shared_borrow_type(self.plan, result.structural_type)
                        {
                            return false;
                        }
                    } else if is_alias(&result.place) {
                        return false;
                    }
                }
                Operation::EstablishElementView {
                    result,
                    destination,
                    source,
                    ..
                } => {
                    if is_alias(&source.place) {
                        if source.access != StructuralAccess::SharedBorrow
                            || !is_shared_borrow_type(self.plan, result.structural_type)
                            || (destination != &result.place && is_alias(destination))
                        {
                            return false;
                        }
                    } else if is_alias(&result.place) || is_alias(destination) {
                        return false;
                    }
                }
                Operation::StructuralLeafCopy { result, .. } => {
                    if is_alias(&result.place) {
                        return false;
                    }
                }
                Operation::CallStructural {
                    callee,
                    structural_arguments,
                    result,
                    ..
                } => {
                    let callee_escapes = match callee {
                        target_vocabulary::NativeCallTarget::Machine(target) => {
                            self.escape_facts.escaping_machines.contains(target)
                        }
                        target_vocabulary::NativeCallTarget::Callable { .. } => true,
                    };
                    if !structural_arguments
                        .iter()
                        .all(|arg| check_shared(arg) && !(callee_escapes && is_alias(&arg.place)))
                    {
                        return false;
                    }
                    if let abstract_operations::AbstractStructuralCallResult::Structural {
                        result,
                        ..
                    } = result
                        && is_alias(&result.place)
                    {
                        return false;
                    }
                }
                Operation::BoundaryCall {
                    structural_arguments,
                    result,
                    ..
                } => {
                    if !structural_arguments
                        .iter()
                        .all(|arg| check_shared(arg) && !is_alias(&arg.place))
                    {
                        return false;
                    }
                    if let abstract_operations::AbstractBoundaryResult::Structural(result) = result
                        && is_alias(&result.place)
                    {
                        return false;
                    }
                }
                Operation::InvokeNoNormal {
                    callee,
                    structural_arguments,
                    ..
                } => {
                    let callee_escapes = self.escape_facts.escaping_machines.contains(callee);
                    if !structural_arguments
                        .iter()
                        .all(|arg| check_shared(arg) && !(callee_escapes && is_alias(&arg.place)))
                    {
                        return false;
                    }
                }
                Operation::ExternalCompletion {
                    structural_arguments,
                    ..
                } => {
                    if !structural_arguments
                        .iter()
                        .all(|arg| check_shared(arg) && !is_alias(&arg.place))
                    {
                        return false;
                    }
                }
                Operation::Jump {
                    structural_bindings,
                    cleanup_actions,
                    ..
                } => {
                    if !check_cleanup(cleanup_actions) {
                        return false;
                    }
                    for binding in structural_bindings {
                        if !check_binding(binding) {
                            return false;
                        }
                    }
                }
                Operation::Conditional {
                    when_true,
                    when_false,
                    ..
                } => {
                    for successor in [when_true, when_false] {
                        if !check_cleanup(&successor.cleanup_actions) {
                            return false;
                        }
                        for binding in &successor.structural_bindings {
                            if !check_binding(binding) {
                                return false;
                            }
                        }
                    }
                }
                Operation::Return {
                    cleanup_actions, ..
                }
                | Operation::ReturnUnit {
                    cleanup_actions, ..
                } => {
                    if !check_cleanup(cleanup_actions) {
                        return false;
                    }
                }
                Operation::ReturnStructural {
                    source,
                    trivial_affine_locals,
                    cleanup_actions,
                    ..
                } => {
                    let returns_shared_borrow =
                        self.function.result.structural().is_some_and(|res| {
                            is_shared_borrow_type(self.plan, res.structural_type)
                        });
                    if (is_alias(source)
                        && returns_shared_borrow
                        && self
                            .escape_facts
                            .returned_borrow_escapes
                            .contains(&self.function.machine))
                        || trivial_affine_locals
                            .iter()
                            .any(|(_, place, _)| is_alias(&place.id))
                        || !check_cleanup(cleanup_actions)
                    {
                        return false;
                    }
                }
                Operation::EstablishActivationClaim { result, .. }
                | Operation::EstablishNativeCodeLayout { result, .. }
                | Operation::EstablishPrimitiveLocal { result, .. }
                | Operation::EstablishStructuralLocal { result, .. } => {
                    if is_alias(&result.place) {
                        return false;
                    }
                }
                Operation::EstablishZeroedStructural {
                    psi_operation,
                    result,
                    ..
                } => {
                    if *psi_operation != owner_operation && is_alias(&result.place) {
                        return false;
                    }
                }
                Operation::EstablishStructuralArray {
                    psi_operation,
                    result,
                    elements,
                    ..
                } => {
                    if *psi_operation != owner_operation
                        && (is_alias(&result.place)
                            || elements.iter().any(|arg| {
                                is_alias(&arg.place)
                                    && arg.access == StructuralAccess::MutableBorrow
                            }))
                    {
                        return false;
                    }
                }
                Operation::EstablishByteSequenceConcatenation {
                    result,
                    left,
                    right,
                    ..
                } => {
                    if is_alias(&result.place)
                        || is_alias(&left.source())
                        || is_alias(&right.source())
                    {
                        return false;
                    }
                }
                Operation::EstablishByteSequenceLiteral { place, .. }
                | Operation::EstablishTrivialAffineLocal { place, .. } => {
                    if is_alias(&place.id) {
                        return false;
                    }
                }
                Operation::EstablishRecord {
                    psi_operation,
                    result,
                    fields,
                    ..
                } => {
                    if *psi_operation != owner_operation
                        && (is_alias(&result.place)
                            || fields.iter().any(|field| match &field.value {
                                terminal_psi::RecordFieldValue::Structural(arg) => {
                                    is_alias(&arg.place)
                                        && arg.access == StructuralAccess::MutableBorrow
                                }
                                terminal_psi::RecordFieldValue::Uninitialized
                                | terminal_psi::RecordFieldValue::Scalar { .. }
                                | terminal_psi::RecordFieldValue::PendingScalar { .. } => false,
                            }))
                    {
                        return false;
                    }
                }
                Operation::EstablishCase { result, fields, .. } => {
                    if is_alias(&result.place)
                        || fields.iter().any(|field| match &field.value {
                            terminal_psi::RecordFieldValue::Structural(arg) => is_alias(&arg.place),
                            terminal_psi::RecordFieldValue::Uninitialized
                            | terminal_psi::RecordFieldValue::Scalar { .. }
                            | terminal_psi::RecordFieldValue::PendingScalar { .. } => false,
                        })
                    {
                        return false;
                    }
                }
                Operation::ReleaseActivationClaim { source, .. }
                | Operation::GlobalDescriptorTable { source, .. }
                | Operation::FxState { source, .. }
                | Operation::PrivilegeExit {
                    restored_registers: Some(source),
                    ..
                }
                | Operation::ByteSequenceWrite {
                    destination: source,
                    ..
                }
                | Operation::ElementViewWrite {
                    destination: source,
                    ..
                }
                | Operation::DecomposeStructuralValue {
                    subject: source, ..
                } => {
                    if is_alias(&source.place) {
                        return false;
                    }
                }
                Operation::SplitActivationClaim { result, source, .. }
                | Operation::MoveStructuralValue { result, source, .. }
                | Operation::EstablishAccessReference { result, source, .. }
                | Operation::UpgradeMutability { result, source, .. } => {
                    if is_alias(&result.place) || is_alias(&source.place) {
                        return false;
                    }
                }
                Operation::MergeActivationClaim {
                    result,
                    lower,
                    upper,
                    ..
                } => {
                    if is_alias(&result.place) || is_alias(&lower.place) || is_alias(&upper.place) {
                        return false;
                    }
                }
                Operation::BorrowAt { result, .. } => {
                    if is_alias(&result.place) {
                        return false;
                    }
                }
                Operation::ActivateTaskRegister {
                    gdt,
                    task_state,
                    scratch,
                    ..
                } => {
                    if is_alias(&gdt.place)
                        || is_alias(&task_state.place)
                        || is_alias(&scratch.place)
                    {
                        return false;
                    }
                }
                Operation::ReloadSegmentDescriptors { gdt, scratch, .. } => {
                    if is_alias(&gdt.place) || is_alias(&scratch.place) {
                        return false;
                    }
                }
                Operation::PrimitiveLocalStore { destination, .. }
                | Operation::StructuralByteSequenceFieldByteStore { destination, .. } => {
                    if is_alias(destination) {
                        return false;
                    }
                }
                Operation::ByteSequenceStore {
                    destination,
                    source,
                    ..
                }
                | Operation::StructuralByteSequenceFieldStore {
                    destination,
                    source,
                    ..
                }
                | Operation::StructuralByteViewFieldStore {
                    destination,
                    source,
                    ..
                } => {
                    if is_alias(destination) || is_alias(source) {
                        return false;
                    }
                }
                Operation::WriteOnlyPrimitiveStore { destination, .. }
                | Operation::StructuralScalarFieldStore { destination, .. } => {
                    if is_alias(&destination.place()) {
                        return false;
                    }
                }
                Operation::MoveStructuralField { result, source, .. } => {
                    if is_alias(&result.place) || is_alias(&source.place()) {
                        return false;
                    }
                }
                Operation::StoreStructuralField {
                    disposition: terminal_psi::StructuralStoreDisposition::Vacant,
                    path,
                    field: None,
                    value,
                    ..
                } if path.is_empty()
                    && value.path.is_empty()
                    && value.access == StructuralAccess::Owned
                    && is_alias(&value.place) => {}
                Operation::StoreStructuralField {
                    destination, value, ..
                } => {
                    if is_alias(&destination.place())
                        || (is_alias(&value.place)
                            && value.access == StructuralAccess::MutableBorrow)
                    {
                        return false;
                    }
                }
                Operation::TransformContent {
                    result,
                    source,
                    parents,
                    ..
                } => {
                    if is_alias(&result.place)
                        || is_alias(&source.place)
                        || parents.iter().any(|parent| is_alias(&parent.place))
                    {
                        return false;
                    }
                }
                Operation::AtomicEvent { event, .. } => {
                    if let Some(place) = event.place()
                        && is_alias(&place)
                    {
                        return false;
                    }
                    if let abstract_operations::AbstractAtomicEvent::CompareExchangeOnce {
                        outcome,
                        ..
                    } = event
                        && is_alias(&outcome.place)
                    {
                        return false;
                    }
                }
                Operation::MachineAddress { .. }
                | Operation::ReadSegmentSelector { .. }
                | Operation::ReadTaskRegister { .. }
                | Operation::SelectMachine { .. }
                | Operation::PortWrite { .. }
                | Operation::RegisterAccess { .. }
                | Operation::Call { .. }
                | Operation::IeeeFloatConstant { .. }
                | Operation::FloatResultPolicy { .. }
                | Operation::NearestIeeeFloatFusedMultiplyAdd { .. }
                | Operation::IeeeFloatCompare { .. }
                | Operation::BooleanConstant { .. }
                | Operation::BooleanNot { .. }
                | Operation::BooleanEqual { .. }
                | Operation::IntegerEqual { .. }
                | Operation::IntegerLessThan { .. }
                | Operation::IntegerLessOrEqual { .. }
                | Operation::IntegerBitwiseNot { .. }
                | Operation::IntegerBitOp { .. }
                | Operation::IntegerWiden { .. }
                | Operation::IntegerExactCast { .. }
                | Operation::ScalarRepresentationView { .. }
                | Operation::IntegerBitwiseAnd { .. }
                | Operation::IntegerBitwiseOr { .. }
                | Operation::IntegerBitwiseXor { .. }
                | Operation::IntegerShift { .. }
                | Operation::IntegerArithmetic { .. }
                | Operation::TrappingInteger { .. }
                | Operation::Crash { .. }
                | Operation::PrivilegeExit {
                    restored_registers: None,
                    ..
                } => {}
            }
        }
        true
    }
}

fn build_u32_csr(node_count: usize, edges: &[(u32, u32)]) -> (Vec<u32>, Vec<u32>) {
    let mut counts = vec![0u32; node_count];
    for &(from, _) in edges {
        counts[from as usize] += 1;
    }
    let mut offsets = Vec::with_capacity(node_count + 1);
    let mut running = 0u32;
    offsets.push(0u32);
    for slot in &mut counts {
        let count = *slot;
        *slot = running;
        running += count;
        offsets.push(running);
    }
    let mut targets = vec![0u32; edges.len()];
    for &(from, to) in edges {
        let idx = from as usize;
        let write_pos = counts[idx] as usize;
        targets[write_pos] = to;
        counts[idx] = (write_pos + 1) as u32;
    }
    (offsets, targets)
}

#[cfg(test)]
mod tests {
    use super::*;
    use abstract_operations::{AbstractBlock, AbstractFunction, AbstractFunctionResult};
    use semantic_vocabulary::{BlockId, EdgeId, MachineId, OperationId, ValueId};

    fn source() -> AbstractOperationPlan {
        let machine = MachineId::new(1).unwrap();
        AbstractOperationPlan {
            psi: terminal_psi::TerminalPsiIdentity {
                vocabulary_marker: terminal_psi::VocabularyMarker::CURRENT,
                program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([1; 32]),
            },
            entry: machine,
            structural_types: Vec::new().into(),
            boundary_machines: Vec::new(),
            provider_candidates: Vec::new(),
            callables: Default::default(),
            identities: terminal_psi::TerminalIdentityTableBuilder::default().build(),
            proved_value_ranges: Default::default(),
            functions: vec![AbstractFunction {
                machine,
                attachment: None,
                entry: BlockId::new(1).unwrap(),
                parameters: Vec::new(),
                structural_parameters: Vec::new(),
                result: AbstractFunctionResult::Unit,
                entry_claims: Vec::new(),
                block_entry_claims: Vec::new(),
                published_service_ceiling: Vec::new(),
                blocks: vec![AbstractBlock {
                    block: BlockId::new(1).unwrap(),
                    parameters: Vec::new(),
                    structural_parameters: Vec::new(),
                    operations: vec![
                        Operation::BooleanConstant {
                            result_type: semantic_vocabulary::ScalarType::Boolean,
                            psi_operation: OperationId::new(1).unwrap(),
                            result: ValueId::new(1).unwrap(),
                            value: true,
                        },
                        Operation::ReturnUnit {
                            psi_edge: EdgeId::new(1).unwrap(),
                            cleanup_actions: Vec::new(),
                        },
                    ],
                }],
                place_facts: Vec::new(),
                inlined_origins: Default::default(),
            }],
        }
    }

    #[test]
    fn resealed_boundary_ownership_must_match_the_source() {
        let source = source();
        let original = capture_source_publication(&source).unwrap();
        let forged = NativePublicationFacts::seal_with_boundary_owners(
            original.functions().to_vec(),
            original.code_catalogs().clone(),
            vec![source.entry],
        )
        .unwrap();
        assert_eq!(
            verify_source_publication(&source, &forged),
            Err("publication boundary ownership differs from its source")
        );
    }

    #[test]
    fn a_resealed_call_at_a_noncall_operation_is_not_a_source_invocation() {
        let source = source();
        let original = capture_source_publication(&source).unwrap();
        verify_source_publication(&source, &original).unwrap();
        let mut functions = original.functions().to_vec();
        functions[0].call_targets.push((
            OperationId::new(1).unwrap(),
            target_vocabulary::NativeCallTarget::Machine(source.entry),
        ));
        let forged =
            NativePublicationFacts::seal(functions, original.code_catalogs().clone()).unwrap();
        assert_ne!(forged.identity_bytes(), original.identity_bytes());
        assert_eq!(
            verify_source_publication(&source, &forged),
            Err("publication adds or drops a source call occurrence")
        );
    }

    #[test]
    fn resealed_callable_catalogs_still_need_original_correspondence() {
        let mut source = source();
        source
            .callables
            .machine_envelopes
            .push(Some(terminal_psi::TerminalMachineEnvelope {
                machine: source.entry,
                envelope: terminal_psi::TerminalCallableEnvelope {
                    service_reach: Vec::new(),
                    invocations: Vec::new(),
                    suspends: false,
                    blocks: false,
                    termination: terminal_psi::TerminalCallableTermination::NotGuaranteed,
                },
            }));
        let original = capture_source_publication(&source).unwrap();
        verify_source_publication(&source, &original).unwrap();
        let mut changed_catalog = source.callables.clone();
        changed_catalog.machine_envelopes[0]
            .as_mut()
            .unwrap()
            .envelope
            .blocks = true;
        let changed = NativePublicationFacts::seal(
            original.functions().to_vec(),
            target_vocabulary::NativeCodeCatalogs::seal(changed_catalog).unwrap(),
        )
        .unwrap();
        assert_ne!(original.identity_bytes(), changed.identity_bytes());
        assert_eq!(
            verify_source_publication(&source, &changed),
            Err("publication code catalogs differ from their source")
        );
        let missing =
            NativePublicationFacts::seal(original.functions().to_vec(), Default::default())
                .unwrap();
        assert_eq!(
            verify_source_publication(&source, &missing),
            Err("publication code catalogs differ from their source")
        );
    }

    #[test]
    fn resealed_source_ordinals_still_need_exact_original_correspondence() {
        let source = source();
        let facts = capture_source_publication(&source).unwrap();
        verify_source_publication(&source, &facts).unwrap();
        let mut changed = facts.functions().to_vec();
        changed[0].sites[1].1 = 0;
        let changed = NativePublicationFacts::seal(changed, facts.code_catalogs().clone()).unwrap();
        assert_ne!(facts.identity_bytes(), changed.identity_bytes());
        assert_eq!(
            verify_source_publication(&source, &changed),
            Err("publication edge site differs from its source ordinal")
        );
        let mut missing = facts.functions().to_vec();
        missing[0].sites.pop();
        let missing = NativePublicationFacts::seal(missing, facts.code_catalogs().clone()).unwrap();
        assert_eq!(
            verify_source_publication(&source, &missing),
            Err("publication edge site differs from its source ordinal")
        );
        let mut extra = facts.functions().to_vec();
        extra[0].sites.insert(
            1,
            (PsiProvenance::Operation(OperationId::new(2).unwrap()), 1),
        );
        let extra = NativePublicationFacts::seal(extra, facts.code_catalogs().clone()).unwrap();
        assert_eq!(
            verify_source_publication(&source, &extra),
            Err("publication adds or drops a source site or literal")
        );
    }

    #[test]
    fn resealed_quoted_bytes_and_missing_literals_still_need_the_original_source() {
        let mut source = source();
        let mut names = terminal_psi::TerminalIdentityTableBuilder::default();
        let structural_type = semantic_vocabulary::StructuralTypeId::new(1).unwrap();
        let view = terminal_psi::StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id: structural_type,
            identity: names.intern("quoted bytes"),
            owns_linear_claim: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: terminal_psi::StructuralTypeShape::ByteSequence(
                terminal_psi::ByteSequenceCarrier::BorrowedView { access: None },
            ),
            scalar_restriction: None,
            requires: Vec::new(),
        };
        source.identities = names.build();
        source.structural_types = vec![view.clone()].into();
        let operation = OperationId::new(2).unwrap();
        source.functions[0].blocks[0].operations.insert(
            1,
            Operation::EstablishByteSequenceLiteral {
                psi_operation: operation,
                place: terminal_psi::StructuralPlaceDeclaration {
                    id: semantic_vocabulary::PlaceId::new(1).unwrap(),
                    kind: semantic_vocabulary::StructuralPlaceKind::ByteSequenceLiteral {
                        declaration_ordinal: 0,
                        structural_type,
                    },
                },
                structural_type: view,
                bytes: b"quoted\0octets".to_vec(),
                qualifications: Vec::new(),
            },
        );
        let facts = capture_source_publication(&source).unwrap();
        verify_source_publication(&source, &facts).unwrap();
        assert_eq!(
            facts.functions()[0]
                .byte_literal(operation)
                .unwrap()
                .bytes
                .as_ref(),
            b"quoted\0octets"
        );
        let mut changed = facts.functions().to_vec();
        changed[0].byte_literals[0].bytes = Arc::from(b"other".as_slice());
        let changed = NativePublicationFacts::seal(changed, facts.code_catalogs().clone()).unwrap();
        assert_eq!(
            verify_source_publication(&source, &changed),
            Err("publication literal differs from its source place or bytes")
        );
        let mut missing = facts.functions().to_vec();
        missing[0].byte_literals.clear();
        let missing = NativePublicationFacts::seal(missing, facts.code_catalogs().clone()).unwrap();
        assert_eq!(
            verify_source_publication(&source, &missing),
            Err("publication literal is missing from its source occurrence")
        );
    }

    fn scalar_array_plan(mutable: bool) -> (AbstractOperationPlan, OperationId) {
        let mut source = source();
        let mut names = terminal_psi::TerminalIdentityTableBuilder::default();
        let u32_ty = semantic_vocabulary::StructuralTypeId::new(1).unwrap();
        let array_ty = semantic_vocabulary::StructuralTypeId::new(2).unwrap();
        let ref_ty = semantic_vocabulary::StructuralTypeId::new(3).unwrap();
        let scalar_decl = terminal_psi::StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id: u32_ty,
            identity: names.intern("u32"),
            owns_linear_claim: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::PrimitiveScalar(semantic_vocabulary::ScalarType::Integer(
                semantic_vocabulary::IntegerType::new(
                    semantic_vocabulary::IntegerSign::Unsigned,
                    32,
                )
                .unwrap(),
            )),
            scalar_restriction: None,
            requires: Vec::new(),
        };
        let array_decl = terminal_psi::StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id: array_ty,
            identity: names.intern("[u32; 2]"),
            owns_linear_claim: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::FixedArray {
                element: u32_ty,
                length: terminal_psi::ArrayExtent::Literal(2),
            },
            scalar_restriction: None,
            requires: Vec::new(),
        };
        let access = if mutable {
            StructuralAccess::MutableBorrow
        } else {
            StructuralAccess::SharedBorrow
        };
        let ref_decl = terminal_psi::StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id: ref_ty,
            identity: names.intern("@[u32; 2]"),
            owns_linear_claim: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::Reference {
                referent: array_ty,
                access,
            },
            scalar_restriction: None,
            requires: Vec::new(),
        };
        source.identities = names.build();
        source.structural_types = vec![scalar_decl, array_decl, ref_decl].into();
        let u32_scalar = semantic_vocabulary::ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 32)
                .unwrap(),
        );
        let v0 = ValueId::new(2).unwrap();
        let v1 = ValueId::new(3).unwrap();
        let arr_place = PlaceId::new(1).unwrap();
        let ref_place = PlaceId::new(2).unwrap();
        let arr_op = OperationId::new(4).unwrap();
        source.functions[0].blocks[0].operations = vec![
            Operation::IntegerConstant {
                psi_operation: OperationId::new(2).unwrap(),
                observed: None,
                result: v0,
                scalar_type: u32_scalar,
                value: IntegerValue::Unsigned(0x1122_3344),
            },
            Operation::IntegerConstant {
                psi_operation: OperationId::new(3).unwrap(),
                observed: None,
                result: v1,
                scalar_type: u32_scalar,
                value: IntegerValue::Unsigned(0x5566_7788),
            },
            Operation::EstablishScalarArray {
                psi_operation: arr_op,
                result: terminal_psi::StructuralOperationResult {
                    place: arr_place,
                    structural_type: array_ty,
                    multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                    qualifications: Vec::new(),
                    projected_qualifications: Vec::new(),
                    additional_input_qualifications: Vec::new(),
                    qualification_establishments: Vec::new(),
                    claims: Vec::new(),
                },
                elements: vec![v0, v1],
            },
            Operation::EstablishReference {
                psi_operation: OperationId::new(5).unwrap(),
                result: terminal_psi::StructuralOperationResult {
                    place: ref_place,
                    structural_type: ref_ty,
                    multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                    qualifications: Vec::new(),
                    projected_qualifications: Vec::new(),
                    additional_input_qualifications: Vec::new(),
                    qualification_establishments: Vec::new(),
                    claims: Vec::new(),
                },
                source: terminal_psi::StructuralArgument::whole(arr_place, access),
                storage: None,
            },
            Operation::ReturnUnit {
                psi_edge: EdgeId::new(1).unwrap(),
                cleanup_actions: Vec::new(),
            },
        ];
        (source, arr_op)
    }

    #[test]
    fn read_only_constant_scalar_array_joins_publication_with_alignment_and_rejects_tampering() {
        let (plan, operation) = scalar_array_plan(false);
        let facts = capture_source_publication(&plan).unwrap();
        verify_source_publication(&plan, &facts).unwrap();
        let literal = facts.functions()[0].byte_literal(operation).unwrap();
        assert_eq!(literal.alignment, 4);
        assert_eq!(
            literal.bytes.as_ref(),
            [0x44, 0x33, 0x22, 0x11, 0x88, 0x77, 0x66, 0x55]
        );
        let mut wrong_align = facts.functions().to_vec();
        wrong_align[0].byte_literals[0].alignment = 1;
        let wrong_align =
            NativePublicationFacts::seal(wrong_align, facts.code_catalogs().clone()).unwrap();
        assert_eq!(
            verify_source_publication(&plan, &wrong_align),
            Err("publication literal differs from its source place or bytes")
        );
    }

    #[test]
    fn mutably_borrowed_constant_scalar_array_stays_off_literal_pool() {
        let (plan, operation) = scalar_array_plan(true);
        let facts = capture_source_publication(&plan).unwrap();
        verify_source_publication(&plan, &facts).unwrap();
        assert!(facts.functions()[0].byte_literal(operation).is_none());
    }

    #[test]
    fn address_observed_constant_scalar_array_stays_off_literal_pool() {
        let (mut plan, operation) = scalar_array_plan(false);
        let ref_place = PlaceId::new(2).unwrap();
        let address_op = Operation::ObserveStorageLocation {
            query: terminal_psi::StorageLocationQuery::Address,
            psi_operation: OperationId::new(6).unwrap(),
            result: abstract_operations::AbstractResult {
                value: ValueId::new(4).unwrap(),
                scalar_type: semantic_vocabulary::ScalarType::Integer(
                    semantic_vocabulary::IntegerType::new(
                        semantic_vocabulary::IntegerSign::Unsigned,
                        64,
                    )
                    .unwrap(),
                ),
            },
            source: ref_place,
            path: Vec::new(),
        };
        let ops = &mut plan.functions[0].blocks[0].operations;
        let ret = ops.pop().unwrap();
        ops.push(address_op);
        ops.push(ret);
        let facts = capture_source_publication(&plan).unwrap();
        verify_source_publication(&plan, &facts).unwrap();
        assert!(facts.functions()[0].byte_literal(operation).is_none());
    }

    #[test]
    fn element_view_passed_to_non_escaping_callee_joins_literal_pool_despite_unrelated_escape() {
        let (mut plan, operation) = scalar_array_plan(false);
        let arr_place = PlaceId::new(1).unwrap();
        let view_place = PlaceId::new(3).unwrap();
        let u32_ty = StructuralTypeId::new(1).unwrap();
        let view_ty = StructuralTypeId::new(4).unwrap();
        let mut names = terminal_psi::TerminalIdentityTableBuilder::default();
        let view_ident = names.intern("@[u32]");
        let mut types = plan.structural_types.as_slice().to_vec();
        types.push(terminal_psi::StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id: view_ty,
            identity: view_ident,
            owns_linear_claim: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::ElementView {
                element: u32_ty,
                access: Some(StructuralAccess::SharedBorrow),
            },
            scalar_restriction: None,
            requires: Vec::new(),
        });
        plan.structural_types = types.into();
        let helper = MachineId::new(2).unwrap();
        let unrelated = MachineId::new(3).unwrap();
        plan.functions.push(AbstractFunction {
            machine: helper,
            attachment: None,
            entry: BlockId::new(1).unwrap(),
            parameters: Vec::new(),
            structural_parameters: Vec::new(),
            result: AbstractFunctionResult::Unit,
            entry_claims: Vec::new(),
            block_entry_claims: Vec::new(),
            published_service_ceiling: Vec::new(),
            blocks: vec![AbstractBlock {
                block: BlockId::new(1).unwrap(),
                parameters: Vec::new(),
                structural_parameters: Vec::new(),
                operations: vec![Operation::ReturnUnit {
                    psi_edge: EdgeId::new(1).unwrap(),
                    cleanup_actions: Vec::new(),
                }],
            }],
            place_facts: Vec::new(),
            inlined_origins: Default::default(),
        });
        plan.functions.push(AbstractFunction {
            machine: unrelated,
            attachment: None,
            entry: BlockId::new(1).unwrap(),
            parameters: Vec::new(),
            structural_parameters: Vec::new(),
            result: AbstractFunctionResult::Unit,
            entry_claims: Vec::new(),
            block_entry_claims: Vec::new(),
            published_service_ceiling: Vec::new(),
            blocks: vec![AbstractBlock {
                block: BlockId::new(1).unwrap(),
                parameters: Vec::new(),
                structural_parameters: Vec::new(),
                operations: vec![
                    Operation::ObserveStorageLocation {
                        query: terminal_psi::StorageLocationQuery::Address,
                        psi_operation: OperationId::new(1).unwrap(),
                        result: abstract_operations::AbstractResult {
                            value: ValueId::new(1).unwrap(),
                            scalar_type: semantic_vocabulary::ScalarType::Integer(
                                semantic_vocabulary::IntegerType::new(
                                    semantic_vocabulary::IntegerSign::Unsigned,
                                    64,
                                )
                                .unwrap(),
                            ),
                        },
                        source: PlaceId::new(1).unwrap(),
                        path: Vec::new(),
                    },
                    Operation::ReturnUnit {
                        psi_edge: EdgeId::new(1).unwrap(),
                        cleanup_actions: Vec::new(),
                    },
                ],
            }],
            place_facts: Vec::new(),
            inlined_origins: Default::default(),
        });
        let ops = &mut plan.functions[0].blocks[0].operations;
        let ret = ops.pop().unwrap();
        ops.push(Operation::EstablishElementView {
            psi_operation: OperationId::new(6).unwrap(),
            result: terminal_psi::StructuralOperationResult {
                place: view_place,
                structural_type: view_ty,
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                qualifications: Vec::new(),
                projected_qualifications: Vec::new(),
                additional_input_qualifications: Vec::new(),
                qualification_establishments: Vec::new(),
                claims: Vec::new(),
            },
            destination: view_place,
            source: terminal_psi::StructuralArgument::whole(
                arr_place,
                StructuralAccess::SharedBorrow,
            ),
            element: u32_ty,
            region: terminal_psi::ElementViewRegion::WholeCollection,
        });
        ops.push(Operation::CallStructural {
            psi_operation: OperationId::new(7).unwrap(),
            suspension_crossing: None,
            callee: target_vocabulary::NativeCallTarget::Machine(helper),
            opening: None,
            arguments: Vec::new(),
            structural_arguments: vec![terminal_psi::StructuralArgument::whole(
                view_place,
                StructuralAccess::SharedBorrow,
            )],
            claim_transfers: Vec::new(),
            result: abstract_operations::AbstractStructuralCallResult::Unit,
            requirement_obligations: Vec::new(),
            crash_continuations: Vec::new(),
        });
        ops.push(ret);
        let facts = capture_source_publication(&plan).unwrap();
        verify_source_publication(&plan, &facts).unwrap();
        assert!(facts.functions()[0].byte_literal(operation).is_some());

        // Passing the same view to an escaping callee must stay off the literal pool.
        let call_idx = plan.functions[0].blocks[0].operations.len() - 2;
        if let Operation::CallStructural { callee, .. } =
            &mut plan.functions[0].blocks[0].operations[call_idx]
        {
            *callee = target_vocabulary::NativeCallTarget::Machine(unrelated);
        }
        let facts = capture_source_publication(&plan).unwrap();
        verify_source_publication(&plan, &facts).unwrap();
        assert!(facts.functions()[0].byte_literal(operation).is_none());
    }

    #[test]
    fn constant_scalar_array_returned_by_value_joins_literal_pool() {
        let (mut plan, operation) = scalar_array_plan(false);
        let arr_place = PlaceId::new(1).unwrap();
        let array_ty = StructuralTypeId::new(2).unwrap();
        plan.functions[0].result =
            AbstractFunctionResult::Structural(terminal_psi::StructuralResultDeclaration {
                place: PlaceId::new(9).unwrap(),
                structural_type: array_ty,
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                qualifications: Vec::new(),
                projected_qualifications: Vec::new(),
                reference_sources: Vec::new(),
            });
        let ops = &mut plan.functions[0].blocks[0].operations;
        ops.pop();
        ops.push(Operation::ReturnStructural {
            psi_edge: EdgeId::new(1).unwrap(),
            source: arr_place,
            returned_claims: Vec::new(),
            trivial_affine_locals: Vec::new(),
            cleanup_actions: Vec::new(),
        });
        let facts = capture_source_publication(&plan).unwrap();
        verify_source_publication(&plan, &facts).unwrap();
        assert!(facts.functions()[0].byte_literal(operation).is_some());
    }

    #[test]
    fn read_only_constant_record_joins_literal_pool_and_mutable_record_stays_off() {
        let build_record_plan = |mutable_record: bool| {
            let (mut plan, arr_op) = scalar_array_plan(false);
            let arr_place = PlaceId::new(1).unwrap();
            let u32_ty = StructuralTypeId::new(1).unwrap();
            let array_ty = StructuralTypeId::new(2).unwrap();
            let record_ty = StructuralTypeId::new(4).unwrap();
            let rec_ref_ty = StructuralTypeId::new(5).unwrap();
            let u32_scalar = semantic_vocabulary::ScalarType::Integer(
                semantic_vocabulary::IntegerType::new(
                    semantic_vocabulary::IntegerSign::Unsigned,
                    32,
                )
                .unwrap(),
            );
            let field_arr = semantic_vocabulary::StructuralFieldId::new(1).unwrap();
            let field_tag = semantic_vocabulary::StructuralFieldId::new(2).unwrap();
            let mut names = terminal_psi::TerminalIdentityTableBuilder::default();
            let _ = names.intern("u32");
            let _ = names.intern("[u32; 2]");
            let _ = names.intern("@[u32; 2]");
            let rec_ident = names.intern("ConstPair");
            let rec_ref_ident = names.intern("@ConstPair");
            let f_arr_ident = names.intern("lanes");
            let f_tag_ident = names.intern("tag");
            plan.identities = names.build();

            let mut types = plan.structural_types.to_vec();
            types.push(terminal_psi::StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                quotient_carrier: None,
                id: record_ty,
                identity: rec_ident,
                owns_linear_claim: false,
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::Record {
                    fields: vec![
                        terminal_psi::StructuralFieldDeclaration {
                            declaration_identity: Default::default(),
                            id: field_arr,
                            identity: f_arr_ident,
                            relevance: language_core::BindingRelevance::Relevant,
                            field_type: terminal_psi::StructuralFieldType::Structural(array_ty),
                            inline_carrier: None,
                            storage: None,
                        },
                        terminal_psi::StructuralFieldDeclaration {
                            declaration_identity: Default::default(),
                            id: field_tag,
                            identity: f_tag_ident,
                            relevance: language_core::BindingRelevance::Relevant,
                            field_type: terminal_psi::StructuralFieldType::Scalar(u32_scalar),
                            inline_carrier: None,
                            storage: None,
                        },
                    ],
                    storage: terminal_psi::StructuralRecordStorage::Packed,
                },
                scalar_restriction: None,
                requires: Vec::new(),
            });
            types.push(terminal_psi::StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                quotient_carrier: None,
                id: rec_ref_ty,
                identity: rec_ref_ident,
                owns_linear_claim: false,
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::Reference {
                    referent: record_ty,
                    access: if mutable_record {
                        StructuralAccess::MutableBorrow
                    } else {
                        StructuralAccess::SharedBorrow
                    },
                },
                scalar_restriction: None,
                requires: Vec::new(),
            });
            plan.structural_types = types.into();
            let _ = u32_ty;

            let v_tag = ValueId::new(4).unwrap();
            let rec_place = PlaceId::new(3).unwrap();
            let rec_ref_place = PlaceId::new(4).unwrap();
            let rec_op = OperationId::new(7).unwrap();
            let ops = &mut plan.functions[0].blocks[0].operations;
            let ret = ops.pop().unwrap();
            ops.push(Operation::IntegerConstant {
                psi_operation: OperationId::new(6).unwrap(),
                observed: None,
                result: v_tag,
                scalar_type: u32_scalar,
                value: IntegerValue::Unsigned(0x99aa_bbcc),
            });
            ops.push(Operation::EstablishRecord {
                psi_operation: rec_op,
                result: terminal_psi::StructuralOperationResult {
                    place: rec_place,
                    structural_type: record_ty,
                    multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                    qualifications: Vec::new(),
                    projected_qualifications: Vec::new(),
                    additional_input_qualifications: Vec::new(),
                    qualification_establishments: Vec::new(),
                    claims: Vec::new(),
                },
                instantiated: Default::default(),
                fields: vec![
                    terminal_psi::RecordFieldInitializer {
                        field: field_arr,
                        value: terminal_psi::RecordFieldValue::Structural(
                            terminal_psi::StructuralArgument::whole(
                                arr_place,
                                StructuralAccess::Owned,
                            ),
                        ),
                    },
                    terminal_psi::RecordFieldInitializer {
                        field: field_tag,
                        value: terminal_psi::RecordFieldValue::Scalar {
                            value: v_tag,
                            range_obligation: None,
                        },
                    },
                ],
            });
            ops.push(Operation::EstablishReference {
                psi_operation: OperationId::new(8).unwrap(),
                result: terminal_psi::StructuralOperationResult {
                    place: rec_ref_place,
                    structural_type: rec_ref_ty,
                    multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                    qualifications: Vec::new(),
                    projected_qualifications: Vec::new(),
                    additional_input_qualifications: Vec::new(),
                    qualification_establishments: Vec::new(),
                    claims: Vec::new(),
                },
                source: terminal_psi::StructuralArgument::whole(
                    rec_place,
                    if mutable_record {
                        StructuralAccess::MutableBorrow
                    } else {
                        StructuralAccess::SharedBorrow
                    },
                ),
                storage: None,
            });
            ops.push(ret);
            (plan, arr_op, rec_op)
        };

        // Positive: read-only const struct joins .rodata with exact bytes & alignment.
        let (plan, arr_op, rec_op) = build_record_plan(false);
        let facts = capture_source_publication(&plan).unwrap();
        verify_source_publication(&plan, &facts).unwrap();
        assert!(facts.functions()[0].byte_literal(arr_op).is_some());
        let rec_lit = facts.functions()[0]
            .byte_literal(rec_op)
            .expect("read-only const record must join literal pool");
        assert_eq!(rec_lit.alignment, 4);
        assert_eq!(
            rec_lit.bytes.as_ref(),
            &[
                0x44, 0x33, 0x22, 0x11, 0x88, 0x77, 0x66, 0x55, 0xcc, 0xbb, 0xaa, 0x99
            ]
        );

        // Negative: mutably borrowed record stays off the literal pool (writable).
        let (mut_plan, _arr_op, mut_rec_op) = build_record_plan(true);
        let mut_facts = capture_source_publication(&mut_plan).unwrap();
        verify_source_publication(&mut_plan, &mut_facts).unwrap();
        assert!(
            mut_facts.functions()[0].byte_literal(mut_rec_op).is_none(),
            "mutably borrowed record must not be placed in read-only literal pool"
        );
    }

    #[test]
    fn constant_structural_array_with_zeroed_and_bounded_record_joins_literal_pool() {
        let u8_type =
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 8)
                .unwrap();
        let u8_scalar = semantic_vocabulary::ScalarType::Integer(u8_type);
        let bounded_u8 = semantic_vocabulary::BoundedIntegerType::new(
            u8_type,
            IntegerValue::Unsigned(0),
            IntegerValue::Unsigned(100),
        )
        .unwrap();
        let record_ty = StructuralTypeId::new(4).unwrap();
        let array_ty = StructuralTypeId::new(5).unwrap();
        let array_ref_ty = StructuralTypeId::new(6).unwrap();
        let field_a = semantic_vocabulary::StructuralFieldId::new(1).unwrap();
        let field_b = semantic_vocabulary::StructuralFieldId::new(2).unwrap();

        let build_array_plan = |mutable_array: bool| {
            let (mut plan, _) = scalar_array_plan(false);
            let mut names = terminal_psi::TerminalIdentityTableBuilder::default();
            let _ = names.intern("u32");
            let _ = names.intern("[u32; 2]");
            let _ = names.intern("@[u32; 2]");
            let rec_ident = names.intern("InfixRow");
            let arr_ident = names.intern("[InfixRow; 2]");
            let arr_ref_ident = names.intern("@[InfixRow; 2]");
            let field_a_ident = names.intern("prec");
            let field_b_ident = names.intern("flags");
            plan.identities = names.build();

            let mut types = plan.structural_types.to_vec();
            types.push(terminal_psi::StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                quotient_carrier: None,
                id: record_ty,
                identity: rec_ident,
                owns_linear_claim: false,
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::Record {
                    fields: vec![
                        terminal_psi::StructuralFieldDeclaration {
                            declaration_identity: Default::default(),
                            id: field_a,
                            identity: field_a_ident,
                            relevance: language_core::BindingRelevance::Relevant,
                            field_type: terminal_psi::StructuralFieldType::BoundedInteger(
                                Box::new(bounded_u8),
                            ),
                            inline_carrier: None,
                            storage: None,
                        },
                        terminal_psi::StructuralFieldDeclaration {
                            declaration_identity: Default::default(),
                            id: field_b,
                            identity: field_b_ident,
                            relevance: language_core::BindingRelevance::Relevant,
                            field_type: terminal_psi::StructuralFieldType::Scalar(u8_scalar),
                            inline_carrier: None,
                            storage: None,
                        },
                    ],
                    storage: terminal_psi::StructuralRecordStorage::Packed,
                },
                scalar_restriction: None,
                requires: Vec::new(),
            });
            types.push(terminal_psi::StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                quotient_carrier: None,
                id: array_ty,
                identity: arr_ident,
                owns_linear_claim: false,
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::FixedArray {
                    element: record_ty,
                    length: terminal_psi::ArrayExtent::Literal(2),
                },
                scalar_restriction: None,
                requires: Vec::new(),
            });
            types.push(terminal_psi::StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                quotient_carrier: None,
                id: array_ref_ty,
                identity: arr_ref_ident,
                owns_linear_claim: false,
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::Reference {
                    referent: array_ty,
                    access: if mutable_array {
                        StructuralAccess::MutableBorrow
                    } else {
                        StructuralAccess::SharedBorrow
                    },
                },
                scalar_restriction: None,
                requires: Vec::new(),
            });
            plan.structural_types = types.into();

            let zero_place = PlaceId::new(10).unwrap();
            let rec_place = PlaceId::new(11).unwrap();
            let table_place = PlaceId::new(12).unwrap();
            let table_ref_place = PlaceId::new(13).unwrap();
            let v_a = ValueId::new(20).unwrap();
            let v_b = ValueId::new(21).unwrap();
            let zero_op = OperationId::new(20).unwrap();
            let rec_op = OperationId::new(21).unwrap();
            let table_op = OperationId::new(22).unwrap();

            let ops = &mut plan.functions[0].blocks[0].operations;
            let ret = ops.pop().unwrap();
            ops.push(Operation::EstablishZeroedStructural {
                psi_operation: zero_op,
                result: terminal_psi::StructuralOperationResult {
                    place: zero_place,
                    structural_type: record_ty,
                    multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                    qualifications: Vec::new(),
                    projected_qualifications: Vec::new(),
                    additional_input_qualifications: Vec::new(),
                    qualification_establishments: Vec::new(),
                    claims: Vec::new(),
                },
            });
            ops.push(Operation::IntegerConstant {
                psi_operation: OperationId::new(23).unwrap(),
                observed: None,
                result: v_a,
                scalar_type: u8_scalar,
                value: IntegerValue::Unsigned(42),
            });
            ops.push(Operation::IntegerConstant {
                psi_operation: OperationId::new(24).unwrap(),
                observed: None,
                result: v_b,
                scalar_type: u8_scalar,
                value: IntegerValue::Unsigned(7),
            });
            ops.push(Operation::EstablishRecord {
                psi_operation: rec_op,
                result: terminal_psi::StructuralOperationResult {
                    place: rec_place,
                    structural_type: record_ty,
                    multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                    qualifications: Vec::new(),
                    projected_qualifications: Vec::new(),
                    additional_input_qualifications: Vec::new(),
                    qualification_establishments: Vec::new(),
                    claims: Vec::new(),
                },
                instantiated: Default::default(),
                fields: vec![
                    terminal_psi::RecordFieldInitializer {
                        field: field_a,
                        value: terminal_psi::RecordFieldValue::Scalar {
                            value: v_a,
                            range_obligation: None,
                        },
                    },
                    terminal_psi::RecordFieldInitializer {
                        field: field_b,
                        value: terminal_psi::RecordFieldValue::Scalar {
                            value: v_b,
                            range_obligation: None,
                        },
                    },
                ],
            });
            ops.push(Operation::EstablishStructuralArray {
                psi_operation: table_op,
                result: terminal_psi::StructuralOperationResult {
                    place: table_place,
                    structural_type: array_ty,
                    multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                    qualifications: Vec::new(),
                    projected_qualifications: Vec::new(),
                    additional_input_qualifications: Vec::new(),
                    qualification_establishments: Vec::new(),
                    claims: Vec::new(),
                },
                elements: vec![
                    terminal_psi::StructuralArgument::whole(zero_place, StructuralAccess::Owned),
                    terminal_psi::StructuralArgument::whole(rec_place, StructuralAccess::Owned),
                ],
            });
            ops.push(Operation::EstablishReference {
                psi_operation: OperationId::new(25).unwrap(),
                result: terminal_psi::StructuralOperationResult {
                    place: table_ref_place,
                    structural_type: array_ref_ty,
                    multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                    qualifications: Vec::new(),
                    projected_qualifications: Vec::new(),
                    additional_input_qualifications: Vec::new(),
                    qualification_establishments: Vec::new(),
                    claims: Vec::new(),
                },
                source: terminal_psi::StructuralArgument::whole(
                    table_place,
                    if mutable_array {
                        StructuralAccess::MutableBorrow
                    } else {
                        StructuralAccess::SharedBorrow
                    },
                ),
                storage: None,
            });
            ops.push(ret);
            (plan, zero_op, table_op)
        };

        // Positive: const [Struct; 2] with BoundedInteger field and zeroed element joins .rodata.
        let (plan, zero_op, table_op) = build_array_plan(false);
        let facts = capture_source_publication(&plan).unwrap();
        verify_source_publication(&plan, &facts).unwrap();
        assert!(
            facts.functions()[0].byte_literal(zero_op).is_none(),
            "zeroed element contributes bytes to enclosing array without emitting standalone literal"
        );
        let table_lit = facts.functions()[0]
            .byte_literal(table_op)
            .expect("read-only const [Struct; 2] must join literal pool");
        assert_eq!(table_lit.alignment, 1);
        assert_eq!(table_lit.bytes.as_ref(), &[0, 0, 42, 7]);

        // Negative: mutably borrowed struct array stays off the literal pool.
        let (mut_plan, _zero_op, mut_table_op) = build_array_plan(true);
        let mut_facts = capture_source_publication(&mut_plan).unwrap();
        verify_source_publication(&mut_plan, &mut_facts).unwrap();
        assert!(
            mut_facts.functions()[0]
                .byte_literal(mut_table_op)
                .is_none(),
            "mutably borrowed const [Struct; 2] must stay off .rodata"
        );
    }
}
