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

use crate::target_lowering::dense_id_map::DenseIdSet;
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
use verified_optimization_input::publication::{EmissionFunctionFacts, EmissionProgramFacts};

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
            Self::Unit(function) => function.blocks.iter().try_fold(0usize, |count, block| {
                count.checked_add(block.operations().len())
            }),
        }
    }

    #[inline]
    fn for_each_block_slice<E>(
        self,
        mut visit: impl FnMut(&'a [Operation]) -> Result<(), E>,
    ) -> Result<(), E> {
        match self {
            #[cfg(any(test, feature = "test-support"))]
            Self::Abstract(function) => {
                for block in &function.blocks {
                    visit(block.operations.as_slice())?;
                }
                Ok(())
            }
            Self::Unit(function) => {
                for block in &function.blocks {
                    visit(block.operations())?;
                }
                Ok(())
            }
        }
    }

    #[inline]
    fn for_each_op(self, mut visit: impl FnMut(&'a Operation)) {
        match self {
            #[cfg(any(test, feature = "test-support"))]
            Self::Abstract(function) => {
                for block in &function.blocks {
                    for operation in &block.operations {
                        visit(operation);
                    }
                }
            }
            Self::Unit(function) => {
                for block in &function.blocks {
                    for operation in block.operations() {
                        visit(operation);
                    }
                }
            }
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
                    if let Some(operation) = block.operations().get(*node_index) {
                        *node_index += 1;
                        return Some(operation);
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
    capture_source_publication_with_sources::<optimization_core::function_ranges::SingleRange>(
        plan,
        &sources,
        std::slice::from_ref(&(0..sources.len())),
    )
    .map(|(publication, _)| publication)
}

pub fn capture_source_publication_from_unit<
    Workers: optimization_core::function_ranges::FunctionRanges,
>(
    plan: &AbstractOperationPlan,
    unit: &optimization_unit::PsiOptimizationUnit,
    ranges: &[std::ops::Range<usize>],
) -> Result<(NativePublicationFacts, EmissionProgramFacts), String> {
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
    capture_source_publication_with_sources::<Workers>(plan, &sources, ranges)
}

fn capture_source_publication_with_sources<
    Workers: optimization_core::function_ranges::FunctionRanges,
>(
    plan: &AbstractOperationPlan,
    sources: &[(&AbstractFunction, FunctionOperations<'_>)],
    ranges: &[std::ops::Range<usize>],
) -> Result<(NativePublicationFacts, EmissionProgramFacts), String> {
    let layouts = StructuralLayouts::new(plan.structural_types.as_slice()).ok();
    let escape_facts = analyze_shared_borrow_escapes::<Workers>(sources, ranges);
    let capture_one =
        |layouts: Option<&StructuralLayouts<'_>>,
         function: &AbstractFunction,
         ops: FunctionOperations<'_>,
         edge_sites: &mut Vec<(PsiProvenance, u32)>,
         aggr_scratch: &mut ConstantAggregateScratch|
         -> Result<(NativeFunctionPublication, EmissionFunctionFacts, bool), String> {
            let count = ops
                .operation_count()
                .ok_or("publication operation count overflows")?;
            let operation_count = u32::try_from(count)
                .map_err(|_| "publication operation count exceeds its wire range")?;
            let mut sites = Vec::with_capacity(count);
            edge_sites.clear();
            collect_constant_aggregate_literals(
                plan,
                function,
                ops,
                layouts,
                &escape_facts,
                aggr_scratch,
            );
            let constant_aggregates = &aggr_scratch.literals;
            let mut byte_literals = Vec::new();
            let mut call_targets = Vec::new();
            let mut owns_boundary = false;
            let has_constant_aggregates = !constant_aggregates.is_empty();
            let emission = crate::emission_facts::capture_function_by_blocks(
                function,
                count,
                |visit| ops.for_each_block_slice(visit),
                |ordinal, operation, identity| {
                    owns_boundary |= is_boundary_occurrence(operation);
                    if let Some(identity) = identity {
                        sites.push((PsiProvenance::Operation(identity), ordinal));
                    } else {
                        let before = edge_sites.len();
                        for (edge, _) in operation.cleanup_rosters() {
                            edge_sites.push((PsiProvenance::Edge(edge), ordinal));
                        }
                        if edge_sites.len() == before {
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
                                _ => {
                                    return Err(
                                        "publication operation has no semantic occurrence".into()
                                    );
                                }
                            };
                            edge_sites.push((PsiProvenance::Edge(edge), ordinal));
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
                    } else if has_constant_aggregates
                        && let Some(psi_operation) = identity
                        && let Some(literal) = constant_aggregates.get(psi_operation.get())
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
                    Ok(())
                },
            )?;
            // `PsiProvenance::Operation(_)` always orders strictly before `PsiProvenance::Edge(_)`.
            // Separating them keeps ordered `Operation` rows already sorted on unmodified
            // functions and shrinks edge sorting to only terminator edges.
            if sites.len() > 1 {
                if !sites.is_sorted_by_key(|row| row.0) {
                    sites.sort_unstable_by_key(|row| row.0);
                }
                sites.dedup();
            }
            if edge_sites.len() > 1 {
                if !edge_sites.is_sorted_by_key(|row| row.0) {
                    edge_sites.sort_unstable_by_key(|row| row.0);
                }
                // A conditional or case dispatch may repeat one edge within that same
                // source operation. Reusing it at another ordinal remains an error.
                edge_sites.dedup();
            }
            sites.extend_from_slice(edge_sites);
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
                emission,
                owns_boundary,
            ))
        };
    let captured = optimization_core::function_ranges::ordered::<Workers, _, _>(
        ranges.iter().cloned(),
        |range| {
            let mut edge_sites = Vec::new();
            let mut aggr_scratch = ConstantAggregateScratch::default();
            sources[range]
                .iter()
                .map(|&(function, ops)| {
                    capture_one(
                        layouts.as_ref(),
                        function,
                        ops,
                        &mut edge_sites,
                        &mut aggr_scratch,
                    )
                })
                .collect::<Result<Vec<_>, String>>()
        },
    );
    let mut functions = Vec::with_capacity(sources.len());
    let mut emissions = Vec::with_capacity(sources.len());
    let mut boundary_owners = Vec::new();
    for rows in captured {
        for (publication, emission, owns_boundary) in rows? {
            emissions.push(emission);
            if owns_boundary {
                boundary_owners.push(publication.machine);
            }
            functions.push(publication);
        }
    }
    assert_eq!(
        functions.len(),
        sources.len(),
        "publication omitted functions"
    );
    let catalogs = target_vocabulary::NativeCodeCatalogs::seal(plan.callables.clone())
        .map_err(|error| format!("publication code catalogs cannot be encoded: {error}"))?;
    let publication =
        NativePublicationFacts::seal_with_boundary_owners(functions, catalogs, boundary_owners)
            .map_err(str::to_owned)?;
    Ok((
        publication,
        EmissionProgramFacts {
            psi: plan.psi,
            entry: plan.entry,
            functions: emissions.into(),
        },
    ))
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
    let escape_facts = analyze_shared_borrow_escapes::<
        optimization_core::function_ranges::SingleRange,
    >(sources, std::slice::from_ref(&(0..sources.len())));
    for (&(source, ops), current) in sources.iter().zip(facts.functions()) {
        let operation_count = ops
            .operation_count()
            .ok_or("publication function or operation count differs from its source")?;
        if source.machine != current.machine
            || usize::try_from(current.operation_count).ok() != Some(operation_count)
        {
            return Err("publication function or operation count differs from its source");
        }
        let mut aggr_scratch = ConstantAggregateScratch::default();
        collect_constant_aggregate_literals(
            plan,
            source,
            ops,
            layouts.as_ref(),
            &escape_facts,
            &mut aggr_scratch,
        );
        let constant_aggregates = &aggr_scratch.literals;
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
                && let Some(expected) = constant_aggregates.get(psi_operation.get())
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

#[derive(Clone, Copy, Default, PartialEq, Eq)]
struct FastId(u64);

impl arena::FnvKey for FastId {
    #[inline(always)]
    fn fnv1a_hash(self) -> u64 {
        let mixed = self.0.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        mixed ^ (mixed >> 32)
    }
}

struct EpochValueMap<V> {
    index: arena::DirectProbeTable<FastId, arena::Handle<Option<V>>>,
    values: arena::Arena<Option<V>>,
}

impl<V> Default for EpochValueMap<V> {
    fn default() -> Self {
        Self::new()
    }
}

impl<V> EpochValueMap<V> {
    #[inline]
    fn new() -> Self {
        Self {
            index: arena::DirectProbeTable::new(),
            values: arena::Arena::new(),
        }
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.values.is_empty()
    }

    #[inline]
    fn clear(&mut self) {
        self.index.clear();
        self.values.reset_retain_capacity();
    }

    #[inline]
    fn contains_key(&self, key: u64) -> bool {
        self.index.contains_key(FastId(key))
    }

    #[inline]
    fn get(&self, key: u64) -> Option<&V> {
        let handle = self.index.get(FastId(key))?;
        self.values.try_get(handle)?.as_ref()
    }

    #[inline]
    fn insert(&mut self, key: u64, value: V) -> Option<V> {
        if let Some(handle) = self.index.get(FastId(key)) {
            self.values.get_mut(handle).replace(value)
        } else {
            let handle = self.values.insert(Some(value));
            self.index.insert(FastId(key), handle);
            None
        }
    }
}

#[derive(Default)]
struct ConstantAggregateScratch {
    producer_by_slot: arena::DirectProbeTable<FastId, u32>,
    constant_places: EpochValueMap<Arc<[u8]>>,
    literals: EpochValueMap<NativeByteLiteral>,
}

struct SharedBorrowEscapeFacts {
    escaping_machines: DenseIdSet<MachineId>, // Machines that may observe addresses, upgrade mutability, or cross a boundary/callable, closed backward over callers.
    returned_borrow_escapes: DenseIdSet<MachineId>, // Machines whose returned shared borrows can reach an escaping caller, closed forward over `CallStructural` edges.
}

/// Prebuilt per-function CSR index mapping each structural slot to its incident
/// operations and valid monotone alias transfers, turning per-candidate read-only
/// verification from O(K * |ops|) whole-function rescans into O(|aliases| + |incident ops|).
struct ReadOnlyAliasIndex<'a> {
    plan: &'a AbstractOperationPlan,
    function: &'a AbstractFunction,
    escape_facts: &'a SharedBorrowEscapeFacts,
    operations: Box<[&'a Operation]>,
    slot_by_id: arena::DirectProbeTable<FastId, u32>, // Maps each `PlaceId` to a dense `0..slot_count` CSR node index.
    slot_op_offsets: Box<[u32]>, // CSR offsets into `slot_op_indices` (length `slot_count + 1`).
    slot_op_indices: Box<[u32]>, // Indices into `operations` that touch each slot.
    alias_edge_offsets: Box<[u32]>, // CSR offsets into `alias_edge_targets` (length `slot_count + 1`).
    alias_edge_targets: Box<[u32]>, // Directed monotone alias edges (shared-borrow transfers and vacant whole moves).
    query_generation: u32, // Monotone stamp avoiding O(|slots| + |ops|) zero-fills per query; resets only on `u32::MAX`.
    slot_alias_gen: Box<[u32]>, // `slot_alias_gen[s] == query_generation` iff slot `s` is in the active alias set.
    op_touched_gen: Box<[u32]>, // `op_touched_gen[o] == query_generation` iff operation `o` is queued in `touched_ops`.
    bfs_queue: VecDeque<u32>,
    touched_ops: Vec<u32>,
}

mod constant_aggregates;
mod read_only_alias_index;
#[cfg(test)]
mod tests;

use constant_aggregates::{
    analyze_shared_borrow_escapes, collect_constant_aggregate_literals, is_shared_borrow_type,
};
use read_only_alias_index::build_u32_csr;
