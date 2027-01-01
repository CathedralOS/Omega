// Support module in `operations` implementing fail-closed intra-function and cross-machine counted-loop fusion with same-index SSA forwarding.

//! Proof-driven automatic loop fusion over `AbstractFunction`.
//!
//! When two consecutive single-body counted loops iterate over the exact same
//! `0..n` range with unit stride `+1` and no intervening side effects, fusing
//! them into one loop halves loop-header branches and keeps producer-consumer
//! elements (`tmp[i]`) in SSA registers instead of streaming `tmp[]` to L2/RAM
//! and reloading it.
//!
//! Every legality condition fails closed:
//! - Both loops must be single-block counted loops starting at `0` with strict
//!   `< n` termination, unit stride `+1`, matching induction-variable integer
//!   type, provably identical trip bound `n`, and empty edge cleanup rosters.
//! - Every operation inside both headers, both bodies, and any bridge block
//!   must belong to an explicit pure-scalar + direct-indexed-memory allowlist
//!   (zero calls, zero foreign/boundary ops, zero atomics, zero trapping ops,
//!   zero structural allocations/borrows).
//! - Any cross-loop dependence (RAW, WAR, WAW) on a canonical root place is
//!   permitted ONLY when every access to that place in both loops uses the
//!   loop's exact induction variable (`i`). Shifted (`i + 1`, `i - 1`), strided,
//!   or indirect accesses refuse fusion.
//! - Same-index producer-consumer reads (`L1` writes `tmp[i]`, `L2` reads
//!   `tmp[i]`) are forwarded directly in SSA while retaining `L1`'s store to
//!   `tmp[i]` in case `tmp` remains live after `L2`.

/// Flat sorted table for dense IDs (avoids `FlatMap` node allocations and
/// satisfies Omega's dense-ID table rule).
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct FlatMap<K, V> {
    rows: Vec<(K, V)>,
}

impl<K, V> Default for FlatMap<K, V> {
    fn default() -> Self {
        Self { rows: Vec::new() }
    }
}

impl<K: Ord, V> FlatMap<K, V> {
    fn new() -> Self {
        Self { rows: Vec::new() }
    }

    fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    fn len(&self) -> usize {
        self.rows.len()
    }

    pub(super) fn get(&self, key: &K) -> Option<&V> {
        self.rows
            .binary_search_by(|(entry_key, _)| entry_key.cmp(key))
            .ok()
            .map(|entry_index| &self.rows[entry_index].1)
    }

    fn contains_key(&self, key: &K) -> bool {
        self.rows
            .binary_search_by(|(entry_key, _)| entry_key.cmp(key))
            .is_ok()
    }

    fn insert(&mut self, key: K, value: V) -> Option<V> {
        if let Some((last_key, last_value)) = self.rows.last_mut() {
            match (*last_key).cmp(&key) {
                std::cmp::Ordering::Less => {
                    self.rows.push((key, value));
                    return None;
                }
                std::cmp::Ordering::Equal => {
                    return Some(std::mem::replace(last_value, value));
                }
                std::cmp::Ordering::Greater => {}
            }
        } else {
            self.rows.push((key, value));
            return None;
        }
        match self
            .rows
            .binary_search_by(|(entry_key, _)| entry_key.cmp(&key))
        {
            Ok(existing_index) => Some(std::mem::replace(&mut self.rows[existing_index].1, value)),
            Err(insert_index) => {
                self.rows.insert(insert_index, (key, value));
                None
            }
        }
    }

    fn remove(&mut self, key: &K) -> Option<V> {
        self.rows
            .binary_search_by(|(entry_key, _)| entry_key.cmp(key))
            .ok()
            .map(|entry_index| self.rows.remove(entry_index).1)
    }

    fn get_or_insert_default(&mut self, key: K) -> &mut V
    where
        V: Default,
    {
        match self.rows.last().map(|(last_key, _)| last_key.cmp(&key)) {
            None | Some(std::cmp::Ordering::Less) => {
                self.rows.push((key, V::default()));
                let tail_index = self.rows.len() - 1;
                return &mut self.rows[tail_index].1;
            }
            Some(std::cmp::Ordering::Equal) => {
                let tail_index = self.rows.len() - 1;
                return &mut self.rows[tail_index].1;
            }
            Some(std::cmp::Ordering::Greater) => {}
        }
        match self
            .rows
            .binary_search_by(|(entry_key, _)| entry_key.cmp(&key))
        {
            Ok(existing_index) => &mut self.rows[existing_index].1,
            Err(insert_index) => {
                self.rows.insert(insert_index, (key, V::default()));
                &mut self.rows[insert_index].1
            }
        }
    }

    fn from_rows(mut rows: Vec<(K, V)>) -> Self {
        if rows.len() > 1 && !rows.windows(2).all(|pair| pair[0].0 < pair[1].0) {
            rows.sort_by(|left, right| left.0.cmp(&right.0));
            let mut write = 0usize;
            for read in 0..rows.len() {
                if write > 0 && rows[write - 1].0 == rows[read].0 {
                    rows.swap(write - 1, read);
                } else {
                    if write != read {
                        rows.swap(write, read);
                    }
                    write += 1;
                }
            }
            rows.truncate(write);
        }
        Self { rows }
    }

    fn iter(&self) -> impl Iterator<Item = (&K, &V)> {
        self.rows
            .iter()
            .map(|(entry_key, entry_value)| (entry_key, entry_value))
    }

    fn values(&self) -> impl Iterator<Item = &V> {
        self.rows.iter().map(|(_, entry_value)| entry_value)
    }
}

impl<K: Ord, V> FromIterator<(K, V)> for FlatMap<K, V> {
    fn from_iter<T: IntoIterator<Item = (K, V)>>(iter: T) -> Self {
        Self::from_rows(iter.into_iter().collect())
    }
}

impl<'a, K, V> IntoIterator for &'a FlatMap<K, V> {
    type Item = (&'a K, &'a V);
    type IntoIter = std::iter::Map<std::slice::Iter<'a, (K, V)>, fn(&'a (K, V)) -> (&'a K, &'a V)>;

    fn into_iter(self) -> Self::IntoIter {
        self.rows
            .iter()
            .map(|(entry_key, entry_value)| (entry_key, entry_value))
    }
}

/// Flat sorted set for dense IDs.
#[derive(Debug, Clone, PartialEq, Eq)]
struct FlatSet<K> {
    items: Vec<K>,
}

impl<K: Ord> FlatSet<K> {
    fn new() -> Self {
        Self { items: Vec::new() }
    }

    fn contains(&self, key: &K) -> bool {
        self.items.binary_search(key).is_ok()
    }

    fn insert(&mut self, key: K) -> bool {
        if let Some(last_key) = self.items.last() {
            match last_key.cmp(&key) {
                std::cmp::Ordering::Less => {
                    self.items.push(key);
                    return true;
                }
                std::cmp::Ordering::Equal => return false,
                std::cmp::Ordering::Greater => {}
            }
        } else {
            self.items.push(key);
            return true;
        }
        match self.items.binary_search(&key) {
            Ok(_) => false,
            Err(insert_index) => {
                self.items.insert(insert_index, key);
                true
            }
        }
    }
}

impl<K: Ord> FromIterator<K> for FlatSet<K> {
    fn from_iter<T: IntoIterator<Item = K>>(iter: T) -> Self {
        let mut items: Vec<K> = iter.into_iter().collect();
        if items.len() > 1 && !items.windows(2).all(|pair| pair[0] < pair[1]) {
            items.sort_unstable();
            items.dedup();
        }
        Self { items }
    }
}

impl<'a, K> IntoIterator for &'a FlatSet<K> {
    type Item = &'a K;
    type IntoIter = std::slice::Iter<'a, K>;

    fn into_iter(self) -> Self::IntoIter {
        self.items.iter()
    }
}

use abstract_operations::{
    AbstractAtomicEvent, AbstractBoundaryResult, AbstractCallTarget, AbstractFunction,
    AbstractFunctionResult, AbstractOperation, AbstractStructuralBinding,
    AbstractStructuralCallResult, AbstractSuccessor, IntegerArithmeticOperator, StructuralCopyPath,
    StructuralScalarStoreDestination, ValueBinding,
};
use semantic_vocabulary::{
    BlockId, IntegerType, IntegerValue, MachineId, OperationId, PlaceId, ScalarType, ValueId,
};
use terminal_psi::{
    RecordFieldValue, RegisterAccessEvent, StructuralArgument, StructuralParameterDeclaration,
    StructuralPathSegment, TerminalAffineCleanupAction, control_flow::ByteSequenceOperand,
};

/// Fuse adjacent unit-stride `0..n` counted loops in `function` until fixpoint.
/// Returns the number of loop pairs fused.
pub(crate) fn fuse_adjacent_counted_loops(function: &mut AbstractFunction) -> usize {
    if function.has_secret_values() || function.blocks.len() < 4 {
        return 0;
    }
    let max_rounds = function.blocks.len();
    let mut fused = 0;
    for _ in 0..max_rounds {
        let Some(plan) = find_fusable_pair(function) else {
            break;
        };
        apply_fusion(function, plan);
        fused += 1;
    }
    fused
}

#[derive(Debug, Clone)]
struct CountedLoop {
    preheader: BlockId,   // Unique non-backedge predecessor jumping into `header`.
    header: BlockId,      // Loop header holding the `iv_header < bound` conditional.
    body: BlockId,        // Single-block loop body jumping back to `header`.
    exit: BlockId,        // `header`'s `when_false` successor block.
    iv_header: ValueId,   // Induction variable parameter on `header`, initialized to 0.
    iv_body: ValueId, // Induction variable value inside `body` (either a body param or `iv_header`).
    iv_next: ValueId, // Result of `iv_body + 1` passed on the backedge to `iv_header`.
    iv_type: IntegerType, // Integer width/signedness of the induction variable; must match across fused loops.
    bound: ValueId,       // Loop-invariant upper bound compared via strict `<`.
    cond: ValueId, // Boolean result of `iv_header < bound` consumed by `header`'s `Conditional`.
    /// Map from header scalar parameter -> incoming value on `preheader -> header`.
    entry_scalar_bindings: FlatMap<ValueId, ValueId>,
    /// Map from body scalar parameter -> incoming value on `header -> body`.
    body_scalar_bindings: FlatMap<ValueId, ValueId>,
    /// Map from header structural parameter -> incoming place on `preheader -> header`.
    entry_place_bindings: FlatMap<PlaceId, PlaceId>,
    /// Map from body structural parameter -> incoming place on `header -> body`.
    body_place_bindings: FlatMap<PlaceId, PlaceId>,
    /// Header's `when_false` successor (exiting the loop).
    exit_successor: AbstractSuccessor,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum IndexKind {
    Iv,
    Other,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum AccessKind {
    Read,
    Write,
}

#[derive(Debug, Clone)]
struct MemoryAccess {
    root_place: PlaceId,
    index: IndexKind,
    kind: AccessKind,
}

// Per-place 3-bit summary of loop 1's memory accesses. Encoding writes,
// non-IV reads, and non-IV writes into one byte lets us check RAW/WAR/WAW
// dependence conflicts for every loop 2 access in O(log |places|) instead of
// scanning loop 1's accesses pairwise.
const LOOP_ACCESS_FLAG_WRITE: u8 = 1 << 0;
const LOOP_ACCESS_FLAG_NON_IV_READ: u8 = 1 << 1;
const LOOP_ACCESS_FLAG_NON_IV_WRITE: u8 = 1 << 2;

#[inline]
fn record_loop1_access_flags(place_flags: &mut FlatMap<PlaceId, u8>, access: &MemoryAccess) {
    let mut flag_bits = 0u8;
    if access.kind == AccessKind::Write {
        flag_bits |= LOOP_ACCESS_FLAG_WRITE;
        if access.index != IndexKind::Iv {
            flag_bits |= LOOP_ACCESS_FLAG_NON_IV_WRITE;
        }
    } else if access.index != IndexKind::Iv {
        flag_bits |= LOOP_ACCESS_FLAG_NON_IV_READ;
    }
    *place_flags.get_or_insert_default(access.root_place) |= flag_bits;
}

#[inline]
fn loop2_access_has_dependence_conflict(
    loop1_place_flags: &FlatMap<PlaceId, u8>,
    access: &MemoryAccess,
) -> bool {
    let Some(&flags) = loop1_place_flags.get(&access.root_place) else {
        return false;
    };
    if access.kind == AccessKind::Write {
        access.index != IndexKind::Iv
            || (flags & (LOOP_ACCESS_FLAG_NON_IV_READ | LOOP_ACCESS_FLAG_NON_IV_WRITE)) != 0
    } else {
        (flags & LOOP_ACCESS_FLAG_NON_IV_WRITE) != 0
            || (access.index != IndexKind::Iv && (flags & LOOP_ACCESS_FLAG_WRITE) != 0)
    }
}

#[derive(Debug, Clone)]
struct FusionPlan {
    l1: CountedLoop,
    l2: CountedLoop,
    bridge: Option<BlockId>,
    /// Pure loop-invariant operations in `bridge` to hoist into `l1.preheader`.
    hoisted_bridge_ops: Box<[AbstractOperation]>,
    /// Scalar remappings for `B2` operations appended into `B1`.
    body2_value_map: FlatMap<ValueId, ValueId>,
    /// Structural place remappings for `B2` operations appended into `B1`.
    body2_place_map: FlatMap<PlaceId, PlaceTarget>,
    /// Indices of operations in `B2` to skip (iv2 increment and SSA-forwarded reads).
    body2_skip_indices: FlatSet<usize>,
    /// Scalar remappings for `H1.when_false` (going to `E2`) and any remaining blocks.
    exit_value_map: FlatMap<ValueId, ValueId>,
    /// Structural place remappings for `H1.when_false` and any remaining blocks.
    exit_place_map: FlatMap<PlaceId, PlaceTarget>,
}

#[derive(Debug, Clone)]
struct PlaceTarget {
    place: PlaceId,
    /// When the target place is a function or block structural parameter, keep
    /// its exact declaration so `WriteOnlyPrimitiveStore` destinations stay valid.
    param_decl: Option<StructuralParameterDeclaration>,
}

fn find_fusable_pair(function: &AbstractFunction) -> Option<FusionPlan> {
    // Necessary condition for `recognize_counted_loop`: at least two non-entry
    // conditional headers whose `when_true` target is a single-block loop body
    // jumping directly back to the header with empty cleanup rosters. Checking
    // this in O(|blocks|) avoids allocating predecessor/constant/def tables on
    // functions without two single-block loops.
    let single_block_loop_candidates = function
        .blocks
        .iter()
        .filter(|block| {
            if block.block == function.entry {
                return false;
            }
            let Some(AbstractOperation::Conditional {
                when_true,
                when_false,
                ..
            }) = block.operations.last()
            else {
                return false;
            };
            if !when_true.cleanup_actions.is_empty()
                || !when_false.cleanup_actions.is_empty()
                || when_true.target == block.block
                || when_false.target == block.block
                || when_false.target == when_true.target
            {
                return false;
            }
            function.block(when_true.target).is_some_and(|body| {
                matches!(
                    body.operations.last(),
                    Some(AbstractOperation::Jump {
                        target,
                        cleanup_actions,
                        ..
                    }) if *target == block.block && cleanup_actions.is_empty()
                )
            })
        })
        .take(2)
        .count();
    if single_block_loop_candidates < 2 {
        return None;
    }

    let preds = build_predecessor_map(function)?;
    let consts = collect_integer_constants(function);
    let defs = collect_value_definitions(function);

    // Collect all recognized counted loops first.
    let mut loops_by_header: FlatMap<BlockId, CountedLoop> = FlatMap::new();
    for block in &function.blocks {
        if let Some(counted) = recognize_counted_loop(function, block.block, &preds, &consts, &defs)
        {
            loops_by_header.insert(counted.header, counted);
        }
    }
    if loops_by_header.len() < 2 {
        return None;
    }

    let place_decls = collect_structural_param_decls(function);
    let length_sources = collect_length_sources(function);

    for first_loop in loops_by_header.values() {
        // Case A: direct adjacency H1.when_false -> H2
        if let Some(second_loop) = loops_by_header.get(&first_loop.exit)
            && second_loop.preheader == first_loop.header
            && let Some(plan) = check_legality_and_plan(
                function,
                first_loop,
                second_loop,
                None,
                &preds,
                &consts,
                &defs,
                &place_decls,
                &length_sources,
            )
        {
            return Some(plan);
        }

        // Case B: single-block pure bridge H1.when_false -> E1 -> H2
        if let Some(bridge_block) = function.block(first_loop.exit)
            && bridge_block.block != function.entry
            && preds
                .get(&bridge_block.block)
                .is_some_and(|predecessors| predecessors == [first_loop.header])
            && let Some(AbstractOperation::Jump {
                target,
                cleanup_actions,
                ..
            }) = bridge_block.operations.last()
            && cleanup_actions.is_empty()
            && let Some(second_loop) = loops_by_header.get(target)
            && second_loop.preheader == bridge_block.block
            && let Some(plan) = check_legality_and_plan(
                function,
                first_loop,
                second_loop,
                Some(bridge_block.block),
                &preds,
                &consts,
                &defs,
                &place_decls,
                &length_sources,
            )
        {
            return Some(plan);
        }
    }

    None
}

/// Rows are indexed by canonical block position, never by the maximum ID.
/// Preserve parallel edges and predecessor order for the loop proofs.
pub(super) struct Predecessors {
    rows: arena::Arena<(BlockId, usize)>,
    edges: arena::Arena<BlockId>,
}

impl Predecessors {
    pub(super) fn get(&self, block: &BlockId) -> Option<&[BlockId]> {
        let rows = self.rows.storage_view().items;
        let edges = self.edges.storage_view().items;
        let position = rows.binary_search_by_key(block, |row| row.0).ok()?;
        let start = rows[position].1;
        let end = rows.get(position + 1).map_or(edges.len(), |row| row.1);
        Some(&edges[start..end])
    }
}

pub(super) fn build_predecessor_map(function: &AbstractFunction) -> Option<Predecessors> {
    let mut rows: Vec<_> = function
        .blocks
        .iter()
        .map(|block| (block.block, 0usize))
        .collect();
    let position = |target| {
        function
            .blocks
            .binary_search_by_key(&target, |block| block.block)
            .ok()
    };
    for block in &function.blocks {
        if let Some(term) = block.operations.last() {
            visit_terminator_targets(term, |target| {
                rows[position(target)?].1 += 1;
                Some(())
            })?;
        }
    }
    let mut total = 0;
    for (_, end) in &mut rows {
        total += *end;
        *end = total;
    }
    let mut edges = vec![function.entry; total];
    // Backfill each row from its exclusive end, leaving its start in place.
    for block in function.blocks.iter().rev() {
        if let Some(term) = block.operations.last() {
            visit_terminator_targets(term, |target| {
                let cursor = &mut rows[position(target)?].1;
                *cursor -= 1;
                edges[*cursor] = block.block;
                Some(())
            })?;
        }
    }
    Some(Predecessors {
        rows: arena::Arena::from_storage((function.entry, 0), rows, None, 1, true).ok()?,
        edges: arena::Arena::from_storage(function.entry, edges, None, 1, true).ok()?,
    })
}

fn visit_terminator_targets(
    operation: &AbstractOperation,
    mut visit: impl FnMut(BlockId) -> Option<()>,
) -> Option<()> {
    if let AbstractOperation::Jump { target, .. } = operation {
        visit(*target)?;
    } else if let AbstractOperation::Conditional {
        when_true,
        when_false,
        ..
    } = operation
    {
        visit(when_true.target)?;
        visit(when_false.target)?;
    } else if let AbstractOperation::StructuralCase { cases, .. } = operation {
        for case in cases {
            visit(case.target)?;
        }
    }
    Some(())
}

fn collect_integer_constants(function: &AbstractFunction) -> FlatMap<ValueId, IntegerValue> {
    let mut rows = Vec::new();
    for block in &function.blocks {
        for operation in &block.operations {
            if let AbstractOperation::IntegerConstant { result, value, .. } = operation {
                rows.push((*result, *value));
            }
        }
    }
    FlatMap::from_rows(rows)
}

fn collect_value_definitions(function: &AbstractFunction) -> FlatMap<ValueId, Option<BlockId>> {
    let mut rows = Vec::with_capacity(function.parameters.len());
    for parameter in function.parameters.iter() {
        rows.push((parameter.value, None));
    }
    for block in &function.blocks {
        for parameter in &block.parameters {
            rows.push((parameter.value, Some(block.block)));
        }
        for operation in &block.operations {
            if let Some(value) = defined_scalar_value(operation) {
                rows.push((value, Some(block.block)));
            }
        }
    }
    FlatMap::from_rows(rows)
}

fn collect_structural_param_decls(
    function: &AbstractFunction,
) -> FlatMap<PlaceId, StructuralParameterDeclaration> {
    let mut rows = Vec::with_capacity(function.structural_parameters.len());
    for parameter in function.structural_parameters.iter() {
        rows.push((parameter.place, parameter.clone()));
    }
    for block in &function.blocks {
        for parameter in &block.structural_parameters {
            rows.push((parameter.place, parameter.clone()));
        }
    }
    FlatMap::from_rows(rows)
}

fn collect_length_sources(function: &AbstractFunction) -> FlatMap<ValueId, PlaceId> {
    let mut rows = Vec::new();
    for block in &function.blocks {
        for operation in &block.operations {
            if let AbstractOperation::ByteSequenceLength { result, source, .. }
            | AbstractOperation::ElementViewLength { result, source, .. } = operation
                && source.path.is_empty()
            {
                rows.push((result.value, source.place));
            }
        }
    }
    FlatMap::from_rows(rows)
}

fn is_zero_const(consts: &FlatMap<ValueId, IntegerValue>, value: ValueId) -> bool {
    matches!(
        consts.get(&value),
        Some(IntegerValue::Unsigned(0) | IntegerValue::Signed(0))
    )
}

fn is_one_const(consts: &FlatMap<ValueId, IntegerValue>, value: ValueId) -> bool {
    matches!(
        consts.get(&value),
        Some(IntegerValue::Unsigned(1) | IntegerValue::Signed(1))
    )
}

fn extract_edge_bindings(
    term: &AbstractOperation,
    target: BlockId,
) -> Option<(
    &[ValueBinding],
    &[AbstractStructuralBinding],
    &[TerminalAffineCleanupAction],
)> {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "only Jump and Conditional terminators carry scalar/structural loop edge bindings"
    )]
    match term {
        AbstractOperation::Jump {
            target: jump_target,
            bindings,
            structural_bindings,
            cleanup_actions,
            ..
        } if *jump_target == target => Some((bindings, structural_bindings, cleanup_actions)),
        AbstractOperation::Conditional {
            when_true,
            when_false,
            ..
        } => {
            if when_true.target == target && when_false.target != target {
                Some((
                    &when_true.bindings,
                    &when_true.structural_bindings,
                    &when_true.cleanup_actions,
                ))
            } else if when_false.target == target && when_true.target != target {
                Some((
                    &when_false.bindings,
                    &when_false.structural_bindings,
                    &when_false.cleanup_actions,
                ))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn map_scalar_bindings(bindings: &[ValueBinding]) -> FlatMap<ValueId, ValueId> {
    bindings
        .iter()
        .map(|binding| (binding.parameter, binding.argument))
        .collect()
}

fn map_place_bindings(bindings: &[AbstractStructuralBinding]) -> Option<FlatMap<PlaceId, PlaceId>> {
    let mut map = FlatMap::new();
    for binding in bindings {
        if !binding.argument.path.is_empty() {
            return None;
        }
        map.insert(binding.parameter, binding.argument.place);
    }
    Some(map)
}

#[derive(Debug, Clone)]
enum MachineLoopExit {
    ReturnUnit,
    TailCall {
        exit_block: BlockId,
        call_index: usize,
        callee: MachineId,
        arguments: Box<[ValueId]>,
        structural_arguments: Box<[StructuralArgument]>,
    },
}

#[derive(Debug, Clone)]
struct SingleLoopMachine {
    body: BlockId,
    iv_param_idx: usize,
    bound_param_idx: usize,
    iv_header: ValueId,
    iv_body: ValueId,
    iv_next: ValueId,
    iv_type: IntegerType,
    bound_header: ValueId,
    /// Map from function scalar param index -> body ValueId.
    param_idx_to_body_val: FlatMap<usize, ValueId>,
    /// Map from header scalar ValueId -> function scalar param index.
    header_val_to_param_idx: FlatMap<ValueId, usize>,
    /// Map from function structural param index -> header PlaceId.
    struct_idx_to_header_place: FlatMap<usize, PlaceId>,
    /// Map from function structural param index -> body PlaceId.
    struct_idx_to_body_place: FlatMap<usize, PlaceId>,
    /// Map from any place in header/trampoline/body -> function structural param index.
    place_to_struct_idx: FlatMap<PlaceId, usize>,
    /// Constants defined in the function.
    consts: FlatMap<ValueId, IntegerValue>,
    exit: MachineLoopExit,
}

struct TailChainFusionPlan {
    f1_index: usize,  // Index of the producer machine `L1` in the `functions` slice.
    f1_body: BlockId, // Producer loop body block receiving the cloned `L2` operations.
    f1_exit_block: BlockId, // Producer exit block containing the tail call to `L2` to remove.
    f1_call_index: usize, // Index of that tail call inside `f1_exit_block.operations`.
    cloned_b2_ops: Box<[AbstractOperation]>, // Remapped `L2` body ops with fresh `OperationId`s and `ValueId`s.
}

mod counted_loop;
mod op_queries_and_subst;
mod tail_chain;
#[cfg(test)]
mod tests;

use counted_loop::{apply_fusion, check_legality_and_plan, recognize_counted_loop};
#[cfg(test)]
use op_queries_and_subst::can_substitute_store_destination;
pub(super) use op_queries_and_subst::is_pure_header_op;
use op_queries_and_subst::{
    can_substitute_surviving_ops, classify_memory_access, defined_scalar_value,
    defined_scalar_value_and_type, is_allowed_body_op, read_scalar_result, substitute_op,
    visit_used_scalar_values, written_scalar_value,
};
pub(crate) use tail_chain::fuse_tail_chained_loop_machines;
