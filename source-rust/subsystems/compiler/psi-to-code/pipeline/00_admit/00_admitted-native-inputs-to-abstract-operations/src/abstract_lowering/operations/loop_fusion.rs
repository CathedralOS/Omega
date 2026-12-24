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
            .binary_search_by(|(k, _)| k.cmp(key))
            .ok()
            .map(|idx| &self.rows[idx].1)
    }

    fn contains_key(&self, key: &K) -> bool {
        self.rows.binary_search_by(|(k, _)| k.cmp(key)).is_ok()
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
        match self.rows.binary_search_by(|(k, _)| k.cmp(&key)) {
            Ok(existing_index) => Some(std::mem::replace(&mut self.rows[existing_index].1, value)),
            Err(insert_index) => {
                self.rows.insert(insert_index, (key, value));
                None
            }
        }
    }

    fn remove(&mut self, key: &K) -> Option<V> {
        self.rows
            .binary_search_by(|(k, _)| k.cmp(key))
            .ok()
            .map(|idx| self.rows.remove(idx).1)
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
        match self.rows.binary_search_by(|(k, _)| k.cmp(&key)) {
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
        self.rows.iter().map(|(k, v)| (k, v))
    }

    fn values(&self) -> impl Iterator<Item = &V> {
        self.rows.iter().map(|(_, v)| v)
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
        self.rows.iter().map(|(k, v)| (k, v))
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
    if function.blocks.len() < 4 {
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
    hoisted_bridge_ops: Vec<AbstractOperation>,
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
    let conditional_block_count = function
        .blocks
        .iter()
        .filter(|block| {
            matches!(
                block.operations.last(),
                Some(AbstractOperation::Conditional { .. })
            )
        })
        .take(2)
        .count();
    if conditional_block_count < 2 {
        return None;
    }

    let preds = build_predecessor_map(function);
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

    for l1 in loops_by_header.values() {
        // Case A: direct adjacency H1.when_false -> H2
        if let Some(l2) = loops_by_header.get(&l1.exit)
            && l2.preheader == l1.header
            && let Some(plan) = check_legality_and_plan(
                function,
                l1,
                l2,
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
        if let Some(bridge_block) = function.block(l1.exit)
            && bridge_block.block != function.entry
            && preds
                .get(&bridge_block.block)
                .is_some_and(|p| p == &[l1.header])
            && let Some(AbstractOperation::Jump {
                target,
                cleanup_actions,
                ..
            }) = bridge_block.operations.last()
            && cleanup_actions.is_empty()
            && let Some(l2) = loops_by_header.get(target)
            && l2.preheader == bridge_block.block
            && let Some(plan) = check_legality_and_plan(
                function,
                l1,
                l2,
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

pub(super) fn build_predecessor_map(function: &AbstractFunction) -> FlatMap<BlockId, Vec<BlockId>> {
    let mut preds: FlatMap<BlockId, Vec<BlockId>> = FlatMap::from_rows(
        function
            .blocks
            .iter()
            .map(|block| (block.block, Vec::new()))
            .collect(),
    );
    for block in &function.blocks {
        if let Some(term) = block.operations.last() {
            visit_terminator_targets(term, |target| {
                preds.get_or_insert_default(target).push(block.block);
            });
        }
    }
    preds
}

fn visit_terminator_targets(op: &AbstractOperation, mut visit: impl FnMut(BlockId)) {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "only branching AbstractOperation terminators have successor blocks"
    )]
    match op {
        AbstractOperation::Jump { target, .. } => visit(*target),
        AbstractOperation::Conditional {
            when_true,
            when_false,
            ..
        } => {
            visit(when_true.target);
            visit(when_false.target);
        }
        AbstractOperation::StructuralCase { cases, .. } => {
            for case in cases {
                visit(case.target);
            }
        }
        _ => {}
    }
}

fn collect_integer_constants(function: &AbstractFunction) -> FlatMap<ValueId, IntegerValue> {
    let mut rows = Vec::new();
    for block in &function.blocks {
        for op in &block.operations {
            if let AbstractOperation::IntegerConstant { result, value, .. } = op {
                rows.push((*result, *value));
            }
        }
    }
    FlatMap::from_rows(rows)
}

fn collect_value_definitions(function: &AbstractFunction) -> FlatMap<ValueId, Option<BlockId>> {
    let mut rows = Vec::with_capacity(function.parameters.len());
    for p in &function.parameters {
        rows.push((p.value, None));
    }
    for block in &function.blocks {
        for p in &block.parameters {
            rows.push((p.value, Some(block.block)));
        }
        for op in &block.operations {
            if let Some(v) = defined_scalar_value(op) {
                rows.push((v, Some(block.block)));
            }
        }
    }
    FlatMap::from_rows(rows)
}

fn collect_structural_param_decls(
    function: &AbstractFunction,
) -> FlatMap<PlaceId, StructuralParameterDeclaration> {
    let mut rows = Vec::with_capacity(function.structural_parameters.len());
    for p in &function.structural_parameters {
        rows.push((p.place, p.clone()));
    }
    for block in &function.blocks {
        for p in &block.structural_parameters {
            rows.push((p.place, p.clone()));
        }
    }
    FlatMap::from_rows(rows)
}

fn collect_length_sources(function: &AbstractFunction) -> FlatMap<ValueId, PlaceId> {
    let mut rows = Vec::new();
    for block in &function.blocks {
        for op in &block.operations {
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "only sequence-length AbstractOperation variants define length-to-place facts"
            )]
            match op {
                AbstractOperation::ByteSequenceLength { result, source, .. }
                | AbstractOperation::ElementViewLength { result, source, .. }
                    if source.path.is_empty() =>
                {
                    rows.push((result.value, source.place));
                }
                _ => {}
            }
        }
    }
    FlatMap::from_rows(rows)
}

fn is_zero_const(consts: &FlatMap<ValueId, IntegerValue>, v: ValueId) -> bool {
    matches!(
        consts.get(&v),
        Some(IntegerValue::Unsigned(0) | IntegerValue::Signed(0))
    )
}

fn is_one_const(consts: &FlatMap<ValueId, IntegerValue>, v: ValueId) -> bool {
    matches!(
        consts.get(&v),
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
            target: t,
            bindings,
            structural_bindings,
            cleanup_actions,
            ..
        } if *t == target => Some((bindings, structural_bindings, cleanup_actions)),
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
    bindings.iter().map(|b| (b.parameter, b.argument)).collect()
}

fn map_place_bindings(bindings: &[AbstractStructuralBinding]) -> Option<FlatMap<PlaceId, PlaceId>> {
    let mut map = FlatMap::new();
    for b in bindings {
        if !b.argument.path.is_empty() {
            return None;
        }
        map.insert(b.parameter, b.argument.place);
    }
    Some(map)
}

fn recognize_counted_loop(
    function: &AbstractFunction,
    header_id: BlockId,
    preds: &FlatMap<BlockId, Vec<BlockId>>,
    consts: &FlatMap<ValueId, IntegerValue>,
    defs: &FlatMap<ValueId, Option<BlockId>>,
) -> Option<CountedLoop> {
    if header_id == function.entry {
        return None;
    }
    let header_preds = preds.get(&header_id)?;
    if header_preds.len() != 2 {
        return None;
    }
    let header = function.block(header_id)?;
    let AbstractOperation::Conditional {
        condition,
        when_true,
        when_false,
    } = header.operations.last()?
    else {
        return None;
    };
    if !when_true.cleanup_actions.is_empty() || !when_false.cleanup_actions.is_empty() {
        return None;
    }
    let body_id = when_true.target;
    let exit_id = when_false.target;
    if body_id == header_id || exit_id == header_id || exit_id == body_id {
        return None;
    }

    // Identify preheader and body among header's 2 predecessors.
    let preheader_id = if header_preds[0] == body_id && header_preds[1] != body_id {
        header_preds[1]
    } else if header_preds[1] == body_id && header_preds[0] != body_id {
        header_preds[0]
    } else {
        return None;
    };
    if preheader_id == header_id {
        return None;
    }

    // Body must be a single block with unique predecessor `header` jumping back to `header`.
    let body_preds = preds.get(&body_id)?;
    if body_id == function.entry || body_preds != &[header_id] {
        return None;
    }
    let body = function.block(body_id)?;
    let AbstractOperation::Jump {
        target: back_target,
        bindings: back_bindings,
        structural_bindings: back_struct_bindings,
        cleanup_actions: back_cleanup,
        ..
    } = body.operations.last()?
    else {
        return None;
    };
    if *back_target != header_id || !back_cleanup.is_empty() {
        return None;
    }

    // Preheader -> Header edge bindings.
    let preheader = function.block(preheader_id)?;
    let preheader_term = preheader.operations.last()?;
    let (entry_bindings, entry_struct_bindings, entry_cleanup) =
        extract_edge_bindings(preheader_term, header_id)?;
    if !entry_cleanup.is_empty() {
        return None;
    }

    // Header must contain only pure scalar/length ops before its Conditional terminator,
    // and `condition` must be `IntegerLessThan { left: iv_header, right: bound }`.
    let mut iv_header = None;
    let mut bound = None;
    for op in &header.operations[..header.operations.len() - 1] {
        if !is_pure_header_op(op) {
            return None;
        }
        if let AbstractOperation::IntegerLessThan {
            result,
            left,
            right,
            ..
        } = op
            && *result == *condition
        {
            iv_header = Some(*left);
            bound = Some(*right);
        }
    }
    let iv_header = iv_header?;
    let bound = bound?;

    // `iv_header` must be a scalar parameter of `header` with integer type.
    let iv_param = header.parameters.iter().find(|p| p.value == iv_header)?;
    let ScalarType::Integer(iv_type) = iv_param.scalar_type else {
        return None;
    };

    // Bound must not be defined in `body` (loop-invariant).
    if defs.get(&bound).copied().flatten() == Some(body_id) {
        return None;
    }

    let entry_scalar_bindings = map_scalar_bindings(entry_bindings);
    let body_scalar_bindings = map_scalar_bindings(&when_true.bindings);
    let backedge_scalar_bindings = map_scalar_bindings(back_bindings);

    let entry_place_bindings = map_place_bindings(entry_struct_bindings)?;
    let body_place_bindings = map_place_bindings(&when_true.structural_bindings)?;
    let backedge_place_bindings = map_place_bindings(back_struct_bindings)?;

    // Start value of `iv_header` must be 0.
    let init_val = *entry_scalar_bindings.get(&iv_header)?;
    if !is_zero_const(consts, init_val) {
        return None;
    }

    // Determine `iv_body`: either a parameter of `body` bound to `iv_header`, or `iv_header` itself.
    let iv_body = body_scalar_bindings
        .iter()
        .find_map(|(&bp, &arg)| (arg == iv_header).then_some(bp))
        .unwrap_or(iv_header);

    // Backedge must bind `iv_header` to `iv_next = iv_body + 1` (or `iv_header + 1`).
    let iv_next = *backedge_scalar_bindings.get(&iv_header)?;
    let mut found_inc = false;
    for op in &body.operations[..body.operations.len() - 1] {
        if let AbstractOperation::IntegerArithmetic {
            result,
            scalar_type,
            arithmetic,
            left,
            right,
            ..
        } = op
            && *result == iv_next
            && *scalar_type == iv_type
            && arithmetic.operator() == IntegerArithmeticOperator::Add
            && (((*left == iv_body || *left == iv_header) && is_one_const(consts, *right))
                || ((*right == iv_body || *right == iv_header) && is_one_const(consts, *left)))
        {
            found_inc = true;
            break;
        }
    }
    if !found_inc {
        return None;
    }

    // Every other scalar parameter of `header` must be loop-invariant on the backedge.
    for param in &header.parameters {
        if param.value == iv_header {
            continue;
        }
        let back_arg = *backedge_scalar_bindings.get(&param.value)?;
        let resolved_back = body_scalar_bindings
            .get(&back_arg)
            .copied()
            .unwrap_or(back_arg);
        if resolved_back != param.value {
            return None;
        }
    }

    // Every structural parameter of `header` must be loop-invariant on the backedge.
    for param in &header.structural_parameters {
        let back_place = *backedge_place_bindings.get(&param.place)?;
        let resolved_back = body_place_bindings
            .get(&back_place)
            .copied()
            .unwrap_or(back_place);
        if resolved_back != param.place {
            return None;
        }
    }

    Some(CountedLoop {
        preheader: preheader_id,
        header: header_id,
        body: body_id,
        exit: exit_id,
        iv_header,
        iv_body,
        iv_next,
        iv_type,
        bound,
        cond: *condition,
        entry_scalar_bindings,
        body_scalar_bindings,
        entry_place_bindings,
        body_place_bindings,
        exit_successor: when_false.clone(),
    })
}

fn check_legality_and_plan(
    function: &AbstractFunction,
    l1: &CountedLoop,
    l2: &CountedLoop,
    bridge: Option<BlockId>,
    _preds: &FlatMap<BlockId, Vec<BlockId>>,
    consts: &FlatMap<ValueId, IntegerValue>,
    defs: &FlatMap<ValueId, Option<BlockId>>,
    place_decls: &FlatMap<PlaceId, StructuralParameterDeclaration>,
    length_sources: &FlatMap<ValueId, PlaceId>,
) -> Option<FusionPlan> {
    // Disjoint loop blocks.
    if l1.header == l2.header || l1.body == l2.body || l1.body == l2.header || l1.header == l2.body
    {
        return None;
    }
    if l1.iv_type != l2.iv_type {
        return None;
    }

    // Fail closed if `block_entry_claims` references any eliminated block's structural places.
    let mut eliminated_blocks: FlatSet<BlockId> = [l2.header, l2.body].into_iter().collect();
    if let Some(b) = bridge {
        eliminated_blocks.insert(b);
    }
    let mut eliminated_places: FlatSet<PlaceId> = FlatSet::new();
    for &bid in &eliminated_blocks {
        if let Some(blk) = function.block(bid) {
            for p in &blk.structural_parameters {
                eliminated_places.insert(p.place);
            }
        }
    }
    for claim in &function.block_entry_claims {
        if eliminated_places.contains(&claim.input) {
            return None;
        }
    }

    // Check bridge block (if present): must have only pure loop-invariant ops,
    // no cleanup actions, and empty-path structural bindings.
    let mut bridge_scalar_map: FlatMap<ValueId, ValueId> = FlatMap::new();
    let mut bridge_place_map: FlatMap<PlaceId, PlaceId> = FlatMap::new();
    let mut hoisted_bridge_ops = Vec::new();
    let l1_blocks: FlatSet<BlockId> = [l1.header, l1.body].into_iter().collect();

    if let Some(bridge_id) = bridge {
        let bridge_block = function.block(bridge_id)?;
        bridge_scalar_map = map_scalar_bindings(&l1.exit_successor.bindings);
        bridge_place_map = map_place_bindings(&l1.exit_successor.structural_bindings)?;

        let bridge_body_ops = &bridge_block.operations[..bridge_block.operations.len() - 1];
        if !bridge_body_ops.is_empty() {
            let (hoist_scalar_map, hoist_place_map) = build_bridge_hoist_maps(
                l1,
                &bridge_scalar_map,
                &bridge_place_map,
                &l1_blocks,
                defs,
                place_decls,
            )?;
            hoisted_bridge_ops.reserve(bridge_body_ops.len());
            for op in bridge_body_ops {
                if !is_pure_header_op(op) {
                    return None;
                }
                // Any operand used by a hoisted bridge op must not depend on L1's body or iv1.
                let mut op_copy = op.clone();
                if !remap_bridge_op_for_hoist(
                    &mut op_copy,
                    l1,
                    &hoist_scalar_map,
                    &hoist_place_map,
                    &l1_blocks,
                    defs,
                ) {
                    return None;
                }
                hoisted_bridge_ops.push(op_copy);
            }
        }
    }

    // Build scalar origin map: trace loop-invariant parameters of H1, bridge, H2 back to pre-L1 values.
    let resolve_scalar_origin = |v: ValueId| -> ValueId {
        let mut cur = v;
        for _ in 0..8 {
            if let Some(&prev) = l2.body_scalar_bindings.get(&cur) {
                cur = prev;
                continue;
            }
            if let Some(&prev) = l2.entry_scalar_bindings.get(&cur) {
                cur = prev;
                continue;
            }
            if let Some(&prev) = bridge_scalar_map.get(&cur) {
                cur = prev;
                continue;
            }
            if let Some(&prev) = l1.body_scalar_bindings.get(&cur) {
                cur = prev;
                continue;
            }
            // The producer's exit counter is not its initial zero.
            if cur == l1.iv_header {
                break;
            }
            if let Some(&prev) = l1.entry_scalar_bindings.get(&cur) {
                cur = prev;
                continue;
            }
            break;
        }
        cur
    };

    // Build canonical root-place map across H1, B1, bridge, H2, B2.
    let resolve_place_root = |p: PlaceId| -> PlaceId {
        let mut cur = p;
        for _ in 0..8 {
            if let Some(&prev) = l2.body_place_bindings.get(&cur) {
                cur = prev;
                continue;
            }
            if let Some(&prev) = l2.entry_place_bindings.get(&cur) {
                cur = prev;
                continue;
            }
            if let Some(&prev) = bridge_place_map.get(&cur) {
                cur = prev;
                continue;
            }
            if let Some(&prev) = l1.body_place_bindings.get(&cur) {
                cur = prev;
                continue;
            }
            if let Some(&prev) = l1.entry_place_bindings.get(&cur) {
                cur = prev;
                continue;
            }
            break;
        }
        cur
    };

    // Verify no aliasing among distinct structural parameters of H1 or H2.
    let h1_block = function.block(l1.header)?;
    let h2_block = function.block(l2.header)?;
    let b1_block = function.block(l1.body)?;
    let b2_block = function.block(l2.body)?;

    let mut h1_root_to_place: FlatMap<PlaceId, PlaceId> = FlatMap::new();
    for p in &h1_block.structural_parameters {
        let root = resolve_place_root(p.place);
        if h1_root_to_place.insert(root, p.place).is_some() {
            return None;
        }
    }
    let mut b1_root_to_place: FlatMap<PlaceId, PlaceId> = FlatMap::new();
    for p in &b1_block.structural_parameters {
        let root = resolve_place_root(p.place);
        if b1_root_to_place.insert(root, p.place).is_some() {
            return None;
        }
    }
    let mut h2_roots: FlatSet<PlaceId> = FlatSet::new();
    for p in &h2_block.structural_parameters {
        let root = resolve_place_root(p.place);
        if !h2_roots.insert(root) {
            return None;
        }
    }

    // Verify identical trip counts: bound1 == bound2.
    let b1_origin = resolve_scalar_origin(l1.bound);
    let b2_origin = resolve_scalar_origin(l2.bound);
    let same_bound = if b1_origin == b2_origin {
        true
    } else if let (Some(c1), Some(c2)) = (consts.get(&b1_origin), consts.get(&b2_origin)) {
        c1 == c2
    } else if let (Some(&p1), Some(&p2)) = (
        length_sources.get(&b1_origin),
        length_sources.get(&b2_origin),
    ) {
        resolve_place_root(p1) == resolve_place_root(p2)
    } else {
        false
    };
    if !same_bound {
        return None;
    }

    // Ensure no operation in H2 (other than its parameters) is used outside H2/B2.
    let h2_defined_ops: FlatSet<ValueId> = h2_block.operations[..h2_block.operations.len() - 1]
        .iter()
        .filter_map(defined_scalar_value)
        .collect();
    if !h2_defined_ops.items.is_empty() {
        for block in &function.blocks {
            if block.block == l2.header || block.block == l2.body {
                continue;
            }
            for op in &block.operations {
                let mut leaked = false;
                visit_used_scalar_values(op, |v| {
                    if h2_defined_ops.contains(&v) {
                        leaked = true;
                    }
                });
                if leaked {
                    return None;
                }
            }
        }
        // Also ensure H2's pure ops other than `cond2` are not used in B2 (or if they are
        // pure constants/lengths, fail closed unless unused in B2).
        for op in &b2_block.operations {
            let mut uses_h2_op = false;
            visit_used_scalar_values(op, |v| {
                if h2_defined_ops.contains(&v) {
                    uses_h2_op = true;
                }
            });
            if uses_h2_op {
                return None;
            }
        }
    }

    // The producer header runs once more on exit. Values derived from its
    // counter can differ from the ones observed inside the fused body.
    // Reuse the consumer definition set now that its escape check is complete.
    let mut producer_dependencies = h2_defined_ops;
    producer_dependencies.items.clear();
    for operation in &h1_block.operations[..h1_block.operations.len() - 1] {
        let mut varies = false;
        visit_used_scalar_values(operation, |operand| {
            varies |= operand == l1.iv_header || producer_dependencies.contains(&operand);
        });
        if varies {
            producer_dependencies.insert(defined_scalar_value(operation)?);
        }
    }
    let depends_on_producer =
        |value| value == l1.iv_header || producer_dependencies.contains(&value);

    // A bridge parameter can carry the exit value even when there is no work to hoist.
    if bridge.is_some()
        && l1
            .exit_successor
            .bindings
            .iter()
            .any(|binding| depends_on_producer(binding.argument))
    {
        return None;
    }

    // Verify every operation in B1 and B2 belongs to the safe allowlist and check cross-loop
    // dependences (RAW, WAR, WAW) via per-place 3-bit access summaries in O((|B1| + |B2|) log P1).
    let mut b1_place_access_flags: FlatMap<PlaceId, u8> = FlatMap::new();
    let mut b1_last_write_at_iv: FlatMap<PlaceId, (ValueId, Option<ScalarType>)> = FlatMap::new();
    let mut b1_scalar_types: Option<FlatMap<ValueId, ScalarType>> = None;

    for op in &b1_block.operations[..b1_block.operations.len() - 1] {
        if !is_allowed_body_op(op) {
            return None;
        }
        if let Some(access) =
            classify_memory_access(op, l1.iv_header, l1.iv_body, &resolve_place_root)?
        {
            if access.kind == AccessKind::Write && access.index == IndexKind::Iv {
                let scalar_types = b1_scalar_types.get_or_insert_with(|| {
                    let mut rows = Vec::with_capacity(function.parameters.len());
                    for p in &function.parameters {
                        rows.push((p.value, p.scalar_type));
                    }
                    for block in &function.blocks {
                        for p in &block.parameters {
                            rows.push((p.value, p.scalar_type));
                        }
                        for block_op in &block.operations {
                            if let Some((v, ty)) = defined_scalar_value_and_type(block_op) {
                                rows.push((v, ty));
                            }
                        }
                    }
                    FlatMap::from_rows(rows)
                });
                if let Some((written_val, written_ty)) = written_scalar_value(op, scalar_types) {
                    b1_last_write_at_iv.insert(access.root_place, (written_val, written_ty));
                } else {
                    b1_last_write_at_iv.remove(&access.root_place);
                }
            } else if access.kind == AccessKind::Write {
                b1_last_write_at_iv.remove(&access.root_place);
            }
            record_loop1_access_flags(&mut b1_place_access_flags, &access);
        }
    }

    for op in &b2_block.operations[..b2_block.operations.len() - 1] {
        if !is_allowed_body_op(op) {
            return None;
        }
        if let Some(access) =
            classify_memory_access(op, l2.iv_header, l2.iv_body, &resolve_place_root)?
            && loop2_access_has_dependence_conflict(&b1_place_access_flags, &access)
        {
            return None;
        }
    }

    // Build scalar and place remappings for B2 -> B1 and for H1.when_false -> E2.
    let mut h1_origin_to_h1_param: FlatMap<ValueId, ValueId> = FlatMap::new();
    for p in &h1_block.parameters {
        if p.value != l1.iv_header {
            h1_origin_to_h1_param.insert(resolve_scalar_origin(p.value), p.value);
        }
    }
    let mut h1_param_to_b1_param: FlatMap<ValueId, ValueId> = FlatMap::new();
    for (&bp, &arg) in &l1.body_scalar_bindings {
        h1_param_to_b1_param.insert(arg, bp);
    }

    let map_h2_scalar_to_h1 = |v: ValueId| -> Option<ValueId> {
        if v == l2.iv_header {
            return Some(l1.iv_header);
        }
        // Check if `v` was initialized from a value in L1/bridge/outer scope.
        let origin = resolve_scalar_origin(v);
        if depends_on_producer(origin) {
            return None;
        }
        let defining_block = defs.get(&origin).copied().flatten();
        if defining_block == Some(l1.body) {
            return None;
        }
        if let Some(&parameter) = h1_origin_to_h1_param.get(&origin) {
            return Some(parameter);
        }
        // Only definitions outside the loops or hoisted out of the bridge dominate H1.
        if let Some(block) = defining_block
            && Some(block) != bridge
            && (l1_blocks.contains(&block) || eliminated_blocks.contains(&block))
        {
            return None;
        }
        Some(origin)
    };

    let map_place_to_h1 = |p: PlaceId| -> Option<PlaceTarget> {
        let root = resolve_place_root(p);
        if let Some(&h1_p) = h1_root_to_place.get(&root) {
            return Some(PlaceTarget {
                place: h1_p,
                param_decl: place_decls.get(&h1_p).cloned(),
            });
        }
        // Must not be an eliminated block's place!
        if eliminated_places.contains(&root) {
            return None;
        }
        Some(PlaceTarget {
            place: root,
            param_decl: place_decls.get(&root).cloned(),
        })
    };

    let map_place_to_b1 = |p: PlaceId| -> Option<PlaceTarget> {
        let root = resolve_place_root(p);
        if let Some(&b1_p) = b1_root_to_place.get(&root) {
            return Some(PlaceTarget {
                place: b1_p,
                param_decl: place_decls.get(&b1_p).cloned(),
            });
        }
        if let Some(&h1_p) = h1_root_to_place.get(&root) {
            return Some(PlaceTarget {
                place: h1_p,
                param_decl: place_decls.get(&h1_p).cloned(),
            });
        }
        if eliminated_places.contains(&root) {
            return None;
        }
        Some(PlaceTarget {
            place: root,
            param_decl: place_decls.get(&root).cloned(),
        })
    };

    let mut exit_value_map = FlatMap::new();
    let mut exit_place_map = FlatMap::new();
    for p in &h2_block.parameters {
        exit_value_map.insert(p.value, map_h2_scalar_to_h1(p.value)?);
    }
    for p in &h2_block.structural_parameters {
        exit_place_map.insert(p.place, map_place_to_h1(p.place)?);
    }
    if let Some(bridge_id) = bridge
        && let Some(bridge_block) = function.block(bridge_id)
    {
        for p in &bridge_block.parameters {
            let arg = *bridge_scalar_map.get(&p.value)?;
            exit_value_map.insert(p.value, arg);
        }
        for p in &bridge_block.structural_parameters {
            let arg = *bridge_place_map.get(&p.place)?;
            exit_place_map.insert(p.place, map_place_to_h1(arg)?);
        }
    }

    // Build B2 -> B1 maps.
    let mut body2_value_map = exit_value_map.clone();
    body2_value_map.insert(l2.iv_header, l1.iv_body);
    body2_value_map.insert(l2.iv_body, l1.iv_body);
    for p in &b2_block.parameters {
        if p.value == l2.iv_body {
            continue;
        }
        let h2_arg = *l2.body_scalar_bindings.get(&p.value)?;
        let h1_val = map_h2_scalar_to_h1(h2_arg)?;
        let b1_val = h1_param_to_b1_param.get(&h1_val).copied().unwrap_or(h1_val);
        body2_value_map.insert(p.value, b1_val);
    }
    for p in &h2_block.parameters {
        if p.value == l2.iv_header {
            continue;
        }
        let h1_val = map_h2_scalar_to_h1(p.value)?;
        let b1_val = h1_param_to_b1_param.get(&h1_val).copied().unwrap_or(h1_val);
        body2_value_map.insert(p.value, b1_val);
    }

    let mut body2_place_map = FlatMap::new();
    for p in &h2_block.structural_parameters {
        body2_place_map.insert(p.place, map_place_to_b1(p.place)?);
    }
    for p in &b2_block.structural_parameters {
        body2_place_map.insert(p.place, map_place_to_b1(p.place)?);
    }
    if let Some(bridge_id) = bridge
        && let Some(bridge_block) = function.block(bridge_id)
    {
        for p in &bridge_block.structural_parameters {
            body2_place_map.insert(p.place, map_place_to_b1(p.place)?);
        }
    }

    // Plan SSA forwarding for same-index producer-consumer reads in B2, and mark iv2_next to skip.
    let mut body2_skip_indices = FlatSet::new();
    let mut live_forwarded = b1_last_write_at_iv;
    for (idx, op) in b2_block.operations[..b2_block.operations.len() - 1]
        .iter()
        .enumerate()
    {
        if defined_scalar_value(op) == Some(l2.iv_next) {
            body2_skip_indices.insert(idx);
            continue;
        }
        if let Some(access) =
            classify_memory_access(op, l2.iv_header, l2.iv_body, &resolve_place_root)?
        {
            match access.kind {
                AccessKind::Read if access.index == IndexKind::Iv => {
                    if let Some((forwarded_val, forwarded_ty)) =
                        live_forwarded.get(&access.root_place).copied()
                        && let Some((read_val, read_ty)) = read_scalar_result(op)
                        && forwarded_ty.is_some_and(|ft| ft == read_ty)
                    {
                        body2_value_map.insert(read_val, forwarded_val);
                        body2_skip_indices.insert(idx);
                    }
                }
                AccessKind::Write => {
                    // Once B2 writes to `root_place`, stop forwarding L1's value for it.
                    live_forwarded.remove(&access.root_place);
                }
                _ => {}
            }
        }
    }

    // A retained consumer must see the producer's exit values, including the
    // false loop condition. The condition is true during each iteration.
    for (index, operation) in b2_block.operations[..b2_block.operations.len() - 1]
        .iter()
        .enumerate()
    {
        if body2_skip_indices.contains(&index) {
            continue;
        }
        let mut uses_unavailable_value = false;
        visit_used_scalar_values(operation, |operand| {
            if operand == l2.iv_next || depends_on_producer(operand) {
                uses_unavailable_value = true;
            }
        });
        if uses_unavailable_value {
            return None;
        }
    }

    // Verify every surviving block can remap references to eliminated H2/bridge
    // parameters before committing to fusion.
    if (!exit_value_map.is_empty() || !exit_place_map.is_empty())
        && !can_substitute_surviving_ops(
            function,
            &eliminated_blocks,
            l1,
            &exit_value_map,
            &exit_place_map,
        )
    {
        return None;
    }

    Some(FusionPlan {
        l1: l1.clone(),
        l2: l2.clone(),
        bridge,
        hoisted_bridge_ops,
        body2_value_map,
        body2_place_map,
        body2_skip_indices,
        exit_value_map,
        exit_place_map,
    })
}

fn build_bridge_hoist_maps(
    l1: &CountedLoop,
    bridge_scalar_map: &FlatMap<ValueId, ValueId>,
    bridge_place_map: &FlatMap<PlaceId, PlaceId>,
    l1_blocks: &FlatSet<BlockId>,
    defs: &FlatMap<ValueId, Option<BlockId>>,
    place_decls: &FlatMap<PlaceId, StructuralParameterDeclaration>,
) -> Option<(FlatMap<ValueId, ValueId>, FlatMap<PlaceId, PlaceTarget>)> {
    let mut scalar_map = FlatMap::new();
    for (&bp, &h1_val) in bridge_scalar_map {
        let pre_val = l1
            .entry_scalar_bindings
            .get(&h1_val)
            .copied()
            .unwrap_or(h1_val);
        if defs
            .get(&pre_val)
            .copied()
            .flatten()
            .is_some_and(|b| l1_blocks.contains(&b))
        {
            return None;
        }
        scalar_map.insert(bp, pre_val);
    }
    for (&h1_p, &pre_val) in &l1.entry_scalar_bindings {
        if h1_p != l1.iv_header {
            scalar_map.insert(h1_p, pre_val);
        }
    }
    let mut place_map = FlatMap::new();
    for (&bp, &h1_p) in bridge_place_map {
        let pre_p = l1.entry_place_bindings.get(&h1_p).copied().unwrap_or(h1_p);
        place_map.insert(
            bp,
            PlaceTarget {
                place: pre_p,
                param_decl: place_decls.get(&pre_p).cloned(),
            },
        );
    }
    for (&h1_p, &pre_p) in &l1.entry_place_bindings {
        place_map.insert(
            h1_p,
            PlaceTarget {
                place: pre_p,
                param_decl: place_decls.get(&pre_p).cloned(),
            },
        );
    }
    Some((scalar_map, place_map))
}

fn remap_bridge_op_for_hoist(
    op: &mut AbstractOperation,
    l1: &CountedLoop,
    scalar_map: &FlatMap<ValueId, ValueId>,
    place_map: &FlatMap<PlaceId, PlaceTarget>,
    l1_blocks: &FlatSet<BlockId>,
    defs: &FlatMap<ValueId, Option<BlockId>>,
) -> bool {
    // Check that no used scalar is defined inside L1 (except remapped ones).
    let mut ok = true;
    visit_used_scalar_values(op, |v| {
        if v == l1.iv_header
            || v == l1.iv_body
            || v == l1.iv_next
            || v == l1.cond
            || (!scalar_map.contains_key(&v)
                && defs
                    .get(&v)
                    .copied()
                    .flatten()
                    .is_some_and(|b| l1_blocks.contains(&b)))
        {
            ok = false;
        }
    });
    if !ok {
        return false;
    }
    substitute_op(op, scalar_map, place_map)
}

fn apply_fusion(function: &mut AbstractFunction, plan: FusionPlan) {
    // 1. Hoist pure bridge operations into L1's preheader (before its terminator).
    if !plan.hoisted_bridge_ops.is_empty()
        && let Ok(idx) = function
            .blocks
            .binary_search_by_key(&plan.l1.preheader, |b| b.block)
    {
        let ops = &mut function.blocks[idx].operations;
        let term = ops.pop().expect("preheader has terminator");
        ops.extend(plan.hoisted_bridge_ops);
        ops.push(term);
    }

    // 2. Collect transformed B2 operations to append into B1.
    let b2_idx = function
        .blocks
        .binary_search_by_key(&plan.l2.body, |b| b.block)
        .expect("B2 exists");
    let mut b2_ops_to_append = Vec::new();
    let b2_len = function.blocks[b2_idx].operations.len();
    for (idx, op) in function.blocks[b2_idx].operations[..b2_len - 1]
        .iter()
        .enumerate()
    {
        if plan.body2_skip_indices.contains(&idx) {
            continue;
        }
        let mut cloned = op.clone();
        let ok = substitute_op(&mut cloned, &plan.body2_value_map, &plan.body2_place_map);
        debug_assert!(ok, "allowed B2 op must support substitution");
        b2_ops_to_append.push(cloned);
    }

    // 3. Append transformed B2 operations into B1 before B1's backedge Jump.
    let b1_idx = function
        .blocks
        .binary_search_by_key(&plan.l1.body, |b| b.block)
        .expect("B1 exists");
    {
        let ops = &mut function.blocks[b1_idx].operations;
        let term = ops.pop().expect("B1 has terminator");
        ops.extend(b2_ops_to_append);
        ops.push(term);
    }

    // 4. Rewrite H1's `when_false` edge to jump directly to L2's exit `E2`.
    let mut new_when_false = plan.l2.exit_successor.clone();
    for b in &mut new_when_false.bindings {
        if let Some(&mapped) = plan.exit_value_map.get(&b.argument) {
            b.argument = mapped;
        }
    }
    for sb in &mut new_when_false.structural_bindings {
        if let Some(target) = plan.exit_place_map.get(&sb.argument.place) {
            sb.argument.place = target.place;
        }
        for seg in &mut sb.argument.path {
            if let StructuralPathSegment::RuntimeIndex { index, .. } = seg
                && let Some(&mapped) = plan.exit_value_map.get(index)
            {
                *index = mapped;
            }
        }
    }
    let h1_idx = function
        .blocks
        .binary_search_by_key(&plan.l1.header, |b| b.block)
        .expect("H1 exists");
    if let Some(AbstractOperation::Conditional { when_false, .. }) =
        function.blocks[h1_idx].operations.last_mut()
    {
        *when_false = new_when_false;
    }

    // 5. Remove eliminated blocks (`bridge`, `H2`, `B2`), preserving strictly increasing BlockId order.
    let mut removed: FlatSet<BlockId> = [plan.l2.header, plan.l2.body].into_iter().collect();
    if let Some(b) = plan.bridge {
        removed.insert(b);
    }
    function.blocks.retain(|b| !removed.contains(&b.block));

    // 6. Remap any remaining references to eliminated H2/bridge parameters in surviving blocks.
    if !plan.exit_value_map.is_empty() || !plan.exit_place_map.is_empty() {
        for block in &mut function.blocks {
            if block.block == plan.l1.header || block.block == plan.l1.body {
                continue;
            }
            for op in &mut block.operations {
                let substituted = substitute_op(op, &plan.exit_value_map, &plan.exit_place_map);
                debug_assert!(
                    substituted,
                    "plan_fusion must validate surviving block substitution before apply_fusion"
                );
            }
        }
    }
}

pub(super) fn is_pure_header_op(op: &AbstractOperation) -> bool {
    matches!(
        op,
        AbstractOperation::IntegerConstant { .. }
            | AbstractOperation::BooleanConstant { .. }
            | AbstractOperation::IeeeFloatConstant { .. }
            | AbstractOperation::ByteSequenceLength { .. }
            | AbstractOperation::ElementViewLength { .. }
            | AbstractOperation::IntegerEqual { .. }
            | AbstractOperation::IntegerLessThan { .. }
            | AbstractOperation::IntegerLessOrEqual { .. }
            | AbstractOperation::BooleanNot { .. }
            | AbstractOperation::BooleanEqual { .. }
            | AbstractOperation::IntegerWiden { .. }
            | AbstractOperation::IntegerBitwiseNot { .. }
            | AbstractOperation::IntegerBitOp { .. }
            | AbstractOperation::IntegerBitwiseAnd { .. }
            | AbstractOperation::IntegerBitwiseOr { .. }
            | AbstractOperation::IntegerBitwiseXor { .. }
            | AbstractOperation::IntegerShift { .. }
            | AbstractOperation::IntegerArithmetic { .. }
    )
}

fn is_allowed_body_op(op: &AbstractOperation) -> bool {
    is_pure_header_op(op)
        || matches!(
            op,
            AbstractOperation::ByteSequenceRead { source, .. } if source.path.is_empty()
        )
        || matches!(
            op,
            AbstractOperation::ByteSequenceWrite { destination, .. } if destination.path.is_empty()
        )
        || matches!(
            op,
            AbstractOperation::ElementViewRead { source, path, .. }
                if source.path.is_empty() && path.is_empty()
        )
        || matches!(
            op,
            AbstractOperation::ElementViewWrite {
                destination,
                path,
                ..
            } if destination.path.is_empty() && path.is_empty()
        )
        || matches!(
            op,
            AbstractOperation::PrimitiveScalarRead { path, .. }
                if matches!(path.as_slice(), [StructuralPathSegment::RuntimeIndex { .. }])
        )
        || matches!(
            op,
            AbstractOperation::WriteOnlyPrimitiveStore {
                destination: StructuralScalarStoreDestination::Parameter(_),
                path,
                range_obligation: None,
                ..
            } if matches!(path.as_slice(), [StructuralPathSegment::RuntimeIndex { .. }])
        )
}

fn classify_memory_access(
    op: &AbstractOperation,
    iv_header: ValueId,
    iv_body: ValueId,
    resolve_root: &impl Fn(PlaceId) -> PlaceId,
) -> Option<Option<MemoryAccess>> {
    let idx_kind = |index: ValueId| {
        if index == iv_body || index == iv_header {
            IndexKind::Iv
        } else {
            IndexKind::Other
        }
    };
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "only allowlisted indexed memory AbstractOperation variants are memory accesses; non-memory allowlisted ops return Some(None)"
    )]
    match op {
        AbstractOperation::ByteSequenceRead { source, index, .. } => {
            if !source.path.is_empty() {
                return None;
            }
            Some(Some(MemoryAccess {
                root_place: resolve_root(source.place),
                index: idx_kind(*index),
                kind: AccessKind::Read,
            }))
        }
        AbstractOperation::ByteSequenceWrite {
            destination, index, ..
        } => {
            if !destination.path.is_empty() {
                return None;
            }
            Some(Some(MemoryAccess {
                root_place: resolve_root(destination.place),
                index: idx_kind(*index),
                kind: AccessKind::Write,
            }))
        }
        AbstractOperation::ElementViewRead {
            source,
            index,
            path,
            ..
        } => {
            if !source.path.is_empty() || !path.is_empty() {
                return None;
            }
            Some(Some(MemoryAccess {
                root_place: resolve_root(source.place),
                index: idx_kind(*index),
                kind: AccessKind::Read,
            }))
        }
        AbstractOperation::ElementViewWrite {
            destination,
            index,
            path,
            ..
        } => {
            if !destination.path.is_empty() || !path.is_empty() {
                return None;
            }
            Some(Some(MemoryAccess {
                root_place: resolve_root(destination.place),
                index: idx_kind(*index),
                kind: AccessKind::Write,
            }))
        }
        AbstractOperation::PrimitiveScalarRead { source, path, .. } => {
            let [StructuralPathSegment::RuntimeIndex { index, .. }] = path.as_slice() else {
                return None;
            };
            Some(Some(MemoryAccess {
                root_place: resolve_root(*source),
                index: idx_kind(*index),
                kind: AccessKind::Read,
            }))
        }
        AbstractOperation::WriteOnlyPrimitiveStore {
            destination, path, ..
        } => {
            let StructuralScalarStoreDestination::Parameter(param) = destination else {
                return None;
            };
            let [StructuralPathSegment::RuntimeIndex { index, .. }] = path.as_slice() else {
                return None;
            };
            Some(Some(MemoryAccess {
                root_place: resolve_root(param.place),
                index: idx_kind(*index),
                kind: AccessKind::Write,
            }))
        }
        _ => Some(None),
    }
}

fn written_scalar_value(
    op: &AbstractOperation,
    scalar_types: &FlatMap<ValueId, ScalarType>,
) -> Option<(ValueId, Option<ScalarType>)> {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "only the three allowlisted scalar-store AbstractOperation variants produce a forwarded write value"
    )]
    match op {
        AbstractOperation::ByteSequenceWrite { value, .. }
        | AbstractOperation::ElementViewWrite { value, .. } => {
            Some((*value, scalar_types.get(value).copied()))
        }
        AbstractOperation::WriteOnlyPrimitiveStore { value, .. } => {
            Some((value.value, Some(value.scalar_type)))
        }
        _ => None,
    }
}

fn read_scalar_result(op: &AbstractOperation) -> Option<(ValueId, ScalarType)> {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "only the three allowlisted scalar-read AbstractOperation variants participate in SSA read forwarding"
    )]
    match op {
        AbstractOperation::ByteSequenceRead { result, .. }
        | AbstractOperation::ElementViewRead { result, .. }
        | AbstractOperation::PrimitiveScalarRead { result, .. } => {
            Some((result.value, result.scalar_type))
        }
        _ => None,
    }
}

fn defined_scalar_value(op: &AbstractOperation) -> Option<ValueId> {
    defined_scalar_value_and_type(op).map(|(v, _)| v)
}

fn defined_scalar_value_and_type(op: &AbstractOperation) -> Option<(ValueId, ScalarType)> {
    match op {
        AbstractOperation::IntegerConstant {
            result,
            scalar_type,
            ..
        } => Some((*result, *scalar_type)),
        AbstractOperation::BooleanConstant {
            result,
            result_type,
            ..
        }
        | AbstractOperation::BooleanNot {
            result,
            result_type,
            ..
        }
        | AbstractOperation::BooleanEqual {
            result,
            result_type,
            ..
        }
        | AbstractOperation::IntegerEqual {
            result,
            result_type,
            ..
        }
        | AbstractOperation::IntegerLessThan {
            result,
            result_type,
            ..
        }
        | AbstractOperation::IntegerLessOrEqual {
            result,
            result_type,
            ..
        }
        | AbstractOperation::IeeeFloatCompare {
            result,
            result_type,
            ..
        } => Some((*result, *result_type)),
        AbstractOperation::IeeeFloatConstant { result, value, .. } => {
            Some((*result, ScalarType::IeeeFloat(value.format())))
        }
        AbstractOperation::FloatResultPolicy { result, format, .. }
        | AbstractOperation::NearestIeeeFloatFusedMultiplyAdd { result, format, .. } => {
            Some((*result, ScalarType::IeeeFloat(*format)))
        }
        AbstractOperation::IntegerBitwiseNot {
            result,
            scalar_type,
            ..
        }
        | AbstractOperation::IntegerBitOp {
            result,
            scalar_type,
            ..
        }
        | AbstractOperation::IntegerBitwiseAnd {
            result,
            scalar_type,
            ..
        }
        | AbstractOperation::IntegerBitwiseOr {
            result,
            scalar_type,
            ..
        }
        | AbstractOperation::IntegerBitwiseXor {
            result,
            scalar_type,
            ..
        }
        | AbstractOperation::IntegerArithmetic {
            result,
            scalar_type,
            ..
        }
        | AbstractOperation::TrappingInteger {
            result,
            scalar_type,
            ..
        } => Some((*result, ScalarType::Integer(*scalar_type))),
        AbstractOperation::IntegerShift {
            result, value_type, ..
        } => Some((*result, ScalarType::Integer(*value_type))),
        AbstractOperation::IntegerWiden {
            result,
            target_type,
            ..
        }
        | AbstractOperation::IntegerExactCast {
            result,
            target_type,
            ..
        } => Some((*result, ScalarType::Integer(*target_type))),
        AbstractOperation::ScalarRepresentationView {
            result,
            target_type,
            ..
        } => Some((*result, *target_type)),
        AbstractOperation::ActivateTaskRegister { result, .. }
        | AbstractOperation::ReloadSegmentDescriptors { result, .. }
        | AbstractOperation::ReadSegmentSelector { result, .. }
        | AbstractOperation::ReadTaskRegister { result, .. }
        | AbstractOperation::ByteSequenceRead { result, .. }
        | AbstractOperation::ByteSequenceLength { result, .. }
        | AbstractOperation::ElementViewRead { result, .. }
        | AbstractOperation::ElementViewLength { result, .. }
        | AbstractOperation::PrimitiveScalarRead { result, .. }
        | AbstractOperation::StructuralScalarFieldRead { result, .. }
        | AbstractOperation::StructuralByteSequenceFieldRead { result, .. }
        | AbstractOperation::StructuralByteSequenceFieldLength { result, .. }
        | AbstractOperation::ByteSequencePredicate { result, .. }
        | AbstractOperation::ByteSequenceEqual { result, .. }
        | AbstractOperation::ObserveStorageLocation { result, .. }
        | AbstractOperation::StructuralCaseMembership { result, .. }
        | AbstractOperation::MachineAddress { result, .. }
        | AbstractOperation::SelectMachine { result, .. } => {
            Some((result.value, result.scalar_type))
        }
        AbstractOperation::RegisterAccess { result, .. } => {
            result.map(|scalar| (scalar.value, scalar.scalar_type))
        }
        AbstractOperation::Call {
            result,
            scalar_type,
            ..
        } => Some((*result, *scalar_type)),
        AbstractOperation::CallStructural { result, .. } => match result {
            AbstractStructuralCallResult::Scalar(scalar) => {
                Some((scalar.value, scalar.scalar_type))
            }
            AbstractStructuralCallResult::Unit
            | AbstractStructuralCallResult::Structural { .. } => None,
        },
        AbstractOperation::BoundaryCall { result, .. } => match result {
            AbstractBoundaryResult::Scalar(scalar) => Some((scalar.value, scalar.scalar_type)),
            AbstractBoundaryResult::Unit | AbstractBoundaryResult::Structural(_) => None,
        },
        AbstractOperation::AtomicEvent { event, .. } => match event {
            AbstractAtomicEvent::Load { result, .. }
            | AbstractAtomicEvent::ReadModifyWrite { prior: result, .. }
            | AbstractAtomicEvent::Swap { prior: result, .. }
            | AbstractAtomicEvent::CompareExchange {
                observed: result, ..
            } => Some((result.value, result.scalar_type)),
            AbstractAtomicEvent::Store { .. }
            | AbstractAtomicEvent::CompareExchangeOnce { .. }
            | AbstractAtomicEvent::Fence { .. } => None,
        },
        AbstractOperation::EstablishActivationClaim { .. }
        | AbstractOperation::ReleaseActivationClaim { .. }
        | AbstractOperation::SplitActivationClaim { .. }
        | AbstractOperation::MergeActivationClaim { .. }
        | AbstractOperation::EstablishNativeCodeLayout { .. }
        | AbstractOperation::GlobalDescriptorTable { .. }
        | AbstractOperation::FxState { .. }
        | AbstractOperation::EstablishScalarArray { .. }
        | AbstractOperation::EstablishStructuralArray { .. }
        | AbstractOperation::EstablishPrimitiveLocal { .. }
        | AbstractOperation::PrimitiveLocalStore { .. }
        | AbstractOperation::ByteSequenceSubslice { .. }
        | AbstractOperation::ByteSequenceWrite { .. }
        | AbstractOperation::StructuralByteSequenceFieldByteStore { .. }
        | AbstractOperation::ByteSequenceStore { .. }
        | AbstractOperation::StructuralByteSequenceFieldStore { .. }
        | AbstractOperation::StructuralByteViewFieldStore { .. }
        | AbstractOperation::EstablishElementView { .. }
        | AbstractOperation::ElementViewWrite { .. }
        | AbstractOperation::ElementViewSubslice { .. }
        | AbstractOperation::ElementViewFixedArray { .. }
        | AbstractOperation::WriteOnlyPrimitiveStore { .. }
        | AbstractOperation::StructuralScalarFieldStore { .. }
        | AbstractOperation::MoveStructuralField { .. }
        | AbstractOperation::MoveStructuralValue { .. }
        | AbstractOperation::DecomposeStructuralValue { .. }
        | AbstractOperation::TransformContent { .. }
        | AbstractOperation::PackedIntegerUnary { .. }
        | AbstractOperation::PackedIntegerBinary { .. }
        | AbstractOperation::PackedFloatUnary { .. }
        | AbstractOperation::PackedFloatBinary { .. }
        | AbstractOperation::PackedIntegerTernary { .. }
        | AbstractOperation::PackedFloatTernary { .. }
        | AbstractOperation::StructuralLeafCopy { .. }
        | AbstractOperation::StoreStructuralField { .. }
        | AbstractOperation::EstablishCase { .. }
        | AbstractOperation::EstablishByteSequenceConcatenation { .. }
        | AbstractOperation::EstablishByteSequenceLiteral { .. }
        | AbstractOperation::EstablishTrivialAffineLocal { .. }
        | AbstractOperation::EstablishZeroedStructural { .. }
        | AbstractOperation::EstablishStructuralLocal { .. }
        | AbstractOperation::EstablishRecord { .. }
        | AbstractOperation::PortWrite { .. }
        | AbstractOperation::Jump { .. }
        | AbstractOperation::Conditional { .. }
        | AbstractOperation::StructuralCase { .. }
        | AbstractOperation::Return { .. }
        | AbstractOperation::ReturnUnit { .. }
        | AbstractOperation::ReturnStructural { .. }
        | AbstractOperation::EstablishAccessReference { .. }
        | AbstractOperation::BorrowAt { .. }
        | AbstractOperation::UpgradeMutability { .. }
        | AbstractOperation::EstablishReference { .. }
        | AbstractOperation::ReleaseReference { .. }
        | AbstractOperation::EliminateEmpty { .. }
        | AbstractOperation::InvokeNoNormal { .. }
        | AbstractOperation::ExternalCompletion { .. }
        | AbstractOperation::Crash { .. }
        | AbstractOperation::PrivilegeExit { .. } => None,
    }
}

fn visit_used_scalar_values(op: &AbstractOperation, mut visit: impl FnMut(ValueId)) {
    op.for_each_runtime_index(|index, _| visit(index));
    match op {
        AbstractOperation::BooleanNot { operand, .. }
        | AbstractOperation::IntegerBitwiseNot { operand, .. }
        | AbstractOperation::IntegerBitOp { operand, .. }
        | AbstractOperation::IntegerWiden { operand, .. }
        | AbstractOperation::IntegerExactCast { operand, .. }
        | AbstractOperation::ScalarRepresentationView { operand, .. } => visit(*operand),
        AbstractOperation::BooleanEqual { left, right, .. }
        | AbstractOperation::IntegerEqual { left, right, .. }
        | AbstractOperation::IntegerLessThan { left, right, .. }
        | AbstractOperation::IntegerLessOrEqual { left, right, .. }
        | AbstractOperation::IntegerBitwiseAnd { left, right, .. }
        | AbstractOperation::IntegerBitwiseOr { left, right, .. }
        | AbstractOperation::IntegerBitwiseXor { left, right, .. }
        | AbstractOperation::IntegerArithmetic { left, right, .. }
        | AbstractOperation::IeeeFloatCompare { left, right, .. } => {
            visit(*left);
            visit(*right);
        }
        AbstractOperation::IntegerShift { value, count, .. } => {
            visit(*value);
            visit(*count);
        }
        AbstractOperation::TrappingInteger { operation, .. } => {
            operation.operands().for_each(visit)
        }
        AbstractOperation::FloatResultPolicy { policy, .. } => policy.operands().for_each(visit),
        AbstractOperation::NearestIeeeFloatFusedMultiplyAdd {
            left,
            right,
            addend,
            ..
        } => {
            visit(*left);
            visit(*right);
            visit(*addend);
        }
        AbstractOperation::EstablishActivationClaim { committed, .. } => visit(*committed),
        AbstractOperation::SplitActivationClaim { committed_at, .. } => visit(*committed_at),
        AbstractOperation::ActivateTaskRegister { selector, .. }
        | AbstractOperation::ReloadSegmentDescriptors { selector, .. } => visit(*selector),
        AbstractOperation::EstablishScalarArray { elements, .. } => {
            for &element in elements {
                visit(element);
            }
        }
        AbstractOperation::ByteSequenceRead { index, length, .. }
        | AbstractOperation::ElementViewRead { index, length, .. }
        | AbstractOperation::StructuralByteSequenceFieldRead { index, length, .. } => {
            visit(*index);
            visit(*length);
        }
        AbstractOperation::ByteSequencePredicate { operand, .. } => visit(operand.length()),
        AbstractOperation::ByteSequenceEqual { left, right, .. }
        | AbstractOperation::EstablishByteSequenceConcatenation { left, right, .. } => {
            visit(left.length());
            visit(right.length());
        }
        AbstractOperation::ByteSequenceWrite {
            index,
            value,
            length,
            ..
        }
        | AbstractOperation::ElementViewWrite {
            index,
            value,
            length,
            ..
        }
        | AbstractOperation::StructuralByteSequenceFieldByteStore {
            index,
            value,
            length,
            ..
        } => {
            visit(*index);
            visit(*value);
            visit(*length);
        }
        AbstractOperation::WriteOnlyPrimitiveStore { value, .. }
        | AbstractOperation::PrimitiveLocalStore { value, .. }
        | AbstractOperation::EstablishPrimitiveLocal { value, .. }
        | AbstractOperation::StructuralScalarFieldStore { value, .. } => {
            visit(value.value);
        }
        AbstractOperation::ByteSequenceSubslice {
            start, end, length, ..
        }
        | AbstractOperation::ElementViewSubslice {
            start, end, length, ..
        } => {
            visit(*start);
            visit(*end);
            visit(*length);
        }
        AbstractOperation::ByteSequenceStore { length, .. }
        | AbstractOperation::StructuralByteSequenceFieldStore { length, .. }
        | AbstractOperation::ElementViewFixedArray { length, .. } => visit(*length),
        AbstractOperation::EstablishCase { fields, .. }
        | AbstractOperation::EstablishRecord { fields, .. } => {
            for field in fields {
                match &field.value {
                    RecordFieldValue::PendingScalar { value }
                    | RecordFieldValue::Scalar { value, .. } => visit(*value),
                    RecordFieldValue::Uninitialized | RecordFieldValue::Structural(_) => {}
                }
            }
        }
        AbstractOperation::AtomicEvent { event, .. } => match event {
            AbstractAtomicEvent::Store { value, .. } | AbstractAtomicEvent::Swap { value, .. } => {
                visit(*value);
            }
            AbstractAtomicEvent::ReadModifyWrite { operand, .. } => visit(*operand),
            AbstractAtomicEvent::CompareExchange {
                expected,
                replacement,
                ..
            }
            | AbstractAtomicEvent::CompareExchangeOnce {
                expected,
                replacement,
                ..
            } => {
                visit(*expected);
                visit(*replacement);
            }
            AbstractAtomicEvent::Load { .. } | AbstractAtomicEvent::Fence { .. } => {}
        },
        AbstractOperation::RegisterAccess { event, .. } => match event {
            RegisterAccessEvent::Write { value, .. } => visit(*value),
            RegisterAccessEvent::PortRead { port }
            | RegisterAccessEvent::PortRead16 { port }
            | RegisterAccessEvent::PortRead32 { port } => visit(*port),
            RegisterAccessEvent::PortWrite { port, value }
            | RegisterAccessEvent::PortWrite16 { port, value }
            | RegisterAccessEvent::PortWrite32 { port, value } => {
                visit(*port);
                visit(*value);
            }
            RegisterAccessEvent::ModelSpecificRead { index }
            | RegisterAccessEvent::ModelSpecificEntryWrite { index, .. } => visit(*index),
            RegisterAccessEvent::ModelSpecificWrite { index, value } => {
                visit(*index);
                visit(*value);
            }
            RegisterAccessEvent::CpuPause
            | RegisterAccessEvent::PrefetchRead { .. }
            | RegisterAccessEvent::ProcessorHalt
            | RegisterAccessEvent::SwapGsBase
            | RegisterAccessEvent::SoftwareInterrupt { .. }
            | RegisterAccessEvent::MemoryFence { .. }
            | RegisterAccessEvent::InterruptControl { .. }
            | RegisterAccessEvent::Read { .. }
            | RegisterAccessEvent::CpuFeatureProbe(_)
            | RegisterAccessEvent::TimeStampCounterRead => {}
        },
        AbstractOperation::Call { arguments, .. }
        | AbstractOperation::CallStructural { arguments, .. }
        | AbstractOperation::BoundaryCall { arguments, .. }
        | AbstractOperation::InvokeNoNormal { arguments, .. }
        | AbstractOperation::ExternalCompletion { arguments, .. } => {
            for &a in arguments {
                visit(a);
            }
            if let AbstractOperation::CallStructural { callee, .. } = op
                && let Some(selector) = callee.selector()
            {
                visit(selector);
            }
        }
        AbstractOperation::BorrowAt {
            address,
            element_count,
            ..
        } => {
            visit(*address);
            if let Some(count) = element_count {
                visit(*count);
            }
        }
        AbstractOperation::PrivilegeExit { operands, .. } => {
            for &operand in operands {
                visit(operand);
            }
        }
        AbstractOperation::Jump { bindings, .. } => {
            for b in bindings {
                visit(b.argument);
            }
        }
        AbstractOperation::Conditional {
            condition,
            when_true,
            when_false,
        } => {
            visit(*condition);
            for b in &when_true.bindings {
                visit(b.argument);
            }
            for b in &when_false.bindings {
                visit(b.argument);
            }
        }
        AbstractOperation::Return { value, .. } => visit(*value),
        AbstractOperation::ReleaseActivationClaim { .. }
        | AbstractOperation::MergeActivationClaim { .. }
        | AbstractOperation::EstablishNativeCodeLayout { .. }
        | AbstractOperation::MachineAddress { .. }
        | AbstractOperation::ReadSegmentSelector { .. }
        | AbstractOperation::ReadTaskRegister { .. }
        | AbstractOperation::GlobalDescriptorTable { .. }
        | AbstractOperation::FxState { .. }
        | AbstractOperation::ObserveStorageLocation { .. }
        | AbstractOperation::EstablishStructuralArray { .. }
        | AbstractOperation::PrimitiveScalarRead { .. }
        | AbstractOperation::StructuralCaseMembership { .. }
        | AbstractOperation::StructuralByteViewFieldStore { .. }
        | AbstractOperation::StructuralByteSequenceFieldLength { .. }
        | AbstractOperation::ByteSequenceLength { .. }
        | AbstractOperation::EstablishElementView { .. }
        | AbstractOperation::ElementViewLength { .. }
        | AbstractOperation::MoveStructuralField { .. }
        | AbstractOperation::MoveStructuralValue { .. }
        | AbstractOperation::DecomposeStructuralValue { .. }
        | AbstractOperation::TransformContent { .. }
        | AbstractOperation::PackedIntegerUnary { .. }
        | AbstractOperation::PackedIntegerBinary { .. }
        | AbstractOperation::PackedFloatUnary { .. }
        | AbstractOperation::PackedFloatBinary { .. }
        | AbstractOperation::PackedIntegerTernary { .. }
        | AbstractOperation::PackedFloatTernary { .. }
        | AbstractOperation::StructuralLeafCopy { .. }
        | AbstractOperation::StoreStructuralField { .. }
        | AbstractOperation::EstablishByteSequenceLiteral { .. }
        | AbstractOperation::EstablishTrivialAffineLocal { .. }
        | AbstractOperation::EstablishZeroedStructural { .. }
        | AbstractOperation::EstablishStructuralLocal { .. }
        | AbstractOperation::SelectMachine { .. }
        | AbstractOperation::PortWrite { .. }
        | AbstractOperation::IntegerConstant { .. }
        | AbstractOperation::IeeeFloatConstant { .. }
        | AbstractOperation::BooleanConstant { .. }
        | AbstractOperation::StructuralScalarFieldRead { .. }
        | AbstractOperation::StructuralCase { .. }
        | AbstractOperation::ReturnUnit { .. }
        | AbstractOperation::ReturnStructural { .. }
        | AbstractOperation::EstablishAccessReference { .. }
        | AbstractOperation::UpgradeMutability { .. }
        | AbstractOperation::EstablishReference { .. }
        | AbstractOperation::ReleaseReference { .. }
        | AbstractOperation::EliminateEmpty { .. }
        | AbstractOperation::Crash { .. } => {}
    }
}

fn sub_val(v: &mut ValueId, map: &FlatMap<ValueId, ValueId>) {
    if let Some(&mapped) = map.get(v) {
        *v = mapped;
    }
}

fn sub_place(place: &mut PlaceId, place_map: &FlatMap<PlaceId, PlaceTarget>) {
    if let Some(target) = place_map.get(place) {
        *place = target.place;
    }
}

fn sub_arg(arg: &mut StructuralArgument, place_map: &FlatMap<PlaceId, PlaceTarget>) {
    sub_place(&mut arg.place, place_map);
}

fn sub_byte_sequence_operand(
    operand: &mut ByteSequenceOperand,
    val_map: &FlatMap<ValueId, ValueId>,
    place_map: &FlatMap<PlaceId, PlaceTarget>,
) {
    match operand {
        ByteSequenceOperand::Whole { source, length }
        | ByteSequenceOperand::Field { source, length, .. } => {
            sub_arg(source, place_map);
            sub_val(length, val_map);
        }
    }
}

fn sub_cleanup_actions(
    actions: &mut [TerminalAffineCleanupAction],
    place_map: &FlatMap<PlaceId, PlaceTarget>,
) {
    for action in actions {
        match action {
            TerminalAffineCleanupAction::DiscardRoot(place)
            | TerminalAffineCleanupAction::RetireHome(place) => sub_place(place, place_map),
            TerminalAffineCleanupAction::DiscardResidual(discard) => {
                sub_place(&mut discard.place, place_map);
            }
            TerminalAffineCleanupAction::InvokeOwned(cleanup) => {
                sub_arg(&mut cleanup.subject, place_map);
            }
        }
    }
}

fn sub_store_destination(
    destination: &mut StructuralScalarStoreDestination,
    place_map: &FlatMap<PlaceId, PlaceTarget>,
) -> bool {
    match destination {
        StructuralScalarStoreDestination::Parameter(param) => {
            if let Some(target) = place_map.get(&param.place) {
                if let Some(decl) = &target.param_decl {
                    *param = decl.clone();
                } else {
                    return false;
                }
            }
            true
        }
        StructuralScalarStoreDestination::OwnedResult { .. } => true,
        StructuralScalarStoreDestination::OwnedBlockParameter { parameter, .. } => {
            !place_map.contains_key(&parameter.place)
        }
    }
}

fn can_substitute_store_destination(
    destination: &StructuralScalarStoreDestination,
    place_map: &FlatMap<PlaceId, PlaceTarget>,
) -> bool {
    match destination {
        StructuralScalarStoreDestination::Parameter(param) => place_map
            .get(&param.place)
            .is_none_or(|target| target.param_decl.is_some()),
        StructuralScalarStoreDestination::OwnedResult { .. } => true,
        StructuralScalarStoreDestination::OwnedBlockParameter { parameter, .. } => {
            !place_map.contains_key(&parameter.place)
        }
    }
}

fn can_substitute_surviving_ops(
    function: &AbstractFunction,
    eliminated_blocks: &FlatSet<BlockId>,
    l1: &CountedLoop,
    _val_map: &FlatMap<ValueId, ValueId>,
    place_map: &FlatMap<PlaceId, PlaceTarget>,
) -> bool {
    for block in &function.blocks {
        if block.block == l1.header
            || block.block == l1.body
            || eliminated_blocks.contains(&block.block)
        {
            continue;
        }
        for op in &block.operations {
            if let AbstractOperation::WriteOnlyPrimitiveStore { destination, .. }
            | AbstractOperation::StructuralScalarFieldStore { destination, .. }
            | AbstractOperation::StoreStructuralField { destination, .. }
            | AbstractOperation::MoveStructuralField {
                source: destination,
                ..
            } = op
                && !can_substitute_store_destination(destination, place_map)
            {
                return false;
            }
        }
    }
    true
}

fn substitute_op(
    op: &mut AbstractOperation,
    val_map: &FlatMap<ValueId, ValueId>,
    place_map: &FlatMap<PlaceId, PlaceTarget>,
) -> bool {
    op.for_each_runtime_index_mut(|idx| sub_val(idx, val_map));
    match op {
        AbstractOperation::IntegerConstant {
            observed: Some(obs),
            ..
        } => {
            sub_arg(obs, place_map);
        }
        AbstractOperation::IntegerConstant { observed: None, .. }
        | AbstractOperation::BooleanConstant { .. }
        | AbstractOperation::IeeeFloatConstant { .. }
        | AbstractOperation::EstablishNativeCodeLayout { .. }
        | AbstractOperation::MachineAddress { .. }
        | AbstractOperation::ReadSegmentSelector { .. }
        | AbstractOperation::ReadTaskRegister { .. }
        | AbstractOperation::EstablishByteSequenceLiteral { .. }
        | AbstractOperation::EstablishTrivialAffineLocal { .. }
        | AbstractOperation::EstablishZeroedStructural { .. }
        | AbstractOperation::EstablishStructuralLocal { .. }
        | AbstractOperation::SelectMachine { .. }
        | AbstractOperation::PortWrite { .. }
        | AbstractOperation::Crash { .. } => {}
        AbstractOperation::BooleanNot { operand, .. }
        | AbstractOperation::IntegerBitwiseNot { operand, .. }
        | AbstractOperation::IntegerBitOp { operand, .. }
        | AbstractOperation::IntegerWiden { operand, .. }
        | AbstractOperation::IntegerExactCast { operand, .. }
        | AbstractOperation::ScalarRepresentationView { operand, .. } => sub_val(operand, val_map),
        AbstractOperation::BooleanEqual { left, right, .. }
        | AbstractOperation::IntegerEqual { left, right, .. }
        | AbstractOperation::IntegerLessThan { left, right, .. }
        | AbstractOperation::IntegerLessOrEqual { left, right, .. }
        | AbstractOperation::IntegerBitwiseAnd { left, right, .. }
        | AbstractOperation::IntegerBitwiseOr { left, right, .. }
        | AbstractOperation::IntegerBitwiseXor { left, right, .. }
        | AbstractOperation::IntegerArithmetic { left, right, .. }
        | AbstractOperation::IeeeFloatCompare { left, right, .. } => {
            sub_val(left, val_map);
            sub_val(right, val_map);
        }
        AbstractOperation::IntegerShift { value, count, .. } => {
            sub_val(value, val_map);
            sub_val(count, val_map);
        }
        AbstractOperation::TrappingInteger { operation, .. } => {
            operation.map_operands(&mut |value| val_map.get(&value).copied().unwrap_or(value));
        }
        AbstractOperation::FloatResultPolicy { policy, .. } => {
            policy.map_operands(&mut |value| val_map.get(&value).copied().unwrap_or(value));
        }
        AbstractOperation::NearestIeeeFloatFusedMultiplyAdd {
            left,
            right,
            addend,
            ..
        } => {
            sub_val(left, val_map);
            sub_val(right, val_map);
            sub_val(addend, val_map);
        }
        AbstractOperation::EstablishActivationClaim { committed, .. } => {
            sub_val(committed, val_map);
        }
        AbstractOperation::ReleaseActivationClaim { source, .. }
        | AbstractOperation::GlobalDescriptorTable { source, .. }
        | AbstractOperation::FxState { source, .. }
        | AbstractOperation::MoveStructuralValue { source, .. }
        | AbstractOperation::PackedIntegerUnary { source, .. }
        | AbstractOperation::PackedFloatUnary { source, .. }
        | AbstractOperation::EstablishAccessReference { source, .. }
        | AbstractOperation::UpgradeMutability { source, .. }
        | AbstractOperation::EstablishReference { source, .. } => sub_arg(source, place_map),
        AbstractOperation::SplitActivationClaim {
            source,
            committed_at,
            ..
        } => {
            sub_arg(source, place_map);
            sub_val(committed_at, val_map);
        }
        AbstractOperation::MergeActivationClaim { lower, upper, .. } => {
            sub_arg(lower, place_map);
            sub_arg(upper, place_map);
        }
        AbstractOperation::ActivateTaskRegister {
            gdt,
            task_state,
            selector,
            scratch,
            ..
        } => {
            sub_arg(gdt, place_map);
            sub_arg(task_state, place_map);
            sub_val(selector, val_map);
            sub_arg(scratch, place_map);
        }
        AbstractOperation::ReloadSegmentDescriptors {
            gdt,
            selector,
            scratch,
            ..
        } => {
            sub_arg(gdt, place_map);
            sub_val(selector, val_map);
            sub_arg(scratch, place_map);
        }
        AbstractOperation::EstablishScalarArray { elements, .. } => {
            for element in elements {
                sub_val(element, val_map);
            }
        }
        AbstractOperation::EstablishStructuralArray { elements, .. } => {
            for element in elements {
                sub_arg(element, place_map);
            }
        }
        AbstractOperation::EstablishPrimitiveLocal { value, .. } => {
            sub_val(&mut value.value, val_map);
        }
        AbstractOperation::PrimitiveLocalStore {
            destination, value, ..
        } => {
            sub_place(destination, place_map);
            sub_val(&mut value.value, val_map);
        }
        AbstractOperation::DecomposeStructuralValue { subject, .. } => sub_arg(subject, place_map),
        AbstractOperation::TransformContent {
            source, parents, ..
        } => {
            sub_arg(source, place_map);
            for parent in parents {
                sub_arg(parent, place_map);
            }
        }
        AbstractOperation::PackedIntegerBinary { left, right, .. }
        | AbstractOperation::PackedFloatBinary { left, right, .. } => {
            sub_arg(left, place_map);
            sub_arg(right, place_map);
        }
        AbstractOperation::PackedIntegerTernary { a, b, c, .. }
        | AbstractOperation::PackedFloatTernary { a, b, c, .. } => {
            sub_arg(a, place_map);
            sub_arg(b, place_map);
            sub_arg(c, place_map);
        }
        AbstractOperation::Call { arguments, .. } => {
            for argument in arguments {
                sub_val(argument, val_map);
            }
        }
        AbstractOperation::CallStructural {
            callee,
            arguments,
            structural_arguments,
            ..
        } => {
            for argument in arguments {
                sub_val(argument, val_map);
            }
            for argument in structural_arguments {
                sub_arg(argument, place_map);
            }
            if let AbstractCallTarget::Callable { callee, .. } = callee {
                sub_val(callee, val_map);
            }
        }
        AbstractOperation::BoundaryCall {
            arguments,
            structural_arguments,
            ..
        }
        | AbstractOperation::InvokeNoNormal {
            arguments,
            structural_arguments,
            ..
        }
        | AbstractOperation::ExternalCompletion {
            arguments,
            structural_arguments,
            ..
        } => {
            for argument in arguments {
                sub_val(argument, val_map);
            }
            for argument in structural_arguments {
                sub_arg(argument, place_map);
            }
        }
        AbstractOperation::ByteSequenceLength { source, .. }
        | AbstractOperation::ElementViewLength { source, .. } => {
            sub_arg(source, place_map);
        }
        AbstractOperation::EstablishElementView {
            destination,
            source,
            ..
        } => {
            sub_place(destination, place_map);
            sub_arg(source, place_map);
        }
        AbstractOperation::ByteSequenceRead {
            source,
            index,
            length,
            ..
        }
        | AbstractOperation::ElementViewRead {
            source,
            index,
            length,
            ..
        } => {
            sub_arg(source, place_map);
            sub_val(index, val_map);
            sub_val(length, val_map);
        }
        AbstractOperation::ByteSequenceSubslice {
            source,
            start,
            end,
            length,
            ..
        }
        | AbstractOperation::ElementViewSubslice {
            source,
            start,
            end,
            length,
            ..
        } => {
            sub_arg(source, place_map);
            sub_val(start, val_map);
            sub_val(end, val_map);
            sub_val(length, val_map);
        }
        AbstractOperation::ElementViewFixedArray { source, length, .. } => {
            sub_arg(source, place_map);
            sub_val(length, val_map);
        }
        AbstractOperation::ByteSequencePredicate { operand, .. } => {
            sub_byte_sequence_operand(operand, val_map, place_map);
        }
        AbstractOperation::ByteSequenceEqual { left, right, .. }
        | AbstractOperation::EstablishByteSequenceConcatenation { left, right, .. } => {
            sub_byte_sequence_operand(left, val_map, place_map);
            sub_byte_sequence_operand(right, val_map, place_map);
        }
        AbstractOperation::ByteSequenceWrite {
            destination,
            index,
            value,
            length,
            ..
        }
        | AbstractOperation::ElementViewWrite {
            destination,
            index,
            value,
            length,
            ..
        } => {
            sub_arg(destination, place_map);
            sub_val(index, val_map);
            sub_val(value, val_map);
            sub_val(length, val_map);
        }
        AbstractOperation::StructuralByteSequenceFieldByteStore {
            destination,
            index,
            value,
            length,
            ..
        } => {
            sub_place(destination, place_map);
            sub_val(index, val_map);
            sub_val(value, val_map);
            sub_val(length, val_map);
        }
        AbstractOperation::ByteSequenceStore {
            destination,
            source,
            length,
            ..
        }
        | AbstractOperation::StructuralByteSequenceFieldStore {
            destination,
            source,
            length,
            ..
        } => {
            sub_place(destination, place_map);
            sub_place(source, place_map);
            sub_val(length, val_map);
        }
        AbstractOperation::StructuralByteViewFieldStore {
            destination,
            source,
            ..
        } => {
            sub_place(destination, place_map);
            sub_place(source, place_map);
        }
        AbstractOperation::StructuralByteSequenceFieldRead {
            source,
            index,
            length,
            ..
        } => {
            sub_place(source, place_map);
            sub_val(index, val_map);
            sub_val(length, val_map);
        }
        AbstractOperation::PrimitiveScalarRead { source, .. }
        | AbstractOperation::ObserveStorageLocation { source, .. }
        | AbstractOperation::StructuralCaseMembership { source, .. }
        | AbstractOperation::StructuralByteSequenceFieldLength { source, .. }
        | AbstractOperation::StructuralLeafCopy { source, .. }
        | AbstractOperation::StructuralScalarFieldRead { source, .. }
        | AbstractOperation::ReleaseReference { source, .. }
        | AbstractOperation::EliminateEmpty { source, .. } => {
            sub_place(source, place_map);
        }
        AbstractOperation::WriteOnlyPrimitiveStore {
            destination, value, ..
        }
        | AbstractOperation::StructuralScalarFieldStore {
            destination, value, ..
        } => {
            sub_val(&mut value.value, val_map);
            if !sub_store_destination(destination, place_map) {
                return false;
            }
        }
        AbstractOperation::MoveStructuralField { source, .. } => {
            if !sub_store_destination(source, place_map) {
                return false;
            }
        }
        AbstractOperation::StoreStructuralField {
            destination, value, ..
        } => {
            sub_arg(value, place_map);
            if !sub_store_destination(destination, place_map) {
                return false;
            }
        }
        AbstractOperation::EstablishCase { fields, .. }
        | AbstractOperation::EstablishRecord { fields, .. } => {
            for field in fields {
                match &mut field.value {
                    RecordFieldValue::PendingScalar { value }
                    | RecordFieldValue::Scalar { value, .. } => sub_val(value, val_map),
                    RecordFieldValue::Structural(arg) => sub_arg(arg, place_map),
                    RecordFieldValue::Uninitialized => {}
                }
            }
        }
        AbstractOperation::AtomicEvent { event, .. } => match event {
            AbstractAtomicEvent::Load { location, .. } => {
                sub_place(&mut location.root, place_map);
            }
            AbstractAtomicEvent::Store {
                location, value, ..
            }
            | AbstractAtomicEvent::Swap {
                location, value, ..
            } => {
                sub_place(&mut location.root, place_map);
                sub_val(value, val_map);
            }
            AbstractAtomicEvent::ReadModifyWrite {
                location, operand, ..
            } => {
                sub_place(&mut location.root, place_map);
                sub_val(operand, val_map);
            }
            AbstractAtomicEvent::CompareExchange {
                location,
                expected,
                replacement,
                ..
            }
            | AbstractAtomicEvent::CompareExchangeOnce {
                location,
                expected,
                replacement,
                ..
            } => {
                sub_place(&mut location.root, place_map);
                sub_val(expected, val_map);
                sub_val(replacement, val_map);
            }
            AbstractAtomicEvent::Fence { .. } => {}
        },
        AbstractOperation::RegisterAccess { event, .. } => match event {
            RegisterAccessEvent::PrefetchRead { source, .. } => sub_place(source, place_map),
            RegisterAccessEvent::Write { value, .. } => sub_val(value, val_map),
            RegisterAccessEvent::PortRead { port }
            | RegisterAccessEvent::PortRead16 { port }
            | RegisterAccessEvent::PortRead32 { port } => sub_val(port, val_map),
            RegisterAccessEvent::PortWrite { port, value }
            | RegisterAccessEvent::PortWrite16 { port, value }
            | RegisterAccessEvent::PortWrite32 { port, value } => {
                sub_val(port, val_map);
                sub_val(value, val_map);
            }
            RegisterAccessEvent::ModelSpecificRead { index }
            | RegisterAccessEvent::ModelSpecificEntryWrite { index, .. } => {
                sub_val(index, val_map);
            }
            RegisterAccessEvent::ModelSpecificWrite { index, value } => {
                sub_val(index, val_map);
                sub_val(value, val_map);
            }
            RegisterAccessEvent::CpuPause
            | RegisterAccessEvent::ProcessorHalt
            | RegisterAccessEvent::SwapGsBase
            | RegisterAccessEvent::SoftwareInterrupt { .. }
            | RegisterAccessEvent::MemoryFence { .. }
            | RegisterAccessEvent::InterruptControl { .. }
            | RegisterAccessEvent::Read { .. }
            | RegisterAccessEvent::CpuFeatureProbe(_)
            | RegisterAccessEvent::TimeStampCounterRead => {}
        },
        AbstractOperation::BorrowAt {
            address,
            element_count,
            ..
        } => {
            sub_val(address, val_map);
            if let Some(count) = element_count {
                sub_val(count, val_map);
            }
        }
        AbstractOperation::PrivilegeExit {
            operands,
            restored_registers,
            ..
        } => {
            for operand in operands {
                sub_val(operand, val_map);
            }
            if let Some(restored) = restored_registers {
                sub_arg(restored, place_map);
            }
        }
        AbstractOperation::Jump {
            bindings,
            structural_bindings,
            cleanup_actions,
            ..
        } => {
            for b in bindings {
                sub_val(&mut b.argument, val_map);
            }
            for sb in structural_bindings {
                sub_arg(&mut sb.argument, place_map);
            }
            sub_cleanup_actions(cleanup_actions, place_map);
        }
        AbstractOperation::Conditional {
            condition,
            when_true,
            when_false,
        } => {
            sub_val(condition, val_map);
            for succ in [when_true, when_false] {
                for b in &mut succ.bindings {
                    sub_val(&mut b.argument, val_map);
                }
                for sb in &mut succ.structural_bindings {
                    sub_arg(&mut sb.argument, place_map);
                }
                sub_cleanup_actions(&mut succ.cleanup_actions, place_map);
            }
        }
        AbstractOperation::StructuralCase { source, cases, .. } => {
            sub_place(source, place_map);
            for case in cases {
                for sb in &mut case.structural_bindings {
                    sub_arg(&mut sb.argument, place_map);
                }
                sub_cleanup_actions(&mut case.cleanup_actions, place_map);
            }
        }
        AbstractOperation::Return {
            value,
            cleanup_actions,
            ..
        } => {
            sub_val(value, val_map);
            sub_cleanup_actions(cleanup_actions, place_map);
        }
        AbstractOperation::ReturnUnit {
            cleanup_actions, ..
        } => {
            sub_cleanup_actions(cleanup_actions, place_map);
        }
        AbstractOperation::ReturnStructural {
            source,
            cleanup_actions,
            ..
        } => {
            sub_place(source, place_map);
            sub_cleanup_actions(cleanup_actions, place_map);
        }
    }
    true
}

/// Fuse tail-chained unit-stride `0..n` counted-loop machines across a lowered
/// `AbstractOperationPlan`'s functions.
///
/// In Omega, loops are authored as mutually-recursive state machines. Two
/// consecutive counted loops `L1` and `L2` lower to two `AbstractFunction`s
/// where `L1`'s exit block tail-calls `L2(..., n, 0)` and immediately returns
/// `Unit`. When every reachable call site of `L1` starts at `0`, `L1` and `L2`
/// iterate over the exact same `0..n` range with unit stride `+1`, and all
/// cross-loop memory dependencies are same-index (`i`), we fuse `L2`'s loop
/// body directly into `L1`'s loop body, forward same-index `tmp[i]` reads in
/// SSA, and remove the tail call to `L2`.
pub(crate) fn fuse_tail_chained_loop_machines(
    functions: &mut [AbstractFunction],
    entry: MachineId,
    exposed_machines: &[MachineId],
) -> usize {
    if functions.len() < 2 {
        return 0;
    }
    let max_rounds = functions.len();
    let mut fused = 0;
    for _ in 0..max_rounds {
        let Some(plan) = find_fusable_tail_chain(functions, entry, exposed_machines) else {
            break;
        };
        apply_tail_chain_fusion(functions, plan);
        fused += 1;
    }
    fused
}

#[derive(Debug, Clone)]
enum MachineLoopExit {
    ReturnUnit,
    TailCall {
        exit_block: BlockId,
        call_index: usize,
        callee: MachineId,
        arguments: Vec<ValueId>,
        structural_arguments: Vec<StructuralArgument>,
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
    cloned_b2_ops: Vec<AbstractOperation>, // Remapped `L2` body ops with fresh `OperationId`s and `ValueId`s.
}

fn is_only_retire_home(actions: &[TerminalAffineCleanupAction]) -> bool {
    actions
        .iter()
        .all(|a| matches!(a, TerminalAffineCleanupAction::RetireHome(_)))
}

fn collect_reachable_and_address_taken(
    functions: &[AbstractFunction],
    entry: MachineId,
    exposed_machines: &[MachineId],
) -> Option<(arena::IdSet<MachineId>, arena::IdSet<MachineId>)> {
    let by_id: FlatMap<MachineId, &AbstractFunction> =
        functions.iter().map(|f| (f.machine, f)).collect();
    let mut address_taken = arena::IdSet::new();
    for &machine in exposed_machines {
        address_taken.insert(machine);
    }
    for f in functions {
        for op in f.operations() {
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "only address-taking and indirect-selection AbstractOperation variants expose machine targets"
            )]
            match op {
                AbstractOperation::MachineAddress { machine, .. }
                | AbstractOperation::EstablishNativeCodeLayout { machine, .. } => {
                    address_taken.insert(*machine);
                }
                AbstractOperation::RegisterAccess {
                    event: RegisterAccessEvent::ModelSpecificEntryWrite { target, .. },
                    ..
                } => {
                    address_taken.insert(*target);
                }
                AbstractOperation::SelectMachine { .. } => {
                    // A selector exposes every producer, so no pair can be fused.
                    return None;
                }
                _ => {}
            }
        }
    }
    let mut reachable = arena::IdSet::new();
    let mut worklist = Vec::with_capacity(1 + exposed_machines.len());
    worklist.push(entry);
    worklist.extend_from_slice(exposed_machines);
    while let Some(mid) = worklist.pop() {
        if !reachable.insert(mid) {
            continue;
        }
        if let Some(f) = by_id.get(&mid) {
            for op in f.operations() {
                if let Some(inv) = op.module_invocation()
                    && !reachable.contains(inv.callee)
                {
                    worklist.push(inv.callee);
                }
            }
        }
    }
    Some((reachable, address_taken))
}

fn recognize_single_loop_machine(function: &AbstractFunction) -> Option<SingleLoopMachine> {
    if function.result != AbstractFunctionResult::Unit || !function.block_entry_claims.is_empty() {
        return None;
    }
    let preds = build_predecessor_map(function);
    let consts = collect_integer_constants(function);

    // Entry block must jump directly to `header` with empty cleanup actions and pure ops only.
    let entry_block = function.block(function.entry)?;
    for op in &entry_block.operations[..entry_block.operations.len().saturating_sub(1)] {
        if !is_pure_header_op(op) {
            return None;
        }
    }
    let AbstractOperation::Jump {
        target: header_id,
        bindings: entry_bindings,
        structural_bindings: entry_struct_bindings,
        cleanup_actions: entry_cleanup,
        ..
    } = entry_block.operations.last()?
    else {
        return None;
    };
    if *header_id == function.entry || !entry_cleanup.is_empty() {
        return None;
    }

    // Header must have exactly 2 predecessors: entry and body.
    let header_preds = preds.get(header_id)?;
    if header_preds.len() != 2 {
        return None;
    }
    let header = function.block(*header_id)?;
    let AbstractOperation::Conditional {
        condition,
        when_true,
        when_false,
    } = header.operations.last()?
    else {
        return None;
    };
    if !is_only_retire_home(&when_true.cleanup_actions)
        || !is_only_retire_home(&when_false.cleanup_actions)
    {
        return None;
    }

    // Check header ops: pure + IntegerLessThan { left: iv_header, right: bound_header }.
    let mut iv_header = None;
    let mut bound_header = None;
    for op in &header.operations[..header.operations.len() - 1] {
        if !is_pure_header_op(op) {
            return None;
        }
        if let AbstractOperation::IntegerLessThan {
            result,
            left,
            right,
            ..
        } = op
            && *result == *condition
        {
            iv_header = Some(*left);
            bound_header = Some(*right);
        }
    }
    let iv_header = iv_header?;
    let bound_header = bound_header?;
    let iv_param = header.parameters.iter().find(|p| p.value == iv_header)?;
    let ScalarType::Integer(iv_type) = iv_param.scalar_type else {
        return None;
    };

    // Resolve `when_true`: either directly to `body` or via a leaf-copy trampoline `T -> body`.
    let (body_id, h_to_b_scalar, h_to_b_place, tramp_leaf_copies) = {
        let target_blk = function.block(when_true.target)?;
        if preds
            .get(&target_blk.block)
            .is_some_and(|p| p == &[*header_id])
            && let Some(AbstractOperation::Jump {
                target: next_target,
                bindings,
                structural_bindings,
                cleanup_actions,
                ..
            }) = target_blk.operations.last()
            && *next_target != *header_id
            && is_only_retire_home(cleanup_actions)
            && target_blk.operations[..target_blk.operations.len() - 1]
                .iter()
                .all(|op| {
                    matches!(
                        op,
                        AbstractOperation::StructuralLeafCopy {
                            path: StructuralCopyPath::Ordinary(p),
                            ..
                        } if p.is_empty()
                    )
                })
        {
            let mut copies = FlatMap::new();
            for op in &target_blk.operations[..target_blk.operations.len() - 1] {
                if let AbstractOperation::StructuralLeafCopy { result, source, .. } = op {
                    copies.insert(result.place, *source);
                }
            }
            let sb = map_place_bindings(structural_bindings)?;
            (*next_target, map_scalar_bindings(bindings), sb, copies)
        } else {
            (
                when_true.target,
                map_scalar_bindings(&when_true.bindings),
                map_place_bindings(&when_true.structural_bindings)?,
                FlatMap::new(),
            )
        }
    };

    // Body must be the other predecessor of header and jump back to header.
    if !header_preds.contains(&body_id) || body_id == function.entry || body_id == *header_id {
        return None;
    }
    let body = function.block(body_id)?;
    let AbstractOperation::Jump {
        target: back_target,
        bindings: back_bindings,
        structural_bindings: back_struct_bindings,
        cleanup_actions: back_cleanup,
        ..
    } = body.operations.last()?
    else {
        return None;
    };
    if *back_target != *header_id || !is_only_retire_home(back_cleanup) {
        return None;
    }

    // Track leaf copies inside body (used for shared-borrow descriptor forwarding on backedge).
    let mut body_leaf_copies = FlatMap::new();
    for op in &body.operations[..body.operations.len() - 1] {
        if let AbstractOperation::StructuralLeafCopy {
            result,
            source,
            path: StructuralCopyPath::Ordinary(p),
            ..
        } = op
            && p.is_empty()
        {
            body_leaf_copies.insert(result.place, *source);
            continue;
        }
        if !is_allowed_body_op(op) {
            return None;
        }
    }

    // Map entry scalar/structural bindings back to function parameter indices.
    let entry_scalar = map_scalar_bindings(entry_bindings);
    let entry_place = map_place_bindings(entry_struct_bindings)?;
    let back_scalar = map_scalar_bindings(back_bindings);
    let back_place = map_place_bindings(back_struct_bindings)?;

    let mut header_val_to_param_idx = FlatMap::new();
    let mut param_idx_to_body_val = FlatMap::new();
    for param in &header.parameters {
        let entry_arg = *entry_scalar.get(&param.value)?;
        let idx = function
            .parameters
            .iter()
            .position(|fp| fp.value == entry_arg)?;
        header_val_to_param_idx.insert(param.value, idx);
        let body_val = h_to_b_scalar
            .iter()
            .find_map(|(&bp, &arg)| (arg == param.value).then_some(bp))
            .unwrap_or(param.value);
        param_idx_to_body_val.insert(idx, body_val);
    }
    let iv_param_idx = *header_val_to_param_idx.get(&iv_header)?;
    let bound_param_idx = *header_val_to_param_idx.get(&bound_header)?;
    let iv_body = *param_idx_to_body_val.get(&iv_param_idx)?;

    // Verify `iv_next = iv_body + 1` and all other scalar header params are invariant.
    let iv_next = *back_scalar.get(&iv_header)?;
    let mut found_inc = false;
    for op in &body.operations[..body.operations.len() - 1] {
        if let AbstractOperation::IntegerArithmetic {
            result,
            scalar_type,
            arithmetic,
            left,
            right,
            ..
        } = op
            && *result == iv_next
            && *scalar_type == iv_type
            && arithmetic.operator() == IntegerArithmeticOperator::Add
            && (((*left == iv_body || *left == iv_header) && is_one_const(&consts, *right))
                || ((*right == iv_body || *right == iv_header) && is_one_const(&consts, *left)))
        {
            found_inc = true;
            break;
        }
    }
    if !found_inc {
        return None;
    }
    for param in &header.parameters {
        if param.value == iv_header {
            continue;
        }
        let back_arg = *back_scalar.get(&param.value)?;
        let resolved = h_to_b_scalar.get(&back_arg).copied().unwrap_or(back_arg);
        if resolved != param.value {
            return None;
        }
    }

    // Map structural parameters: func_param_idx <-> header_place <-> body_place.
    let mut struct_idx_to_header_place = FlatMap::new();
    let mut struct_idx_to_body_place = FlatMap::new();
    let mut place_to_struct_idx = FlatMap::new();
    for (idx, fp) in function.structural_parameters.iter().enumerate() {
        place_to_struct_idx.insert(fp.place, idx);
    }
    for hp in &header.structural_parameters {
        let entry_p = *entry_place.get(&hp.place)?;
        let idx = *place_to_struct_idx.get(&entry_p)?;
        if struct_idx_to_header_place.insert(idx, hp.place).is_some() {
            return None;
        }
        place_to_struct_idx.insert(hp.place, idx);
    }
    for (&dst_p, &src_p) in &tramp_leaf_copies {
        let idx = *place_to_struct_idx.get(&src_p)?;
        place_to_struct_idx.insert(dst_p, idx);
    }
    for (&bp, &arg_p) in &h_to_b_place {
        let idx = *place_to_struct_idx.get(&arg_p)?;
        if struct_idx_to_body_place.insert(idx, bp).is_some() {
            return None;
        }
        place_to_struct_idx.insert(bp, idx);
    }
    for (&dst_p, &src_p) in &body_leaf_copies {
        let idx = *place_to_struct_idx.get(&src_p)?;
        place_to_struct_idx.insert(dst_p, idx);
    }
    // Verify structural header params are loop-invariant on backedge.
    for hp in &header.structural_parameters {
        let back_p = *back_place.get(&hp.place)?;
        if place_to_struct_idx.get(&back_p) != place_to_struct_idx.get(&hp.place) {
            return None;
        }
    }

    // Walk the exit chain from `when_false.target` (up to 4 unique-predecessor pure blocks).
    let mut cur_id = when_false.target;
    let mut exit = None;
    for _ in 0..4 {
        let blk = function.block(cur_id)?;
        if cur_id == function.entry || cur_id == *header_id || cur_id == body_id {
            return None;
        }
        let blk_preds = preds.get(&cur_id)?;
        if blk_preds.len() != 1 {
            return None;
        }
        let ops = &blk.operations;
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "exit chain recognizer only admits Jump and ReturnUnit terminators"
        )]
        match ops.last()? {
            AbstractOperation::Jump {
                target,
                cleanup_actions,
                ..
            } if cleanup_actions.is_empty() => {
                for op in &ops[..ops.len() - 1] {
                    if !is_pure_header_op(op) {
                        return None;
                    }
                }
                cur_id = *target;
            }
            AbstractOperation::ReturnUnit {
                cleanup_actions, ..
            } if cleanup_actions.is_empty() => {
                let mut tail_call = None;
                for (i, op) in ops[..ops.len() - 1].iter().enumerate() {
                    if is_pure_header_op(op) {
                        continue;
                    }
                    if tail_call.is_none()
                        && let AbstractOperation::CallStructural {
                            callee: AbstractCallTarget::Machine(callee),
                            opening: None,
                            arguments,
                            structural_arguments,
                            claim_transfers,
                            result: AbstractStructuralCallResult::Unit,
                            crash_continuations,
                            ..
                        } = op
                        && claim_transfers.is_empty()
                        && crash_continuations.is_empty()
                    {
                        tail_call =
                            Some((i, *callee, arguments.clone(), structural_arguments.clone()));
                    } else {
                        return None;
                    }
                }
                exit = Some(match tail_call {
                    None => MachineLoopExit::ReturnUnit,
                    Some((call_index, callee, arguments, structural_arguments)) => {
                        MachineLoopExit::TailCall {
                            exit_block: cur_id,
                            call_index,
                            callee,
                            arguments,
                            structural_arguments,
                        }
                    }
                });
                break;
            }
            _ => return None,
        }
    }

    Some(SingleLoopMachine {
        body: body_id,
        iv_param_idx,
        bound_param_idx,
        iv_header,
        iv_body,
        iv_next,
        iv_type,
        bound_header,
        param_idx_to_body_val,
        header_val_to_param_idx,
        struct_idx_to_header_place,
        struct_idx_to_body_place,
        place_to_struct_idx,
        consts,
        exit: exit?,
    })
}

fn is_noop_return_unit_machine(function: &AbstractFunction) -> bool {
    function.result == AbstractFunctionResult::Unit
        && function.parameters.is_empty()
        && function.structural_parameters.is_empty()
        && function.block_entry_claims.is_empty()
        && function.blocks.len() == 1
        && function.blocks[0].operations.len() == 1
        && matches!(
            &function.blocks[0].operations[0],
            AbstractOperation::ReturnUnit { cleanup_actions, .. } if cleanup_actions.is_empty()
        )
}

fn allowed_body_op_place_mapped(
    op: &AbstractOperation,
    place_map: &FlatMap<PlaceId, PlaceTarget>,
) -> bool {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "only allowlisted body AbstractOperation variants are accepted; all other variants fail closed"
    )]
    match op {
        AbstractOperation::ByteSequenceLength { source, .. }
        | AbstractOperation::ElementViewLength { source, .. }
        | AbstractOperation::ByteSequenceRead { source, .. }
        | AbstractOperation::ElementViewRead { source, .. } => {
            place_map.contains_key(&source.place)
        }
        AbstractOperation::ByteSequenceWrite { destination, .. }
        | AbstractOperation::ElementViewWrite { destination, .. } => {
            place_map.contains_key(&destination.place)
        }
        AbstractOperation::PrimitiveScalarRead { source, .. } => place_map.contains_key(source),
        AbstractOperation::WriteOnlyPrimitiveStore { destination, .. } => match destination {
            StructuralScalarStoreDestination::Parameter(param) => {
                place_map.contains_key(&param.place)
            }
            StructuralScalarStoreDestination::OwnedResult { .. }
            | StructuralScalarStoreDestination::OwnedBlockParameter { .. } => false,
        },
        _ => is_pure_header_op(op),
    }
}

fn find_fusable_tail_chain(
    functions: &[AbstractFunction],
    entry: MachineId,
    exposed_machines: &[MachineId],
) -> Option<TailChainFusionPlan> {
    // A pair requires distinct unit machines with a jump into each loop.
    let mut candidates = functions.iter().filter(|function| {
        function.result == AbstractFunctionResult::Unit
            && function.block_entry_claims.is_empty()
            && matches!(
                function
                    .block(function.entry)
                    .and_then(|block| block.operations.last()),
                Some(AbstractOperation::Jump { .. })
            )
    });
    candidates.nth(1)?;
    let (reachable, address_taken) =
        collect_reachable_and_address_taken(functions, entry, exposed_machines)?;
    let noop_machines: FlatSet<MachineId> = functions
        .iter()
        .filter(|f| is_noop_return_unit_machine(f))
        .map(|f| f.machine)
        .collect();
    let mut loops: FlatMap<MachineId, (usize, SingleLoopMachine)> = FlatMap::new();
    for (idx, func) in functions.iter().enumerate() {
        if !reachable.contains(func.machine) {
            continue;
        }
        if let Some(slm) = recognize_single_loop_machine(func) {
            loops.insert(func.machine, (idx, slm));
        }
    }

    if loops.len() < 2 {
        return None;
    }
    // Only loop producers need a proof. Include calls from dormant functions,
    // just as for the original whole-module check. None means no caller.
    let mut zero_starts = vec![None; functions.len()];
    for caller in functions {
        let constants = std::cell::LazyCell::new(|| collect_integer_constants(caller));
        for invocation in caller
            .operations()
            .filter_map(AbstractOperation::module_invocation)
        {
            if let Some((position, producer)) = loops.get(&invocation.callee) {
                let starts_at_zero = invocation
                    .arguments
                    .get(producer.iv_param_idx)
                    .is_some_and(|&argument| is_zero_const(&constants, argument));
                *zero_starts[*position].get_or_insert(true) &= starts_at_zero;
            }
        }
    }

    for (&m1, (f1_idx, l1)) in &loops {
        if m1 == entry || address_taken.contains(m1) {
            continue;
        }
        let MachineLoopExit::TailCall {
            exit_block: f1_exit_block,
            call_index: f1_call_index,
            callee: m2,
            arguments: call_args,
            structural_arguments: call_struct_args,
        } = &l1.exit
        else {
            continue;
        };
        if *m2 == m1 {
            continue;
        }
        let Some(&(f2_idx, ref l2)) = loops.get(m2) else {
            continue;
        };
        let l2_exits_cleanly = match &l2.exit {
            MachineLoopExit::ReturnUnit => true,
            MachineLoopExit::TailCall {
                callee,
                arguments,
                structural_arguments,
                ..
            } => {
                arguments.is_empty()
                    && structural_arguments.is_empty()
                    && noop_machines.contains(callee)
            }
        };
        if !l2_exits_cleanly {
            continue;
        }
        if l1.iv_type != l2.iv_type {
            continue;
        }

        // Prove EVERY reachable call site to F1 starts `iv1` at 0.
        if zero_starts[*f1_idx] != Some(true) {
            continue;
        }

        // Prove the tail call to F2 starts `iv2` at 0 and uses the exact same bound `n`.
        let Some(&f2_init_arg) = call_args.get(l2.iv_param_idx) else {
            continue;
        };
        if !is_zero_const(&l1.consts, f2_init_arg) {
            continue;
        }
        let Some(&f2_bound_arg) = call_args.get(l2.bound_param_idx) else {
            continue;
        };
        if f2_bound_arg != l1.bound_header {
            continue;
        }

        // Map F2's structural param indices -> F1's canonical structural param indices (no aliasing!).
        let f1 = &functions[*f1_idx];
        let f2 = &functions[f2_idx];
        if call_struct_args.len() != f2.structural_parameters.len() {
            continue;
        }
        let mut f2_sidx_to_f1_sidx = FlatMap::new();
        let mut used_f1_sidx = FlatSet::new();
        let mut struct_map_ok = true;
        for (f2_sidx, arg) in call_struct_args.iter().enumerate() {
            if !arg.path.is_empty() {
                struct_map_ok = false;
                break;
            }
            let Some(&f1_sidx) = l1.place_to_struct_idx.get(&arg.place) else {
                struct_map_ok = false;
                break;
            };
            if !used_f1_sidx.insert(f1_sidx) {
                struct_map_ok = false;
                break;
            }
            f2_sidx_to_f1_sidx.insert(f2_sidx, f1_sidx);
        }
        if !struct_map_ok {
            continue;
        }

        // Map F2's scalar param indices -> F1's body ValueIds.
        if call_args.len() != f2.parameters.len() {
            continue;
        }
        let mut f2_pidx_to_header_val = FlatMap::new();
        for (&h2_val, &pidx) in &l2.header_val_to_param_idx {
            f2_pidx_to_header_val.insert(pidx, h2_val);
        }
        let mut f2_body_val_to_f1_body_val = FlatMap::new();
        let mut scalar_map_ok = true;
        for (f2_pidx, &f2_arg) in call_args.iter().enumerate() {
            let target_f1_val = if f2_pidx == l2.iv_param_idx {
                l1.iv_body
            } else if let Some(&f1_pidx) = l1.header_val_to_param_idx.get(&f2_arg)
                && f1_pidx != l1.iv_param_idx
                && let Some(&f1_bval) = l1.param_idx_to_body_val.get(&f1_pidx)
            {
                // Passing `l1.iv_header` (which equals the exit bound `n`, not the
                // per-iteration counter `0..n-1`) as a loop-invariant argument to L2
                // must be refused above via `f1_pidx != l1.iv_param_idx`.
                f1_bval
            } else {
                scalar_map_ok = false;
                break;
            };
            f2_body_val_to_f1_body_val.insert(f2.parameters[f2_pidx].value, target_f1_val);
            if let Some(&h2_val) = f2_pidx_to_header_val.get(&f2_pidx) {
                f2_body_val_to_f1_body_val.insert(h2_val, target_f1_val);
            }
            if let Some(&f2_bval) = l2.param_idx_to_body_val.get(&f2_pidx) {
                f2_body_val_to_f1_body_val.insert(f2_bval, target_f1_val);
            }
        }
        if !scalar_map_ok {
            continue;
        }

        // Collect memory accesses in F1.body and F2.body, using F1's canonical root PlaceId.
        let f1_b1 = f1.block(l1.body)?;
        let f2_b2 = f2.block(l2.body)?;
        let f1_resolve = |p: PlaceId| -> PlaceId {
            l1.place_to_struct_idx
                .get(&p)
                .map(|&sidx| f1.structural_parameters[sidx].place)
                .unwrap_or(p)
        };
        let f2_resolve = |p: PlaceId| -> PlaceId {
            l2.place_to_struct_idx
                .get(&p)
                .and_then(|sidx| f2_sidx_to_f1_sidx.get(sidx))
                .map(|&f1_sidx| f1.structural_parameters[f1_sidx].place)
                .unwrap_or(p)
        };

        let mut f1_scalar_types = FlatMap::new();
        for p in &f1.parameters {
            f1_scalar_types.insert(p.value, p.scalar_type);
        }
        for blk in &f1.blocks {
            for p in &blk.parameters {
                f1_scalar_types.insert(p.value, p.scalar_type);
            }
            for op in &blk.operations {
                if let Some((v, ty)) = defined_scalar_value_and_type(op) {
                    f1_scalar_types.insert(v, ty);
                }
            }
        }

        let mut b1_place_access_flags: FlatMap<PlaceId, u8> = FlatMap::new();
        let mut b1_last_write_at_iv: FlatMap<PlaceId, (ValueId, Option<ScalarType>)> =
            FlatMap::new();
        let mut access_ok = true;
        for op in &f1_b1.operations[..f1_b1.operations.len() - 1] {
            if matches!(op, AbstractOperation::StructuralLeafCopy { .. }) {
                continue;
            }
            let Some(acc_opt) = classify_memory_access(op, l1.iv_header, l1.iv_body, &f1_resolve)
            else {
                access_ok = false;
                break;
            };
            if let Some(acc) = acc_opt {
                if acc.kind == AccessKind::Write && acc.index == IndexKind::Iv {
                    if let Some((wval, wty)) = written_scalar_value(op, &f1_scalar_types) {
                        b1_last_write_at_iv.insert(acc.root_place, (wval, wty));
                    } else {
                        b1_last_write_at_iv.remove(&acc.root_place);
                    }
                } else if acc.kind == AccessKind::Write {
                    b1_last_write_at_iv.remove(&acc.root_place);
                }
                record_loop1_access_flags(&mut b1_place_access_flags, &acc);
            }
        }
        if !access_ok {
            continue;
        }

        // Strict fail-closed cross-loop dependence check in O((|B1| + |B2|) log P1).
        for op in &f2_b2.operations[..f2_b2.operations.len() - 1] {
            if matches!(op, AbstractOperation::StructuralLeafCopy { .. }) {
                continue;
            }
            let Some(acc_opt) = classify_memory_access(op, l2.iv_header, l2.iv_body, &f2_resolve)
            else {
                access_ok = false;
                break;
            };
            if let Some(acc) = acc_opt
                && loop2_access_has_dependence_conflict(&b1_place_access_flags, &acc)
            {
                access_ok = false;
                break;
            }
        }
        if !access_ok {
            continue;
        }

        // Build F2 place -> F1 body place map.
        let f1_place_decls = collect_structural_param_decls(f1);
        let mut place_map = FlatMap::new();
        for (&f2_p, &f2_sidx) in &l2.place_to_struct_idx {
            let Some(&f1_sidx) = f2_sidx_to_f1_sidx.get(&f2_sidx) else {
                continue;
            };
            let target_p = l1
                .struct_idx_to_body_place
                .get(&f1_sidx)
                .or_else(|| l1.struct_idx_to_header_place.get(&f1_sidx))
                .copied()
                .unwrap_or(f1.structural_parameters[f1_sidx].place);
            place_map.insert(
                f2_p,
                PlaceTarget {
                    place: target_p,
                    param_decl: f1_place_decls.get(&target_p).cloned(),
                },
            );
        }

        // Identify F2 ops to skip: StructuralLeafCopy, iv2_next, and SSA-forwarded reads.
        let mut skip_indices = FlatSet::new();
        let mut live_forwarded = b1_last_write_at_iv;
        let mut val_map = f2_body_val_to_f1_body_val;
        for (idx, op) in f2_b2.operations[..f2_b2.operations.len() - 1]
            .iter()
            .enumerate()
        {
            if matches!(op, AbstractOperation::StructuralLeafCopy { .. })
                || defined_scalar_value(op) == Some(l2.iv_next)
            {
                skip_indices.insert(idx);
                continue;
            }
            if let Some(Some(acc)) =
                classify_memory_access(op, l2.iv_header, l2.iv_body, &f2_resolve)
            {
                match acc.kind {
                    AccessKind::Read if acc.index == IndexKind::Iv => {
                        if let Some((fval, fty)) = live_forwarded.get(&acc.root_place).copied()
                            && let Some((rval, rty)) = read_scalar_result(op)
                            && fty.is_some_and(|t| t == rty)
                        {
                            val_map.insert(rval, fval);
                            skip_indices.insert(idx);
                        }
                    }
                    AccessKind::Write => {
                        live_forwarded.remove(&acc.root_place);
                    }
                    _ => {}
                }
            }
        }

        // Also skip dead pure ops in F2.body (like the constant `1` for `iv2 + 1`, or
        // `ByteSequenceLength` only used by an eliminated forwarded read).
        let mut live_vals_in_b2 = FlatSet::new();
        for (idx, op) in f2_b2.operations[..f2_b2.operations.len() - 1]
            .iter()
            .enumerate()
            .rev()
        {
            if skip_indices.contains(&idx) {
                continue;
            }
            if is_pure_header_op(op)
                && let Some(def) = defined_scalar_value(op)
                && !live_vals_in_b2.contains(&def)
            {
                skip_indices.insert(idx);
                continue;
            }
            visit_used_scalar_values(op, |v| {
                live_vals_in_b2.insert(v);
            });
        }

        // Allocate fresh ValueIds and OperationIds above F1's maxima.
        let mut next_val = max_value_id(f1) + 1;
        let mut next_op = max_operation_id(f1) + 1;
        let mut cloned_b2_ops = Vec::new();
        let mut clone_ok = true;
        for (idx, op) in f2_b2.operations[..f2_b2.operations.len() - 1]
            .iter()
            .enumerate()
        {
            if skip_indices.contains(&idx) {
                continue;
            }
            // Fail closed if any operand or place used by this F2 body op lacks an
            // explicit mapping into F1 (for instance, values defined in F2's entry/header
            // or a skipped `iv2_next`), so raw F2 IDs can never collide with F1 IDs.
            let mut all_operands_mapped = allowed_body_op_place_mapped(op, &place_map);
            visit_used_scalar_values(op, |operand| {
                if !val_map.contains_key(&operand) {
                    all_operands_mapped = false;
                }
            });
            if !all_operands_mapped {
                clone_ok = false;
                break;
            }
            let mut cloned = op.clone();
            if !substitute_op(&mut cloned, &val_map, &place_map) {
                clone_ok = false;
                break;
            }
            let new_op_id = OperationId::new(next_op)?;
            next_op += 1;
            set_operation_id(&mut cloned, new_op_id);
            if let Some(old_def) = defined_scalar_value(&cloned) {
                let new_val = ValueId::new(next_val)?;
                next_val += 1;
                set_defined_scalar_value(&mut cloned, new_val);
                val_map.insert(old_def, new_val);
            }
            cloned_b2_ops.push(cloned);
        }
        if !clone_ok {
            continue;
        }

        return Some(TailChainFusionPlan {
            f1_index: *f1_idx,
            f1_body: l1.body,
            f1_exit_block: *f1_exit_block,
            f1_call_index: *f1_call_index,
            cloned_b2_ops,
        });
    }

    None
}

fn apply_tail_chain_fusion(functions: &mut [AbstractFunction], plan: TailChainFusionPlan) {
    let f1 = &mut functions[plan.f1_index];
    // 1. Append cloned B2 ops into F1's loop body before its backedge Jump.
    if let Ok(b1_idx) = f1.blocks.binary_search_by_key(&plan.f1_body, |b| b.block) {
        let ops = &mut f1.blocks[b1_idx].operations;
        let term = ops.pop().expect("F1 body has terminator");
        ops.extend(plan.cloned_b2_ops);
        ops.push(term);
    }
    // 2. Remove the tail call to F2 from F1's exit block.
    if let Ok(exit_idx) = f1
        .blocks
        .binary_search_by_key(&plan.f1_exit_block, |b| b.block)
    {
        f1.blocks[exit_idx].operations.remove(plan.f1_call_index);
    }
}

fn max_value_id(function: &AbstractFunction) -> u64 {
    let mut max = 0u64;
    for p in &function.parameters {
        max = max.max(p.value.get());
    }
    for blk in &function.blocks {
        for p in &blk.parameters {
            max = max.max(p.value.get());
        }
        for op in &blk.operations {
            if let Some(v) = defined_scalar_value(op) {
                max = max.max(v.get());
            }
        }
    }
    max
}

fn max_operation_id(function: &AbstractFunction) -> u64 {
    function
        .operations()
        .filter_map(AbstractOperation::psi_operation)
        .map(OperationId::get)
        .max()
        .unwrap_or(0)
}

fn set_operation_id(op: &mut AbstractOperation, id: OperationId) {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "only called on is_allowed_body_op operations cloned during tail-chained loop fusion"
    )]
    match op {
        AbstractOperation::IntegerConstant { psi_operation, .. }
        | AbstractOperation::BooleanConstant { psi_operation, .. }
        | AbstractOperation::IeeeFloatConstant { psi_operation, .. }
        | AbstractOperation::ByteSequenceLength { psi_operation, .. }
        | AbstractOperation::ElementViewLength { psi_operation, .. }
        | AbstractOperation::ByteSequenceRead { psi_operation, .. }
        | AbstractOperation::ByteSequenceWrite { psi_operation, .. }
        | AbstractOperation::ElementViewRead { psi_operation, .. }
        | AbstractOperation::ElementViewWrite { psi_operation, .. }
        | AbstractOperation::PrimitiveScalarRead { psi_operation, .. }
        | AbstractOperation::WriteOnlyPrimitiveStore { psi_operation, .. }
        | AbstractOperation::IntegerEqual { psi_operation, .. }
        | AbstractOperation::IntegerLessThan { psi_operation, .. }
        | AbstractOperation::IntegerLessOrEqual { psi_operation, .. }
        | AbstractOperation::BooleanNot { psi_operation, .. }
        | AbstractOperation::BooleanEqual { psi_operation, .. }
        | AbstractOperation::IntegerWiden { psi_operation, .. }
        | AbstractOperation::IntegerBitwiseNot { psi_operation, .. }
        | AbstractOperation::IntegerBitOp { psi_operation, .. }
        | AbstractOperation::IntegerBitwiseAnd { psi_operation, .. }
        | AbstractOperation::IntegerBitwiseOr { psi_operation, .. }
        | AbstractOperation::IntegerBitwiseXor { psi_operation, .. }
        | AbstractOperation::IntegerShift { psi_operation, .. }
        | AbstractOperation::IntegerArithmetic { psi_operation, .. } => *psi_operation = id,
        _ => {}
    }
}

fn set_defined_scalar_value(op: &mut AbstractOperation, new_val: ValueId) {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "only called on is_allowed_body_op operations cloned during tail-chained loop fusion"
    )]
    match op {
        AbstractOperation::IntegerConstant { result, .. }
        | AbstractOperation::BooleanConstant { result, .. }
        | AbstractOperation::IeeeFloatConstant { result, .. }
        | AbstractOperation::IntegerEqual { result, .. }
        | AbstractOperation::IntegerLessThan { result, .. }
        | AbstractOperation::IntegerLessOrEqual { result, .. }
        | AbstractOperation::BooleanNot { result, .. }
        | AbstractOperation::BooleanEqual { result, .. }
        | AbstractOperation::IntegerWiden { result, .. }
        | AbstractOperation::IntegerBitwiseNot { result, .. }
        | AbstractOperation::IntegerBitOp { result, .. }
        | AbstractOperation::IntegerBitwiseAnd { result, .. }
        | AbstractOperation::IntegerBitwiseOr { result, .. }
        | AbstractOperation::IntegerBitwiseXor { result, .. }
        | AbstractOperation::IntegerShift { result, .. }
        | AbstractOperation::IntegerArithmetic { result, .. } => *result = new_val,
        AbstractOperation::ByteSequenceLength { result, .. }
        | AbstractOperation::ElementViewLength { result, .. }
        | AbstractOperation::ByteSequenceRead { result, .. }
        | AbstractOperation::ElementViewRead { result, .. }
        | AbstractOperation::PrimitiveScalarRead { result, .. } => result.value = new_val,
        _ => {}
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use abstract_operations::{
        AbstractBlock, AbstractFunctionResult, AbstractParameter, AbstractResult,
        IntegerArithmetic, IntegerOverflowPolicy,
    };
    use semantic_vocabulary::{EdgeId, MachineId, ObligationId, OperationId};
    use terminal_psi::{StructuralAccess, StructuralMultiplicity};

    fn wrap_arith(op: IntegerArithmeticOperator) -> IntegerArithmetic {
        IntegerArithmetic::new(IntegerOverflowPolicy::Wrapping, op, None).unwrap()
    }

    fn val(n: u64) -> ValueId {
        ValueId::new(n).unwrap()
    }
    fn blk(n: u64) -> BlockId {
        BlockId::new(n).unwrap()
    }
    fn op_id(n: u64) -> OperationId {
        OperationId::new(n).unwrap()
    }
    fn edge(n: u64) -> EdgeId {
        EdgeId::new(n).unwrap()
    }
    fn place(n: u64) -> PlaceId {
        PlaceId::new(n).unwrap()
    }
    fn obl(n: u64) -> ObligationId {
        ObligationId::new(n).unwrap()
    }
    fn u64_int() -> IntegerType {
        IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64).unwrap()
    }
    fn u8_int() -> IntegerType {
        IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 8).unwrap()
    }
    fn u64_ty() -> ScalarType {
        ScalarType::Integer(u64_int())
    }
    fn u8_ty() -> ScalarType {
        ScalarType::Integer(u8_int())
    }
    fn whole_arg(p: PlaceId) -> StructuralArgument {
        StructuralArgument {
            place: p,
            path: Vec::new(),
            access: StructuralAccess::SharedBorrow,
        }
    }
    fn param_decl(
        p: PlaceId,
        pos: u32,
        access: StructuralAccess,
    ) -> StructuralParameterDeclaration {
        StructuralParameterDeclaration {
            position: pos,
            place: p,
            structural_type: semantic_vocabulary::StructuralTypeId::new(1).unwrap(),
            access,
            multiplicity: StructuralMultiplicity::Unrestricted,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
            additional_input_qualifications: Vec::new(),
        }
    }

    /// Build a two-loop function:
    ///   L1: for i in 0..n { tmp[i] = a[i] +% b[i]; }
    ///   L2: for j in 0..n { dst[j] = tmp[j_read] *% 2; }
    /// where `shift_l2_read` controls whether `j_read` is `j` (false) or `j + 1` (true),
    /// `shift_sub` controls `j - 1` when `shift_l2_read` is true, and `different_bound`
    /// uses `m` instead of `n` for L2.
    fn build_two_loop_function(
        shift_l2_read: bool,
        shift_sub: bool,
        different_bound: bool,
        direct_adjacency: bool,
    ) -> AbstractFunction {
        // Function params: v1 = n, v2 = m
        // Structural params: p1 = a, p2 = b, p3 = tmp, p4 = dst
        let v_n = val(1);
        let v_m = val(2);
        let v_zero1 = val(3);
        let v_iv1 = val(4);
        let v_cond1 = val(5);
        let v_a = val(6);
        let v_b = val(7);
        let v_sum = val(8);
        let v_one1 = val(9);
        let v_iv1_next = val(10);
        let v_zero2 = val(11);
        let v_iv2 = val(12);
        let v_cond2 = val(13);
        let v_tmp = val(14);
        let v_two = val(15);
        let v_prod = val(16);
        let v_one2 = val(17);
        let v_iv2_next = val(18);
        let v_shifted = val(19);
        let v_shift_one = val(20);

        let p_a = place(1);
        let p_b = place(2);
        let p_tmp = place(3);
        let p_dst = place(4);

        let b_entry = blk(1);
        let b_h1 = blk(2);
        let b_b1 = blk(3);
        let b_bridge = blk(4);
        let b_h2 = blk(5);
        let b_b2 = blk(6);
        let b_exit = blk(7);

        let mut entry_ops = vec![AbstractOperation::IntegerConstant {
            psi_operation: op_id(1),
            observed: None,
            result: v_zero1,
            scalar_type: u64_ty(),
            value: IntegerValue::Unsigned(0),
        }];
        if direct_adjacency {
            entry_ops.push(AbstractOperation::IntegerConstant {
                psi_operation: op_id(2),
                observed: None,
                result: v_zero2,
                scalar_type: u64_ty(),
                value: IntegerValue::Unsigned(0),
            });
        }
        entry_ops.push(AbstractOperation::Jump {
            psi_edge: edge(1),
            target: b_h1,
            bindings: vec![ValueBinding {
                parameter: v_iv1,
                argument: v_zero1,
                scalar_type: u64_ty(),
            }],
            structural_bindings: Vec::new(),
            cleanup_actions: Vec::new(),
        });

        let h1_when_false = if direct_adjacency {
            AbstractSuccessor {
                psi_edge: edge(3),
                target: b_h2,
                bindings: vec![ValueBinding {
                    parameter: v_iv2,
                    argument: v_zero2,
                    scalar_type: u64_ty(),
                }],
                structural_bindings: Vec::new(),
                cleanup_actions: Vec::new(),
            }
        } else {
            AbstractSuccessor {
                psi_edge: edge(3),
                target: b_bridge,
                bindings: Vec::new(),
                structural_bindings: Vec::new(),
                cleanup_actions: Vec::new(),
            }
        };

        let h1 = AbstractBlock {
            block: b_h1,
            structural_parameters: Vec::new(),
            parameters: vec![AbstractParameter {
                value: v_iv1,
                scalar_type: u64_ty(),
            }],
            operations: vec![
                AbstractOperation::IntegerLessThan {
                    result_type: semantic_vocabulary::ScalarType::Boolean,
                    psi_operation: op_id(3),
                    result: v_cond1,
                    left: v_iv1,
                    right: v_n,
                },
                AbstractOperation::Conditional {
                    condition: v_cond1,
                    when_true: AbstractSuccessor {
                        psi_edge: edge(2),
                        target: b_b1,
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        cleanup_actions: Vec::new(),
                    },
                    when_false: h1_when_false,
                },
            ],
        };

        let b1 = AbstractBlock {
            block: b_b1,
            structural_parameters: Vec::new(),
            parameters: Vec::new(),
            operations: vec![
                AbstractOperation::ByteSequenceRead {
                    psi_operation: op_id(4),
                    result: AbstractResult {
                        value: v_a,
                        scalar_type: u8_ty(),
                    },
                    source: whole_arg(p_a),
                    index: v_iv1,
                    length: v_n,
                    obligation: obl(1),
                },
                AbstractOperation::ByteSequenceRead {
                    psi_operation: op_id(5),
                    result: AbstractResult {
                        value: v_b,
                        scalar_type: u8_ty(),
                    },
                    source: whole_arg(p_b),
                    index: v_iv1,
                    length: v_n,
                    obligation: obl(2),
                },
                AbstractOperation::IntegerArithmetic {
                    psi_operation: op_id(6),
                    result: v_sum,
                    scalar_type: u8_int(),
                    arithmetic: wrap_arith(IntegerArithmeticOperator::Add),
                    left: v_a,
                    right: v_b,
                },
                AbstractOperation::ByteSequenceWrite {
                    psi_operation: op_id(7),
                    destination: whole_arg(p_tmp),
                    index: v_iv1,
                    value: v_sum,
                    length: v_n,
                    obligation: obl(3),
                },
                AbstractOperation::IntegerConstant {
                    psi_operation: op_id(8),
                    observed: None,
                    result: v_one1,
                    scalar_type: u64_ty(),
                    value: IntegerValue::Unsigned(1),
                },
                AbstractOperation::IntegerArithmetic {
                    psi_operation: op_id(9),
                    result: v_iv1_next,
                    scalar_type: u64_int(),
                    arithmetic: wrap_arith(IntegerArithmeticOperator::Add),
                    left: v_iv1,
                    right: v_one1,
                },
                AbstractOperation::Jump {
                    psi_edge: edge(4),
                    target: b_h1,
                    bindings: vec![ValueBinding {
                        parameter: v_iv1,
                        argument: v_iv1_next,
                        scalar_type: u64_ty(),
                    }],
                    structural_bindings: Vec::new(),
                    cleanup_actions: Vec::new(),
                },
            ],
        };

        let bridge = AbstractBlock {
            block: b_bridge,
            structural_parameters: Vec::new(),
            parameters: Vec::new(),
            operations: vec![
                AbstractOperation::IntegerConstant {
                    psi_operation: op_id(10),
                    observed: None,
                    result: v_zero2,
                    scalar_type: u64_ty(),
                    value: IntegerValue::Unsigned(0),
                },
                AbstractOperation::Jump {
                    psi_edge: edge(5),
                    target: b_h2,
                    bindings: vec![ValueBinding {
                        parameter: v_iv2,
                        argument: v_zero2,
                        scalar_type: u64_ty(),
                    }],
                    structural_bindings: Vec::new(),
                    cleanup_actions: Vec::new(),
                },
            ],
        };

        let h2 = AbstractBlock {
            block: b_h2,
            structural_parameters: Vec::new(),
            parameters: vec![AbstractParameter {
                value: v_iv2,
                scalar_type: u64_ty(),
            }],
            operations: vec![
                AbstractOperation::IntegerLessThan {
                    result_type: semantic_vocabulary::ScalarType::Boolean,
                    psi_operation: op_id(11),
                    result: v_cond2,
                    left: v_iv2,
                    right: if different_bound { v_m } else { v_n },
                },
                AbstractOperation::Conditional {
                    condition: v_cond2,
                    when_true: AbstractSuccessor {
                        psi_edge: edge(6),
                        target: b_b2,
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        cleanup_actions: Vec::new(),
                    },
                    when_false: AbstractSuccessor {
                        psi_edge: edge(7),
                        target: b_exit,
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        cleanup_actions: Vec::new(),
                    },
                },
            ],
        };

        let mut b2_ops = Vec::new();
        let read_idx = if shift_l2_read {
            b2_ops.push(AbstractOperation::IntegerConstant {
                psi_operation: op_id(20),
                observed: None,
                result: v_shift_one,
                scalar_type: u64_ty(),
                value: IntegerValue::Unsigned(1),
            });
            b2_ops.push(AbstractOperation::IntegerArithmetic {
                psi_operation: op_id(21),
                result: v_shifted,
                scalar_type: u64_int(),
                arithmetic: wrap_arith(if shift_sub {
                    IntegerArithmeticOperator::Subtract
                } else {
                    IntegerArithmeticOperator::Add
                }),
                left: v_iv2,
                right: v_shift_one,
            });
            v_shifted
        } else {
            v_iv2
        };

        b2_ops.extend([
            AbstractOperation::ByteSequenceRead {
                psi_operation: op_id(12),
                result: AbstractResult {
                    value: v_tmp,
                    scalar_type: u8_ty(),
                },
                source: whole_arg(p_tmp),
                index: read_idx,
                length: v_n,
                obligation: obl(4),
            },
            AbstractOperation::IntegerConstant {
                psi_operation: op_id(13),
                observed: None,
                result: v_two,
                scalar_type: u8_ty(),
                value: IntegerValue::Unsigned(2),
            },
            AbstractOperation::IntegerArithmetic {
                psi_operation: op_id(14),
                result: v_prod,
                scalar_type: u8_int(),
                arithmetic: wrap_arith(IntegerArithmeticOperator::Multiply),
                left: v_tmp,
                right: v_two,
            },
            AbstractOperation::ByteSequenceWrite {
                psi_operation: op_id(15),
                destination: whole_arg(p_dst),
                index: v_iv2,
                value: v_prod,
                length: v_n,
                obligation: obl(5),
            },
            AbstractOperation::IntegerConstant {
                psi_operation: op_id(16),
                observed: None,
                result: v_one2,
                scalar_type: u64_ty(),
                value: IntegerValue::Unsigned(1),
            },
            AbstractOperation::IntegerArithmetic {
                psi_operation: op_id(17),
                result: v_iv2_next,
                scalar_type: u64_int(),
                arithmetic: wrap_arith(IntegerArithmeticOperator::Add),
                left: v_iv2,
                right: v_one2,
            },
            AbstractOperation::Jump {
                psi_edge: edge(8),
                target: b_h2,
                bindings: vec![ValueBinding {
                    parameter: v_iv2,
                    argument: v_iv2_next,
                    scalar_type: u64_ty(),
                }],
                structural_bindings: Vec::new(),
                cleanup_actions: Vec::new(),
            },
        ]);

        let b2 = AbstractBlock {
            block: b_b2,
            structural_parameters: Vec::new(),
            parameters: Vec::new(),
            operations: b2_ops,
        };

        let exit = AbstractBlock {
            block: b_exit,
            structural_parameters: Vec::new(),
            parameters: Vec::new(),
            operations: vec![AbstractOperation::ReturnUnit {
                psi_edge: edge(9),
                cleanup_actions: Vec::new(),
            }],
        };

        let mut blocks = vec![
            AbstractBlock {
                block: b_entry,
                structural_parameters: Vec::new(),
                parameters: Vec::new(),
                operations: entry_ops,
            },
            h1,
            b1,
        ];
        if !direct_adjacency {
            blocks.push(bridge);
        }
        blocks.extend([h2, b2, exit]);

        AbstractFunction {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            entry: b_entry,
            parameters: vec![
                AbstractParameter {
                    value: v_n,
                    scalar_type: u64_ty(),
                },
                AbstractParameter {
                    value: v_m,
                    scalar_type: u64_ty(),
                },
            ],
            structural_parameters: vec![
                param_decl(p_a, 0, StructuralAccess::SharedBorrow),
                param_decl(p_b, 1, StructuralAccess::SharedBorrow),
                param_decl(p_tmp, 2, StructuralAccess::MutableBorrow),
                param_decl(p_dst, 3, StructuralAccess::MutableBorrow),
            ],
            result: AbstractFunctionResult::Unit,
            entry_claims: Vec::new(),
            block_entry_claims: Vec::new(),
            published_service_ceiling: Vec::new(),
            blocks,
            place_facts: Vec::new(),
            inlined_origins: Default::default(),
        }
    }

    fn loop_with_length() -> AbstractFunction {
        let mut f = build_two_loop_function(false, false, false, false);
        // The first loop measures its shared input for its termination test.
        let ops = &mut f.blocks[1].operations;
        let AbstractOperation::IntegerLessThan { right, .. } = &mut ops[0] else {
            unreachable!()
        };
        *right = val(90);
        ops.insert(
            0,
            AbstractOperation::ByteSequenceLength {
                psi_operation: op_id(90),
                source: whole_arg(place(1)),
                result: AbstractResult {
                    value: val(90),
                    scalar_type: u64_ty(),
                },
            },
        );
        f.blocks[2]
            .operations
            .retain(|op| !matches!(op, AbstractOperation::ByteSequenceWrite { .. }));
        f
    }

    #[test]
    fn shared_length_moves_before_the_entry_jump_and_still_feeds_the_loop_test() {
        let mut f = loop_with_length();
        let mut expected = f.clone();
        let load = expected.blocks[1].operations.remove(0);
        let index = expected.blocks[0].operations.len() - 1;
        expected.blocks[0].operations.insert(index, load);
        super::super::loop_lengths::hoist(&mut f);
        assert_eq!(f, expected);
    }

    #[test]
    fn element_view_length_leaves_a_self_loop_body_with_its_result_intact() {
        let mut f = loop_with_length();
        // A bottom-tested loop. The counter and measured length feed the
        // comparison after the increment, and the true edge goes back to B2.
        let body = f.blocks.remove(2);
        let ops = &mut f.blocks[1].operations;
        let AbstractOperation::ByteSequenceLength {
            psi_operation,
            result,
            source,
        } = ops.remove(0)
        else {
            unreachable!()
        };
        let length = AbstractOperation::ElementViewLength {
            psi_operation,
            result,
            source,
        };
        let AbstractOperation::Conditional { when_true, .. } = &mut ops[1] else {
            unreachable!()
        };
        let AbstractOperation::Jump { bindings, .. } = body.operations.last().unwrap() else {
            unreachable!()
        };
        when_true.target = blk(2);
        when_true.bindings.clone_from(bindings);
        let AbstractOperation::IntegerLessThan { left, .. } = &mut ops[0] else {
            unreachable!()
        };
        *left = val(10);
        let increment = body.operations.into_iter().filter(|op| {
            matches!(
                op,
                AbstractOperation::IntegerConstant { result, .. }
                    | AbstractOperation::IntegerArithmetic { result, .. }
                    if *result == val(9) || *result == val(10)
            )
        });
        ops.splice(0..0, std::iter::once(length.clone()).chain(increment));
        let mut expected = f.clone();
        expected.blocks[1].operations.remove(0);
        expected.blocks[0].operations.insert(1, length);
        super::super::loop_lengths::hoist(&mut f);
        assert_eq!(f, expected);
    }

    #[test]
    fn mutable_or_rebound_inputs_and_loop_stores_keep_the_length_in_the_header() {
        let base = loop_with_length();
        let mut mutable = base.clone();
        mutable.structural_parameters[0].access = StructuralAccess::MutableBorrow;
        let mut rebound = base.clone();
        let AbstractOperation::Jump {
            structural_bindings,
            ..
        } = rebound.blocks[2].operations.last_mut().unwrap()
        else {
            unreachable!()
        };
        structural_bindings.push(AbstractStructuralBinding {
            parameter: place(91),
            argument: whole_arg(place(2)),
        });
        rebound.blocks[1].structural_parameters.push(param_decl(
            place(91),
            0,
            StructuralAccess::SharedBorrow,
        ));
        let AbstractOperation::Jump {
            structural_bindings,
            ..
        } = rebound.blocks[0].operations.last_mut().unwrap()
        else {
            unreachable!()
        };
        structural_bindings.push(AbstractStructuralBinding {
            parameter: place(91),
            argument: whole_arg(place(1)),
        });
        let AbstractOperation::ByteSequenceLength { source, .. } =
            &mut rebound.blocks[1].operations[0]
        else {
            unreachable!()
        };
        source.place = place(91);
        let mut store = base;
        store.blocks[2].operations = build_two_loop_function(false, false, false, false).blocks[2]
            .operations
            .clone();
        for mut function in [mutable, rebound, store] {
            let expected = function.clone();
            super::super::loop_lengths::hoist(&mut function);
            assert_eq!(function, expected);
        }
    }

    #[test]
    fn loop_length_motion_checks_field_stores_and_does_not_speculate_body_reads() {
        let mut f = loop_with_length();
        let field = semantic_vocabulary::StructuralFieldId::new(1).unwrap();
        f.blocks[1].operations[0] = AbstractOperation::StructuralByteSequenceFieldLength {
            psi_operation: op_id(90),
            result: AbstractResult {
                value: val(90),
                scalar_type: u64_ty(),
            },
            source: place(1),
            path: Vec::new(),
            field,
        };
        let mut changed = f.clone();
        super::super::loop_lengths::hoist(&mut changed);
        assert_eq!(changed.blocks[0].operations[1], f.blocks[1].operations[0]);

        let mut via_store = f.clone();
        via_store.blocks[2].operations.insert(
            0,
            AbstractOperation::StructuralByteViewFieldStore {
                psi_operation: op_id(91),
                destination: place(3),
                path: Vec::new(),
                field: Some(field),
                source: place(2),
                predicate_obligation: None,
            },
        );
        let length = f.blocks[1].operations.remove(0);
        let AbstractOperation::IntegerLessThan { right, .. } = &mut f.blocks[1].operations[0]
        else {
            unreachable!()
        };
        *right = val(1);
        f.blocks[2].operations.insert(0, length);
        for mut function in [via_store, f] {
            let expected = function.clone();
            super::super::loop_lengths::hoist(&mut function);
            assert_eq!(function, expected);
        }
    }

    #[test]
    fn positive_twin_fuses_adjacent_producer_consumer_loops_and_forwards_ssa() {
        let mut func = build_two_loop_function(false, false, false, false);
        assert_eq!(func.blocks.len(), 7);

        let fused = fuse_adjacent_counted_loops(&mut func);
        assert_eq!(fused, 1);
        // Eliminated bridge (4), H2 (5), B2 (6) -> 4 blocks remain: entry, H1, B1, exit.
        assert_eq!(func.blocks.len(), 4);
        assert!(func.block(blk(4)).is_none());
        assert!(func.block(blk(5)).is_none());
        assert!(func.block(blk(6)).is_none());

        // H1 now exits directly to blk(7).
        let h1 = func.block(blk(2)).unwrap();
        let last = h1.operations.last().unwrap();
        let AbstractOperation::Conditional { when_false, .. } = last else {
            panic!("expected Conditional, got {last:?}");
        };
        assert_eq!(when_false.target, blk(7));

        // B1 keeps the store to tmp[i], eliminates the redundant ByteSequenceRead of tmp[i],
        // and forwards v_sum (val(8)) directly into the Multiply!
        let b1 = func.block(blk(3)).unwrap();
        let tmp_reads = b1
            .operations
            .iter()
            .filter(|op| {
                matches!(
                    op,
                    AbstractOperation::ByteSequenceRead { source, .. } if source.place == place(3)
                )
            })
            .count();
        assert_eq!(tmp_reads, 0, "redundant tmp[i] load must be eliminated");

        let tmp_writes = b1
            .operations
            .iter()
            .filter(|op| {
                matches!(
                    op,
                    AbstractOperation::ByteSequenceWrite { destination, .. }
                        if destination.place == place(3)
                )
            })
            .count();
        assert_eq!(tmp_writes, 1, "tmp[i] store must be preserved");

        let forwarded_mul = b1.operations.iter().any(|op| {
            matches!(
                op,
                AbstractOperation::IntegerArithmetic {
                    arithmetic,
                    left,
                    ..
                } if arithmetic.operator() == IntegerArithmeticOperator::Multiply && *left == val(8)
            )
        });
        assert!(forwarded_mul, "L2 multiply must use L1's forwarded SSA sum");
    }

    #[test]
    fn positive_twin_direct_adjacency_fuses_without_bridge_block() {
        let mut func = build_two_loop_function(false, false, false, true);
        assert_eq!(func.blocks.len(), 6);

        let fused = fuse_adjacent_counted_loops(&mut func);
        assert_eq!(fused, 1);
        assert_eq!(func.blocks.len(), 4);
    }

    #[test]
    fn negative_twin_forward_shifted_stencil_refuses_fusion() {
        let mut func = build_two_loop_function(true, false, false, false);
        let original = func.clone();

        let fused = fuse_adjacent_counted_loops(&mut func);
        assert_eq!(fused, 0, "L2 reading tmp[j + 1] must NOT fuse");
        assert_eq!(func, original);
    }

    #[test]
    fn negative_twin_backward_shifted_stencil_refuses_fusion() {
        let mut func = build_two_loop_function(true, true, false, false);
        let original = func.clone();

        let fused = fuse_adjacent_counted_loops(&mut func);
        assert_eq!(fused, 0, "L2 reading tmp[j - 1] must NOT fuse");
        assert_eq!(func, original);
    }

    #[test]
    fn negative_twin_different_trip_count_refuses_fusion() {
        let mut func = build_two_loop_function(false, false, true, false);
        let original = func.clone();

        let fused = fuse_adjacent_counted_loops(&mut func);
        assert_eq!(fused, 0, "mismatched bounds 0..n vs 0..m must NOT fuse");
        assert_eq!(func, original);
    }

    #[test]
    fn exit_float_policy_preserves_header_operands() {
        use semantic_vocabulary::{IeeeFloatFormat, IeeeFloatValue};
        use terminal_psi::FloatResultPolicy;

        for saturating in [false, true] {
            let mut function = build_two_loop_function(false, false, false, false);
            let raw_result = val(90);
            // Isolate the two dependencies. For saturation only the predicate
            // comes from the eliminated header, while the raw value dominates it.
            let (block, policy) = if saturating {
                let Some(AbstractOperation::Conditional { condition, .. }) =
                    function.blocks[4].operations.last()
                else {
                    panic!("expected consumer branch")
                };
                (
                    0,
                    FloatResultPolicy::Saturating {
                        raw_result,
                        eligible: *condition,
                    },
                )
            } else {
                (4, FloatResultPolicy::Trapping { raw_result })
            };
            function.blocks[block].operations.insert(
                0,
                AbstractOperation::IeeeFloatConstant {
                    psi_operation: op_id(90),
                    result: raw_result,
                    value: IeeeFloatValue::Binary32(0),
                },
            );
            function.blocks[6].operations.insert(
                0,
                AbstractOperation::FloatResultPolicy {
                    psi_operation: op_id(91),
                    result: val(91),
                    format: IeeeFloatFormat::Binary32,
                    policy,
                },
            );
            let original = function.clone();
            assert_eq!(fuse_adjacent_counted_loops(&mut function), 0, "{policy:?}");
            assert_eq!(function, original);
        }
    }

    #[test]
    fn exit_float_policy_remaps_each_input_once_in_operand_order() {
        use terminal_psi::FloatResultPolicy;

        let replacements = [(val(1), val(2)), (val(2), val(1_000_001))]
            .into_iter()
            .collect();
        for (policy, expected) in [
            (
                FloatResultPolicy::Trapping { raw_result: val(1) },
                &[val(2)][..],
            ),
            (
                FloatResultPolicy::Saturating {
                    raw_result: val(1),
                    eligible: val(2),
                },
                &[val(1_000_001), val(2)],
            ),
            (
                FloatResultPolicy::Saturating {
                    raw_result: val(3),
                    eligible: val(1_000_001),
                },
                &[val(1_000_001), val(3)],
            ),
        ] {
            let mut operation = AbstractOperation::FloatResultPolicy {
                psi_operation: op_id(91),
                result: val(91),
                format: semantic_vocabulary::IeeeFloatFormat::Binary32,
                policy,
            };
            substitute_op(&mut operation, &replacements, &FlatMap::new());
            let mut inputs = Vec::new();
            visit_used_scalar_values(&operation, |value| inputs.push(value));
            assert_eq!(inputs, expected);
        }
    }

    #[test]
    fn trapping_exit_arithmetic_preserves_header_operands() {
        use terminal_psi::TrappingIntegerOperation::{Divide, Remainder};

        for operation in [
            Divide {
                left: val(90),
                right: val(1),
            },
            Remainder {
                left: val(1),
                right: val(90),
            },
        ] {
            let mut function = build_two_loop_function(false, false, false, false);
            function.blocks[4].operations.insert(
                0,
                AbstractOperation::IntegerConstant {
                    psi_operation: op_id(90),
                    observed: None,
                    result: val(90),
                    scalar_type: u64_ty(),
                    value: IntegerValue::Unsigned(2),
                },
            );
            function.blocks[6].operations.insert(
                0,
                AbstractOperation::TrappingInteger {
                    psi_operation: op_id(91),
                    result: val(91),
                    scalar_type: u64_int(),
                    operand_type: u64_int(),
                    operation,
                },
            );
            let original = function.clone();
            assert_eq!(fuse_adjacent_counted_loops(&mut function), 0);
            assert_eq!(function, original);
        }
    }

    #[test]
    fn trapping_exit_arithmetic_remaps_the_final_counter() {
        use terminal_psi::TrappingIntegerOperation::Divide;

        let mut function = build_two_loop_function(false, false, false, false);
        let producer = function.block(blk(2)).unwrap().parameters[0].value;
        let consumer = function.block(blk(5)).unwrap().parameters[0].value;
        function.blocks[6].operations.insert(
            0,
            AbstractOperation::TrappingInteger {
                psi_operation: op_id(91),
                result: val(91),
                scalar_type: u64_int(),
                operand_type: u64_int(),
                operation: Divide {
                    left: consumer,
                    right: val(1),
                },
            },
        );
        assert_eq!(fuse_adjacent_counted_loops(&mut function), 1);
        let AbstractOperation::TrappingInteger { operation, .. } =
            function.block(blk(7)).unwrap().operations[0]
        else {
            panic!("expected exit division")
        };
        assert_eq!(
            operation,
            Divide {
                left: producer,
                right: val(1)
            }
        );
    }

    #[test]
    fn consumer_must_observe_the_producer_exit_predicate() {
        let condition = val(5);
        let negated = val(90);
        let invariant = val(91);
        for (predicate, expected_fusions) in [(condition, 0), (negated, 0), (invariant, 1)] {
            let mut function = build_two_loop_function(false, false, false, false);
            let header = &mut function.blocks[1].operations;
            header.insert(
                1,
                AbstractOperation::BooleanNot {
                    result_type: semantic_vocabulary::ScalarType::Boolean,
                    psi_operation: op_id(90),
                    result: negated,
                    operand: condition,
                },
            );
            header.insert(
                2,
                AbstractOperation::IntegerLessThan {
                    result_type: semantic_vocabulary::ScalarType::Boolean,
                    psi_operation: op_id(91),
                    result: invariant,
                    left: val(1),
                    right: val(2),
                },
            );
            function.blocks[5].operations.insert(
                0,
                AbstractOperation::BooleanNot {
                    result_type: semantic_vocabulary::ScalarType::Boolean,
                    psi_operation: op_id(92),
                    result: val(92),
                    operand: predicate,
                },
            );
            let original = function.clone();
            assert_eq!(
                fuse_adjacent_counted_loops(&mut function),
                expected_fusions,
                "{predicate:?}"
            );
            if expected_fusions == 0 {
                assert_eq!(function, original);
            }
        }
    }

    #[test]
    fn final_producer_counter_cannot_move_before_or_into_the_producer() {
        for block in [blk(4), blk(6)] {
            let mut function = build_two_loop_function(false, false, false, false);
            let counter = function.block(blk(2)).unwrap().parameters[0].value;
            let operations = &mut function
                .blocks
                .iter_mut()
                .find(|candidate| candidate.block == block)
                .unwrap()
                .operations;
            operations.insert(
                0,
                AbstractOperation::IntegerLessThan {
                    result_type: semantic_vocabulary::ScalarType::Boolean,
                    psi_operation: op_id(99),
                    result: val(99),
                    left: counter,
                    right: val(1),
                },
            );
            let original = function.clone();
            assert_eq!(fuse_adjacent_counted_loops(&mut function), 0, "{block:?}");
            assert_eq!(function, original);
        }
    }

    #[test]
    fn consumer_parameter_distinguishes_the_final_counter_from_an_invariant() {
        for (argument, expected) in [(val(4), 0), (val(1), 1)] {
            let mut function = build_two_loop_function(false, false, false, false);
            let parameter = val(98);
            let AbstractOperation::Conditional { when_true, .. } =
                function.blocks[4].operations.last_mut().unwrap()
            else {
                panic!("expected consumer header")
            };
            when_true.bindings.push(ValueBinding {
                parameter,
                argument,
                scalar_type: u64_ty(),
            });
            let consumer = &mut function.blocks[5];
            consumer.parameters.push(AbstractParameter {
                value: parameter,
                scalar_type: u64_ty(),
            });
            consumer.operations.insert(
                0,
                AbstractOperation::IntegerLessThan {
                    result_type: semantic_vocabulary::ScalarType::Boolean,
                    psi_operation: op_id(99),
                    result: val(99),
                    left: parameter,
                    right: val(1),
                },
            );
            assert_eq!(
                fuse_adjacent_counted_loops(&mut function),
                expected,
                "{argument:?}"
            );
        }
    }

    #[test]
    fn exit_call_keeps_argument_order_and_remaps_each_use_of_the_final_counter() {
        let mut function = build_two_loop_function(false, false, false, false);
        let producer = function.block(blk(2)).unwrap().parameters[0].value;
        let consumer = function.block(blk(5)).unwrap().parameters[0].value;
        function.blocks[6].operations.insert(
            0,
            AbstractOperation::Call {
                psi_operation: op_id(99),
                suspension_crossing: None,
                result: val(99),
                scalar_type: u64_ty(),
                callee: MachineId::new(2).unwrap(),
                arguments: vec![consumer, val(1), consumer],
                requirement_obligations: Vec::new(),
                crash_continuations: Vec::new(),
            },
        );
        assert_eq!(fuse_adjacent_counted_loops(&mut function), 1);
        let AbstractOperation::Call { arguments, .. } =
            &function.block(blk(7)).unwrap().operations[0]
        else {
            panic!("expected exit call")
        };
        assert_eq!(arguments, &[producer, val(1), producer]);
    }

    #[test]
    fn exit_indirect_call_remaps_selector_arguments_and_indexed_place() {
        let mut argument = whole_arg(place(3));
        argument.path.push(StructuralPathSegment::RuntimeIndex {
            index: val(4),
            obligation: obl(1),
        });
        let mut call = AbstractOperation::CallStructural {
            psi_operation: op_id(99),
            suspension_crossing: None,
            callee: AbstractCallTarget::Callable {
                callee: val(1),
                contract: semantic_vocabulary::CallableContractId::new(1).unwrap(),
            },
            opening: None,
            arguments: vec![val(2), val(4)],
            structural_arguments: vec![argument],
            claim_transfers: Vec::new(),
            result: AbstractStructuralCallResult::Unit,
            requirement_obligations: Vec::new(),
            crash_continuations: Vec::new(),
        };
        let values = [(val(1), val(5)), (val(4), val(6))].into_iter().collect();
        let places = [(
            place(3),
            PlaceTarget {
                place: place(7),
                param_decl: None,
            },
        )]
        .into_iter()
        .collect();
        assert!(substitute_op(&mut call, &values, &places));
        let mut inputs = Vec::new();
        visit_used_scalar_values(&call, |value| inputs.push(value));
        assert_eq!(inputs, [val(6), val(2), val(6), val(5)]);
        assert_eq!(call.invocation_arguments()[0].place, place(7));
        assert_eq!(call.runtime_indices(), [(val(6), obl(1))]);
    }

    #[test]
    fn negative_twin_call_inside_loop_refuses_fusion() {
        for body in [blk(3), blk(6)] {
            let mut function = build_two_loop_function(false, false, false, false);
            let body_index = function
                .blocks
                .binary_search_by_key(&body, |block| block.block)
                .unwrap();
            function.blocks[body_index].operations.insert(
                0,
                AbstractOperation::Call {
                    psi_operation: op_id(99),
                    suspension_crossing: None,
                    result: val(99),
                    scalar_type: u64_ty(),
                    callee: MachineId::new(2).unwrap(),
                    arguments: Vec::new(),
                    requirement_obligations: Vec::new(),
                    crash_continuations: Vec::new(),
                },
            );
            let original = function.clone();
            assert_eq!(fuse_adjacent_counted_loops(&mut function), 0);
            assert_eq!(function, original);
        }
    }

    #[test]
    fn negative_twin_trapping_sum_refuses_fusion() {
        let mut function = build_two_loop_function(false, false, false, false);
        let sum = function
            .blocks
            .iter_mut()
            .flat_map(|block| &mut block.operations)
            .find(|operation| operation.psi_operation() == Some(op_id(6)))
            .expect("producer sum");
        let AbstractOperation::IntegerArithmetic {
            psi_operation,
            result,
            scalar_type,
            left,
            right,
            ..
        } = *sum
        else {
            panic!("expected producer addition")
        };
        *sum = AbstractOperation::TrappingInteger {
            psi_operation,
            result,
            scalar_type,
            operand_type: scalar_type,
            operation: terminal_psi::TrappingIntegerOperation::Add { left, right },
        };
        let original = function.clone();
        assert_eq!(fuse_adjacent_counted_loops(&mut function), 0);
        assert_eq!(function, original);
    }

    fn build_tail_chained_machines(shift_l2_read: bool) -> Vec<AbstractFunction> {
        // Machine 1 (entry): calls Machine 2 (L1) with (n, 0) and (a, b, tmp, dst).
        // Machine 2 (L1): 0..n { tmp[i] = a[i] +% b[i]; } then tail-calls Machine 3 (L2) with (n, 0) and (tmp, dst).
        // Machine 3 (L2): 0..n { dst[j] = tmp[j or j+1] *% 2; } then ReturnUnit.
        let m_entry = MachineId::new(1).unwrap();
        let m_l1 = MachineId::new(2).unwrap();
        let m_l2 = MachineId::new(3).unwrap();

        let f_entry = AbstractFunction {
            machine: m_entry,
            attachment: None,
            entry: blk(1),
            parameters: vec![AbstractParameter {
                value: val(1),
                scalar_type: u64_ty(),
            }],
            structural_parameters: vec![
                param_decl(place(1), 0, StructuralAccess::SharedBorrow),
                param_decl(place(2), 1, StructuralAccess::SharedBorrow),
                param_decl(place(3), 2, StructuralAccess::MutableBorrow),
                param_decl(place(4), 3, StructuralAccess::MutableBorrow),
            ],
            result: AbstractFunctionResult::Unit,
            entry_claims: Vec::new(),
            block_entry_claims: Vec::new(),
            published_service_ceiling: Vec::new(),
            blocks: vec![AbstractBlock {
                block: blk(1),
                structural_parameters: Vec::new(),
                parameters: Vec::new(),
                operations: vec![
                    AbstractOperation::IntegerConstant {
                        psi_operation: op_id(1),
                        observed: None,
                        result: val(2),
                        scalar_type: u64_ty(),
                        value: IntegerValue::Unsigned(0),
                    },
                    AbstractOperation::CallStructural {
                        psi_operation: op_id(2),
                        suspension_crossing: None,
                        callee: AbstractCallTarget::Machine(m_l1),
                        opening: None,
                        arguments: vec![val(1), val(2)],
                        structural_arguments: vec![
                            whole_arg(place(1)),
                            whole_arg(place(2)),
                            whole_arg(place(3)),
                            whole_arg(place(4)),
                        ],
                        claim_transfers: Vec::new(),
                        result: AbstractStructuralCallResult::Unit,
                        requirement_obligations: Vec::new(),
                        crash_continuations: Vec::new(),
                    },
                    AbstractOperation::ReturnUnit {
                        psi_edge: edge(1),
                        cleanup_actions: Vec::new(),
                    },
                ],
            }],
            place_facts: Vec::new(),
            inlined_origins: Default::default(),
        };

        let f_l1 = AbstractFunction {
            machine: m_l1,
            attachment: None,
            entry: blk(1),
            parameters: vec![
                AbstractParameter {
                    value: val(1),
                    scalar_type: u64_ty(),
                },
                AbstractParameter {
                    value: val(2),
                    scalar_type: u64_ty(),
                },
            ],
            structural_parameters: vec![
                param_decl(place(1), 0, StructuralAccess::SharedBorrow),
                param_decl(place(2), 1, StructuralAccess::SharedBorrow),
                param_decl(place(3), 2, StructuralAccess::MutableBorrow),
                param_decl(place(4), 3, StructuralAccess::MutableBorrow),
            ],
            result: AbstractFunctionResult::Unit,
            entry_claims: Vec::new(),
            block_entry_claims: Vec::new(),
            published_service_ceiling: Vec::new(),
            blocks: vec![
                AbstractBlock {
                    block: blk(1),
                    structural_parameters: Vec::new(),
                    parameters: Vec::new(),
                    operations: vec![AbstractOperation::Jump {
                        psi_edge: edge(1),
                        target: blk(2),
                        bindings: vec![
                            ValueBinding {
                                parameter: val(3),
                                argument: val(1),
                                scalar_type: u64_ty(),
                            },
                            ValueBinding {
                                parameter: val(4),
                                argument: val(2),
                                scalar_type: u64_ty(),
                            },
                        ],
                        structural_bindings: Vec::new(),
                        cleanup_actions: Vec::new(),
                    }],
                },
                AbstractBlock {
                    block: blk(2),
                    structural_parameters: Vec::new(),
                    parameters: vec![
                        AbstractParameter {
                            value: val(3),
                            scalar_type: u64_ty(),
                        },
                        AbstractParameter {
                            value: val(4),
                            scalar_type: u64_ty(),
                        },
                    ],
                    operations: vec![
                        AbstractOperation::IntegerLessThan {
                            result_type: semantic_vocabulary::ScalarType::Boolean,
                            psi_operation: op_id(1),
                            result: val(5),
                            left: val(4),
                            right: val(3),
                        },
                        AbstractOperation::Conditional {
                            condition: val(5),
                            when_true: AbstractSuccessor {
                                psi_edge: edge(2),
                                target: blk(3),
                                bindings: Vec::new(),
                                structural_bindings: Vec::new(),
                                cleanup_actions: Vec::new(),
                            },
                            when_false: AbstractSuccessor {
                                psi_edge: edge(3),
                                target: blk(4),
                                bindings: Vec::new(),
                                structural_bindings: Vec::new(),
                                cleanup_actions: Vec::new(),
                            },
                        },
                    ],
                },
                AbstractBlock {
                    block: blk(3),
                    structural_parameters: Vec::new(),
                    parameters: Vec::new(),
                    operations: vec![
                        AbstractOperation::ByteSequenceRead {
                            psi_operation: op_id(2),
                            result: AbstractResult {
                                value: val(6),
                                scalar_type: u8_ty(),
                            },
                            source: whole_arg(place(1)),
                            index: val(4),
                            length: val(3),
                            obligation: obl(1),
                        },
                        AbstractOperation::ByteSequenceRead {
                            psi_operation: op_id(3),
                            result: AbstractResult {
                                value: val(7),
                                scalar_type: u8_ty(),
                            },
                            source: whole_arg(place(2)),
                            index: val(4),
                            length: val(3),
                            obligation: obl(2),
                        },
                        AbstractOperation::IntegerArithmetic {
                            psi_operation: op_id(4),
                            result: val(8),
                            scalar_type: u8_int(),
                            arithmetic: wrap_arith(IntegerArithmeticOperator::Add),
                            left: val(6),
                            right: val(7),
                        },
                        AbstractOperation::ByteSequenceWrite {
                            psi_operation: op_id(5),
                            destination: whole_arg(place(3)),
                            index: val(4),
                            value: val(8),
                            length: val(3),
                            obligation: obl(3),
                        },
                        AbstractOperation::IntegerConstant {
                            psi_operation: op_id(6),
                            observed: None,
                            result: val(9),
                            scalar_type: u64_ty(),
                            value: IntegerValue::Unsigned(1),
                        },
                        AbstractOperation::IntegerArithmetic {
                            psi_operation: op_id(7),
                            result: val(10),
                            scalar_type: u64_int(),
                            arithmetic: wrap_arith(IntegerArithmeticOperator::Add),
                            left: val(4),
                            right: val(9),
                        },
                        AbstractOperation::Jump {
                            psi_edge: edge(4),
                            target: blk(2),
                            bindings: vec![
                                ValueBinding {
                                    parameter: val(3),
                                    argument: val(3),
                                    scalar_type: u64_ty(),
                                },
                                ValueBinding {
                                    parameter: val(4),
                                    argument: val(10),
                                    scalar_type: u64_ty(),
                                },
                            ],
                            structural_bindings: Vec::new(),
                            cleanup_actions: Vec::new(),
                        },
                    ],
                },
                AbstractBlock {
                    block: blk(4),
                    structural_parameters: Vec::new(),
                    parameters: Vec::new(),
                    operations: vec![
                        AbstractOperation::IntegerConstant {
                            psi_operation: op_id(8),
                            observed: None,
                            result: val(11),
                            scalar_type: u64_ty(),
                            value: IntegerValue::Unsigned(0),
                        },
                        AbstractOperation::CallStructural {
                            psi_operation: op_id(9),
                            suspension_crossing: None,
                            callee: AbstractCallTarget::Machine(m_l2),
                            opening: None,
                            arguments: vec![val(3), val(11)],
                            structural_arguments: vec![whole_arg(place(3)), whole_arg(place(4))],
                            claim_transfers: Vec::new(),
                            result: AbstractStructuralCallResult::Unit,
                            requirement_obligations: Vec::new(),
                            crash_continuations: Vec::new(),
                        },
                        AbstractOperation::ReturnUnit {
                            psi_edge: edge(5),
                            cleanup_actions: Vec::new(),
                        },
                    ],
                },
            ],
            place_facts: Vec::new(),
            inlined_origins: Default::default(),
        };

        let mut l2_body_ops = Vec::new();
        let read_idx = if shift_l2_read {
            l2_body_ops.push(AbstractOperation::IntegerConstant {
                psi_operation: op_id(20),
                observed: None,
                result: val(20),
                scalar_type: u64_ty(),
                value: IntegerValue::Unsigned(1),
            });
            l2_body_ops.push(AbstractOperation::IntegerArithmetic {
                psi_operation: op_id(21),
                result: val(21),
                scalar_type: u64_int(),
                arithmetic: wrap_arith(IntegerArithmeticOperator::Add),
                left: val(4),
                right: val(20),
            });
            val(21)
        } else {
            val(4)
        };
        l2_body_ops.extend([
            AbstractOperation::ByteSequenceRead {
                psi_operation: op_id(2),
                result: AbstractResult {
                    value: val(6),
                    scalar_type: u8_ty(),
                },
                source: whole_arg(place(1)),
                index: read_idx,
                length: val(3),
                obligation: obl(1),
            },
            AbstractOperation::IntegerConstant {
                psi_operation: op_id(3),
                observed: None,
                result: val(7),
                scalar_type: u8_ty(),
                value: IntegerValue::Unsigned(2),
            },
            AbstractOperation::IntegerArithmetic {
                psi_operation: op_id(4),
                result: val(8),
                scalar_type: u8_int(),
                arithmetic: wrap_arith(IntegerArithmeticOperator::Multiply),
                left: val(6),
                right: val(7),
            },
            AbstractOperation::ByteSequenceWrite {
                psi_operation: op_id(5),
                destination: whole_arg(place(2)),
                index: val(4),
                value: val(8),
                length: val(3),
                obligation: obl(2),
            },
            AbstractOperation::IntegerConstant {
                psi_operation: op_id(6),
                observed: None,
                result: val(9),
                scalar_type: u64_ty(),
                value: IntegerValue::Unsigned(1),
            },
            AbstractOperation::IntegerArithmetic {
                psi_operation: op_id(7),
                result: val(10),
                scalar_type: u64_int(),
                arithmetic: wrap_arith(IntegerArithmeticOperator::Add),
                left: val(4),
                right: val(9),
            },
            AbstractOperation::Jump {
                psi_edge: edge(4),
                target: blk(2),
                bindings: vec![
                    ValueBinding {
                        parameter: val(3),
                        argument: val(3),
                        scalar_type: u64_ty(),
                    },
                    ValueBinding {
                        parameter: val(4),
                        argument: val(10),
                        scalar_type: u64_ty(),
                    },
                ],
                structural_bindings: Vec::new(),
                cleanup_actions: Vec::new(),
            },
        ]);

        let f_l2 = AbstractFunction {
            machine: m_l2,
            attachment: None,
            entry: blk(1),
            parameters: vec![
                AbstractParameter {
                    value: val(1),
                    scalar_type: u64_ty(),
                },
                AbstractParameter {
                    value: val(2),
                    scalar_type: u64_ty(),
                },
            ],
            structural_parameters: vec![
                param_decl(place(1), 0, StructuralAccess::MutableBorrow),
                param_decl(place(2), 1, StructuralAccess::MutableBorrow),
            ],
            result: AbstractFunctionResult::Unit,
            entry_claims: Vec::new(),
            block_entry_claims: Vec::new(),
            published_service_ceiling: Vec::new(),
            blocks: vec![
                AbstractBlock {
                    block: blk(1),
                    structural_parameters: Vec::new(),
                    parameters: Vec::new(),
                    operations: vec![AbstractOperation::Jump {
                        psi_edge: edge(1),
                        target: blk(2),
                        bindings: vec![
                            ValueBinding {
                                parameter: val(3),
                                argument: val(1),
                                scalar_type: u64_ty(),
                            },
                            ValueBinding {
                                parameter: val(4),
                                argument: val(2),
                                scalar_type: u64_ty(),
                            },
                        ],
                        structural_bindings: Vec::new(),
                        cleanup_actions: Vec::new(),
                    }],
                },
                AbstractBlock {
                    block: blk(2),
                    structural_parameters: Vec::new(),
                    parameters: vec![
                        AbstractParameter {
                            value: val(3),
                            scalar_type: u64_ty(),
                        },
                        AbstractParameter {
                            value: val(4),
                            scalar_type: u64_ty(),
                        },
                    ],
                    operations: vec![
                        AbstractOperation::IntegerLessThan {
                            result_type: semantic_vocabulary::ScalarType::Boolean,
                            psi_operation: op_id(1),
                            result: val(5),
                            left: val(4),
                            right: val(3),
                        },
                        AbstractOperation::Conditional {
                            condition: val(5),
                            when_true: AbstractSuccessor {
                                psi_edge: edge(2),
                                target: blk(3),
                                bindings: Vec::new(),
                                structural_bindings: Vec::new(),
                                cleanup_actions: Vec::new(),
                            },
                            when_false: AbstractSuccessor {
                                psi_edge: edge(3),
                                target: blk(4),
                                bindings: Vec::new(),
                                structural_bindings: Vec::new(),
                                cleanup_actions: Vec::new(),
                            },
                        },
                    ],
                },
                AbstractBlock {
                    block: blk(3),
                    structural_parameters: Vec::new(),
                    parameters: Vec::new(),
                    operations: l2_body_ops,
                },
                AbstractBlock {
                    block: blk(4),
                    structural_parameters: Vec::new(),
                    parameters: Vec::new(),
                    operations: vec![AbstractOperation::ReturnUnit {
                        psi_edge: edge(5),
                        cleanup_actions: Vec::new(),
                    }],
                },
            ],
            place_facts: Vec::new(),
            inlined_origins: Default::default(),
        };

        vec![f_entry, f_l1, f_l2]
    }

    #[test]
    fn positive_twin_tail_chained_loop_machines_fuse_and_forward_ssa() {
        let mut functions = build_tail_chained_machines(false);
        let entry = MachineId::new(1).unwrap();

        let fused = fuse_tail_chained_loop_machines(&mut functions, entry, &[]);
        assert_eq!(fused, 1);

        // L1's exit block no longer calls L2.
        let l1_exit = functions[1].block(blk(4)).unwrap();
        assert!(
            !l1_exit
                .operations
                .iter()
                .any(|op| matches!(op, AbstractOperation::CallStructural { .. })),
            "tail call to L2 must be removed after fusion"
        );

        // L1's body now writes both tmp[i] and dst[i], with zero reload of tmp[i].
        let l1_body = functions[1].block(blk(3)).unwrap();
        let tmp_reads = l1_body
            .operations
            .iter()
            .filter(|op| {
                matches!(
                    op,
                    AbstractOperation::ByteSequenceRead { source, .. } if source.place == place(3)
                )
            })
            .count();
        assert_eq!(
            tmp_reads, 0,
            "redundant tmp[i] load must be forwarded in SSA"
        );
        let dst_writes = l1_body
            .operations
            .iter()
            .filter(|op| {
                matches!(
                    op,
                    AbstractOperation::ByteSequenceWrite { destination, .. }
                        if destination.place == place(4)
                )
            })
            .count();
        assert_eq!(dst_writes, 1, "dst[i] store must be fused into L1 body");
    }

    #[test]
    fn dynamic_selection_exposes_every_loop_producer() {
        let mut functions = build_tail_chained_machines(false);
        let entry = functions[0].machine;
        let mut selector = functions[0].clone();
        selector.machine = MachineId::new(101).unwrap();
        selector.blocks[0].operations.insert(
            0,
            AbstractOperation::SelectMachine {
                psi_operation: op_id(3),
                result: AbstractResult {
                    value: val(3),
                    scalar_type: semantic_vocabulary::ScalarType::Callable(
                        semantic_vocabulary::CallableContractId::new(1).unwrap(),
                    ),
                },
                descriptor: semantic_vocabulary::MachineDescriptorId::new(1).unwrap(),
            },
        );
        functions.push(selector);

        let original = functions.clone();
        assert_eq!(
            fuse_tail_chained_loop_machines(&mut functions, entry, &[]),
            0
        );
        assert_eq!(functions, original);
    }

    #[test]
    fn tail_chain_checks_every_caller_even_outside_the_entry_closure() {
        let mut functions = build_tail_chained_machines(false);
        let mut dormant = functions[0].clone();
        dormant.machine = MachineId::new(u64::MAX - 1).unwrap();
        let AbstractOperation::IntegerConstant { value, .. } = &mut dormant.blocks[0].operations[0]
        else {
            panic!("expected the induction argument");
        };
        *value = IntegerValue::Unsigned(1);
        functions.push(dormant);
        let original = functions.clone();
        let entry = functions[0].machine;
        assert_eq!(
            fuse_tail_chained_loop_machines(&mut functions, entry, &[]),
            0
        );
        assert_eq!(functions, original);
    }

    #[test]
    fn negative_twin_tail_chained_shifted_stencil_refuses_fusion() {
        let mut functions = build_tail_chained_machines(true);
        let original = functions.clone();
        let entry = MachineId::new(1).unwrap();

        let fused = fuse_tail_chained_loop_machines(&mut functions, entry, &[]);
        assert_eq!(fused, 0, "shifted stencil tmp[j + 1] must NOT fuse");
        assert_eq!(functions, original);
    }

    fn block_mut(function: &mut AbstractFunction, target: BlockId) -> &mut AbstractBlock {
        function
            .blocks
            .iter_mut()
            .find(|block| block.block == target)
            .expect("test block exists")
    }

    #[test]
    fn negative_tail_chain_refuses_unmapped_f2_header_value_in_body() {
        let mut functions = build_tail_chained_machines(false);
        let entry = MachineId::new(1).unwrap();
        // Define a constant in L2's entry block and consume it in L2's body.
        // Without explicit cross-block remapping, raw ValueId(99) would leak into F1.
        let l2_entry = block_mut(&mut functions[2], blk(1));
        let entry_term = l2_entry.operations.pop().unwrap();
        l2_entry
            .operations
            .push(AbstractOperation::IntegerConstant {
                psi_operation: op_id(90),
                observed: None,
                result: val(99),
                scalar_type: u8_ty(),
                value: IntegerValue::Unsigned(7),
            });
        l2_entry.operations.push(entry_term);

        let l2_body = block_mut(&mut functions[2], blk(3));
        let mut rewrote_multiply = false;
        for op in &mut l2_body.operations {
            if let AbstractOperation::IntegerArithmetic { right, .. } = op
                && *right == val(7)
            {
                *right = val(99);
                rewrote_multiply = true;
            }
        }
        assert!(rewrote_multiply);
        let original = functions.clone();
        let fused = fuse_tail_chained_loop_machines(&mut functions, entry, &[]);
        assert_eq!(
            fused, 0,
            "unmapped F2 entry/header scalar value used in F2 body must refuse fusion"
        );
        assert_eq!(functions, original);
    }

    #[test]
    fn negative_tail_chain_refuses_passing_l1_exit_counter_as_l2_invariant() {
        let mut functions = build_tail_chained_machines(false);
        let entry = MachineId::new(1).unwrap();
        // Add a third scalar parameter `extra` to L2, passed L1's exit counter `val(4)`
        // (`l1.iv_header`, which equals `n` on exit, not the loop-body IV `0..n-1`).
        let l2 = &mut functions[2];
        l2.parameters.push(AbstractParameter {
            value: val(50),
            scalar_type: u64_ty(),
        });
        if let Some(AbstractOperation::Jump { bindings, .. }) =
            block_mut(l2, blk(1)).operations.last_mut()
        {
            bindings.push(ValueBinding {
                parameter: val(51),
                argument: val(50),
                scalar_type: u64_ty(),
            });
        }
        block_mut(l2, blk(2)).parameters.push(AbstractParameter {
            value: val(51),
            scalar_type: u64_ty(),
        });
        if let Some(AbstractOperation::Jump { bindings, .. }) =
            block_mut(l2, blk(3)).operations.last_mut()
        {
            bindings.push(ValueBinding {
                parameter: val(51),
                argument: val(51),
                scalar_type: u64_ty(),
            });
        }
        // Pass `l1.iv_header` (`val(4)`) as L2's `extra` argument in L1's exit tail call.
        for op in &mut block_mut(&mut functions[1], blk(4)).operations {
            if let AbstractOperation::CallStructural { arguments, .. } = op {
                arguments.push(val(4));
            }
        }
        let original = functions.clone();
        let fused = fuse_tail_chained_loop_machines(&mut functions, entry, &[]);
        assert_eq!(
            fused, 0,
            "passing L1 exit counter as an L2 loop-invariant argument must refuse fusion"
        );
        assert_eq!(functions, original);
    }

    #[test]
    fn negative_tail_chain_refuses_exposed_provider_or_callable_producer() {
        let mut functions = build_tail_chained_machines(false);
        let entry = MachineId::new(1).unwrap();
        let l1_machine = functions[1].machine;
        let original = functions.clone();
        let fused = fuse_tail_chained_loop_machines(&mut functions, entry, &[l1_machine]);
        assert_eq!(
            fused, 0,
            "externally exposed producer machine must refuse tail-chain fusion"
        );
        assert_eq!(functions, original);
    }

    #[test]
    fn negative_tail_chain_refuses_f2_body_using_iv2_next() {
        let mut functions = build_tail_chained_machines(false);
        let entry = MachineId::new(1).unwrap();
        // Use `l2.iv_next` (`val(10)`) inside a surviving L2 body operation (e.g., as a
        // length operand) so skipping `iv2_next` would leave a dangling reference in F1.
        let l2_body = block_mut(&mut functions[2], blk(3));
        let mut rewrote_write = false;
        for op in &mut l2_body.operations {
            if let AbstractOperation::ByteSequenceWrite { length, .. } = op {
                *length = val(10);
                rewrote_write = true;
            }
        }
        assert!(rewrote_write);
        let original = functions.clone();
        let fused = fuse_tail_chained_loop_machines(&mut functions, entry, &[]);
        assert_eq!(
            fused, 0,
            "F2 body op consuming skipped iv2_next must refuse fusion"
        );
        assert_eq!(functions, original);
    }

    #[test]
    fn flat_map_cross_loop_dependence_matches_exact_pairwise_semantics() {
        let kinds = [AccessKind::Read, AccessKind::Write];
        let indices = [IndexKind::Iv, IndexKind::Other];
        let mut all_access_kinds = Vec::new();
        for kind in kinds {
            for index in indices {
                all_access_kinds.push(MemoryAccess {
                    root_place: place(1),
                    index,
                    kind,
                });
            }
        }
        // Exhaustively compare all 2^4 x 2^4 non-empty subsets of access kinds on one place.
        for mask1 in 1usize..16 {
            let mut b1 = Vec::new();
            let mut flags = FlatMap::new();
            for (bit, acc) in all_access_kinds.iter().enumerate() {
                if (mask1 & (1 << bit)) != 0 {
                    b1.push(MemoryAccess {
                        root_place: acc.root_place,
                        index: acc.index,
                        kind: acc.kind,
                    });
                    record_loop1_access_flags(&mut flags, acc);
                }
            }
            for mask2 in 1usize..16 {
                let mut b2 = Vec::new();
                let mut fast_conflict = false;
                for (bit, acc) in all_access_kinds.iter().enumerate() {
                    if (mask2 & (1 << bit)) != 0 {
                        b2.push(MemoryAccess {
                            root_place: acc.root_place,
                            index: acc.index,
                            kind: acc.kind,
                        });
                        if loop2_access_has_dependence_conflict(&flags, acc) {
                            fast_conflict = true;
                        }
                    }
                }
                let mut pairwise_conflict = false;
                for a1 in &b1 {
                    for a2 in &b2 {
                        if a1.root_place == a2.root_place
                            && !(a1.kind == AccessKind::Read && a2.kind == AccessKind::Read)
                            && (a1.index != IndexKind::Iv || a2.index != IndexKind::Iv)
                        {
                            pairwise_conflict = true;
                        }
                    }
                }
                assert_eq!(
                    fast_conflict, pairwise_conflict,
                    "mismatch for mask1={mask1:#b}, mask2={mask2:#b}"
                );
            }
        }
    }

    #[test]
    fn substitute_and_visit_cover_non_loop_surviving_block_operations() {
        let val_map = [(val(1), val(11)), (val(2), val(12)), (val(3), val(13))]
            .into_iter()
            .collect();
        let place_map = [(
            place(4),
            PlaceTarget {
                place: place(14),
                param_decl: None,
            },
        )]
        .into_iter()
        .collect();

        // NearestIeeeFloatFusedMultiplyAdd must remap all three operands.
        let mut fma = AbstractOperation::NearestIeeeFloatFusedMultiplyAdd {
            psi_operation: op_id(1),
            result: val(20),
            format: semantic_vocabulary::IeeeFloatFormat::Binary64,
            left: val(1),
            right: val(2),
            addend: val(3),
        };
        assert!(substitute_op(&mut fma, &val_map, &place_map));
        let mut used = Vec::new();
        visit_used_scalar_values(&fma, |v| used.push(v));
        assert_eq!(used, vec![val(11), val(12), val(13)]);

        // EstablishRecord must visit and remap scalar and structural field initializers.
        let mut record = AbstractOperation::EstablishRecord {
            psi_operation: op_id(2),
            result: terminal_psi::StructuralOperationResult {
                place: place(21),
                structural_type: semantic_vocabulary::StructuralTypeId::new(1).unwrap(),
                multiplicity: StructuralMultiplicity::Unrestricted,
                qualifications: Vec::new(),
                projected_qualifications: Vec::new(),
                additional_input_qualifications: Vec::new(),
                qualification_establishments: Vec::new(),
                claims: Vec::new(),
            },
            instantiated: abstract_operations::InstantiatedFieldTypes::default(),
            fields: vec![
                terminal_psi::RecordFieldInitializer {
                    field: semantic_vocabulary::StructuralFieldId::new(1).unwrap(),
                    value: RecordFieldValue::Scalar {
                        value: val(1),
                        range_obligation: None,
                    },
                },
                terminal_psi::RecordFieldInitializer {
                    field: semantic_vocabulary::StructuralFieldId::new(2).unwrap(),
                    value: RecordFieldValue::Structural(whole_arg(place(4))),
                },
            ],
        };
        let mut record_used_before = Vec::new();
        visit_used_scalar_values(&record, |v| record_used_before.push(v));
        assert_eq!(record_used_before, vec![val(1)]);
        assert!(substitute_op(&mut record, &val_map, &place_map));
        let mut record_used_after = Vec::new();
        visit_used_scalar_values(&record, |v| record_used_after.push(v));
        assert_eq!(record_used_after, vec![val(11)]);
        let AbstractOperation::EstablishRecord { fields, .. } = &record else {
            unreachable!();
        };
        assert_eq!(
            fields[1].value,
            RecordFieldValue::Structural(whole_arg(place(14)))
        );

        // StructuralCase must remap source, successor structural bindings, and cleanup actions.
        let mut case_op = AbstractOperation::StructuralCase {
            psi_block: blk(1),
            source: place(4),
            path: Vec::new(),
            cases: vec![abstract_operations::AbstractStructuralCaseSuccessor {
                psi_edge: edge(1),
                target: blk(2),
                case: semantic_vocabulary::StructuralCaseId::new(1).unwrap(),
                payloads: Vec::new(),
                structural_bindings: vec![AbstractStructuralBinding {
                    parameter: place(30),
                    argument: whole_arg(place(4)),
                }],
                cleanup_actions: vec![TerminalAffineCleanupAction::DiscardRoot(place(4))],
            }],
        };
        assert!(substitute_op(&mut case_op, &val_map, &place_map));
        let AbstractOperation::StructuralCase { source, cases, .. } = &case_op else {
            unreachable!();
        };
        assert_eq!(*source, place(14));
        assert_eq!(cases[0].structural_bindings[0].argument.place, place(14));
        assert_eq!(
            cases[0].cleanup_actions[0],
            TerminalAffineCleanupAction::DiscardRoot(place(14))
        );

        // OwnedBlockParameter store destination cannot silently remap to a different block.
        let mut owned_store = AbstractOperation::WriteOnlyPrimitiveStore {
            psi_operation: op_id(3),
            destination: StructuralScalarStoreDestination::OwnedBlockParameter {
                block: blk(5),
                parameter: param_decl(place(4), 0, StructuralAccess::Owned),
            },
            path: Vec::new(),
            value: AbstractResult {
                value: val(1),
                scalar_type: u64_ty(),
            },
            range_obligation: None,
        };
        let AbstractOperation::WriteOnlyPrimitiveStore { destination, .. } = &owned_store else {
            unreachable!();
        };
        assert!(!can_substitute_store_destination(destination, &place_map));
        assert!(!substitute_op(&mut owned_store, &val_map, &place_map));
    }
}
