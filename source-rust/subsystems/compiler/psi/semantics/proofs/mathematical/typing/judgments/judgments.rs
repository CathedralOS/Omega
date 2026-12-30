// Iterative judgment engine (`infer`, `check`, `convert`) and scope-keyed
// inference cache (`InferredTypes`) for the mathematical proof kernel.
//
// Rather than recursing on the host stack, we execute typing and conversion as
// an explicit state machine in `driver.rs`: `Operation` names the current goal,
// `Pending` frames hold suspended continuations, and `SpineBuffers` stores
// peeled `Apply` spines and elimination payloads in flat reusable vectors.
// `VerifyScratch` pools both the `JudgmentStack` and `InferredTypes` per thread
// (up to 4 slots) so signature and proof checking reuse buffers across queries.
//
// `InferredTypes` memoizes inferred types per `(InferenceScope, TermHandle)`
// within one signature/universe scope. Closed terms (`InferenceScope(0)`) and
// the fixed assumption prefix (`PROOF_BASE_SCOPE`) share a stamped dense vector
// (`scope_zero`) for newly allocated local terms (`index > existing_terms`),
// while pre-existing terms stay sparse in `FlatOpenMap` so touching one
// high-index term in a large arena never allocates a full-arena table. Bumping
// `scope_zero_stamp` or `base_scope_stamp` invalidates entries in O(1) without
// zeroing the vector; nested local binders intern scope IDs through a trie in
// `scopes` keyed by `(parent_scope, binder_domain)`.

// Scope boundary: this module owns the iterative judgment machine, continuation
// framing, and per-drive inference caching. Leaf typing, `Context`, `CoreError`,
// and public entry points live in `typing.rs`; weak-head normalization and
// reduction budgets live in `conversion/`.

// Companion files: `driver.rs` runs the main loop and `Apply`-spine advancement;
// `operations.rs` dispatches each `Operation`; `inferred_frames.rs` and
// `compared.rs` resume continuations after inference and conversion;
// `comparison.rs` implements the type-directed conversion state machine.

//! Infer, check and compare mathematical terms in the supplied context.

mod compared;
mod comparison;
mod driver;
mod inferred_frames;
mod operations;

use std::cell::RefCell;

use super::{
    Context, CoreError, box_body_type, infer_leaf_type, inferred_sort, inferred_sort_handle,
    inferred_sort_is_strict,
};
use crate::conversion::{Budget, weak_head_normalize};
use crate::substitution::{instantiate, shift, substitute};
use crate::term::{Sort, Term, TermArena, TermHandle};
use driver::{advance_apply_spine, drive_in_context, drive_in_mut_context, try_infer_trivial_leaf};

pub(super) fn infer(
    arena: &mut TermArena,
    context: &Context,
    term: TermHandle,
    budget: &mut Budget,
) -> Result<TermHandle, CoreError> {
    drive(arena, context, Operation::Infer(term), budget, &|_| false)
        .map(JudgmentValue::require_inferred)
}

pub(super) fn check(
    arena: &mut TermArena,
    context: &Context,
    term: TermHandle,
    expected: TermHandle,
    budget: &mut Budget,
) -> Result<(), CoreError> {
    drive(
        arena,
        context,
        Operation::Check { term, expected },
        budget,
        &|_| false,
    )
    .map(JudgmentValue::require_checked)
}

pub(super) fn convert(
    arena: &mut TermArena,
    context: &Context,
    left: TermHandle,
    right: TermHandle,
    shared_type: TermHandle,
    budget: &mut Budget,
    retained: &impl Fn(u32) -> bool,
) -> Result<bool, CoreError> {
    let query = comparison::Query {
        terms: comparison::Terms { left, right },
        shared_type,
        retained: comparison::Retention::Caller,
    };
    // A public conversion question owns both operand judgments. Internal
    // comparisons already have their premises from typing continuations.
    drive(
        arena,
        context,
        Operation::CheckConversion(query),
        budget,
        retained,
    )
    .map(JudgmentValue::require_converted)
}

fn drive(
    arena: &mut TermArena,
    context: &Context,
    operation: Operation,
    budget: &mut Budget,
    caller_retained: &impl Fn(u32) -> bool,
) -> Result<JudgmentValue, CoreError> {
    drive_in_context(
        arena,
        context,
        operation,
        budget,
        &mut InferredTypes::under_arena(arena, context),
        caller_retained,
    )
}

#[derive(Default)]
pub(super) struct SpineBuffers {
    pub(super) args: Vec<TermHandle>, // Peeled `Apply` arguments in left-to-right application order.
    eliminations: Vec<IdentityElimination>, // Side storage keeping `Pending` enum size small.
    motive_uses: Vec<MotiveUse>,      // Side storage for `MotiveType`/`MotiveDomain` frames.
    identity_motives: Vec<IdentityMotiveFrame>, // Side storage for `IdentityMotiveDomain` frames.
}

impl SpineBuffers {
    #[inline]
    pub(super) fn clear(&mut self) {
        self.args.clear();
        self.eliminations.clear();
        self.motive_uses.clear();
        self.identity_motives.clear();
    }

    #[inline]
    pub(super) fn truncate(&mut self, len: usize) {
        self.args.truncate(len);
    }

    #[inline]
    fn push_elimination(&mut self, elimination: IdentityElimination) -> u32 {
        let index = u32::try_from(self.eliminations.len()).expect("elimination stack overflow");
        self.eliminations.push(elimination);
        index
    }

    #[inline]
    fn push_motive_use(&mut self, use_kind: MotiveUse) -> u32 {
        let index = u32::try_from(self.motive_uses.len()).expect("motive use stack overflow");
        self.motive_uses.push(use_kind);
        index
    }

    #[inline]
    fn push_identity_motive(&mut self, frame: IdentityMotiveFrame) -> u32 {
        let index =
            u32::try_from(self.identity_motives.len()).expect("identity motive stack overflow");
        self.identity_motives.push(frame);
        index
    }
}

#[derive(Clone, Copy)]
pub(super) struct ApplySpineState {
    pub(super) spine_root: TermHandle, // Outermost application, walked only on failure.
    pub(super) args_start: u32,        // Starting slice index in `SpineBuffers::args`.
    pub(super) args_len: u32,          // Number of peeled arguments in this spine.
    pub(super) next_arg: u32,          // Offset (`0..args_len`) of the next argument to check.
    pub(super) applied_base: u32, // Absolute index in `args` of the first argument not yet substituted into `raw_type`.
}

impl ApplySpineState {
    /// Recover the application prefix without keeping a second stack of handles.
    /// The arguments already peeled from this spine are in source order.
    fn current_application(&self, arena: &TermArena) -> TermHandle {
        let mut application = self.spine_root;
        for _ in self.next_arg + 1..self.args_len {
            let crate::KernelTerm::Apply { function, .. } = arena.node(application) else {
                break;
            };
            application = function.handle();
        }
        application
    }
}

#[derive(Default)]
pub(crate) struct JudgmentStack {
    pending: Vec<Pending>,
    spines: SpineBuffers,
}

impl JudgmentStack {
    #[inline]
    pub(crate) fn term_stack_mut(&mut self) -> &mut Vec<TermHandle> {
        &mut self.spines.args
    }
    pub(crate) fn new() -> Self {
        Self::default()
    }
}

pub(crate) struct JudgmentScratch<'a> {
    pub(crate) stack: &'a mut JudgmentStack,
    pub(crate) inferred: &'a mut InferredTypes,
}

pub(crate) struct VerifyScratch {
    pub(crate) inferred: InferredTypes,
    pub(crate) stack: JudgmentStack,
    pub(crate) verified_sort_tys: arena::EpochMarks,
    pub(crate) delta_declarations: Vec<crate::signature::Declaration>,
}

impl Default for VerifyScratch {
    fn default() -> Self {
        Self {
            inferred: InferredTypes::default(),
            stack: JudgmentStack::default(),
            verified_sort_tys: arena::EpochMarks::new(0),
            delta_declarations: Vec::new(),
        }
    }
}

std::thread_local! {
    static VERIFY_SCRATCH_POOL: RefCell<Vec<VerifyScratch>> = const { RefCell::new(Vec::new()) };
}

pub(crate) fn purge_thread_local_scratch() {
    let _ = VERIFY_SCRATCH_POOL.try_with(|pool| {
        if let Ok(mut entries) = pool.try_borrow_mut() {
            *entries = Vec::new();
        }
    });
}

pub(crate) struct PooledVerifyScratch {
    scratch: Option<VerifyScratch>,
}

impl PooledVerifyScratch {
    #[inline]
    pub(crate) fn acquire(arena: &TermArena) -> Self {
        let mut scratch = VERIFY_SCRATCH_POOL
            .with(|pool| pool.borrow_mut().pop())
            .unwrap_or_default();
        scratch.inferred.reset_for_arena(arena);
        scratch.stack.pending.clear();
        scratch.stack.spines.clear();
        Self {
            scratch: Some(scratch),
        }
    }

    #[inline]
    pub(crate) fn get_mut(&mut self) -> &mut VerifyScratch {
        self.scratch
            .as_mut()
            .expect("pooled verify scratch stays live until drop")
    }
}

impl Drop for PooledVerifyScratch {
    #[inline]
    fn drop(&mut self) {
        if let Some(scratch) = self.scratch.take() {
            let _ = VERIFY_SCRATCH_POOL.try_with(|pool| {
                let mut pool = pool.borrow_mut();
                if pool.len() < 4 {
                    pool.push(scratch);
                }
            });
        }
    }
}

impl VerifyScratch {
    #[inline]
    pub(crate) fn acquire(arena: &TermArena) -> PooledVerifyScratch {
        PooledVerifyScratch::acquire(arena)
    }
}

pub(crate) fn infer_sort_handle_with_stack(
    arena: &mut TermArena,
    context: &mut Context,
    stack: &mut JudgmentStack,
    term: TermHandle,
    budget: &mut Budget,
    inferred: &mut InferredTypes,
) -> Result<TermHandle, CoreError> {
    let type_term = drive_in_mut_context(
        arena,
        context,
        stack,
        Operation::Infer(term),
        budget,
        inferred,
        &|_| false,
    )?
    .require_inferred();
    inferred_sort_handle(arena, context, term, type_term, budget)
}

pub(crate) fn check_formed_with_stack(
    arena: &mut TermArena,
    context: &mut Context,
    scratch: JudgmentScratch<'_>,
    term: TermHandle,
    expected: TermHandle,
    expected_sort: TermHandle,
    budget: &mut Budget,
) -> Result<(), CoreError> {
    drive_in_mut_context(
        arena,
        context,
        scratch.stack,
        Operation::CheckFormed {
            term,
            expected,
            sort: Some(expected_sort),
        },
        budget,
        scratch.inferred,
        &|_| false,
    )
    .map(JudgmentValue::require_checked)
}

pub(crate) fn check_proof_evidence_context(
    arena: &mut TermArena,
    mut context: Context,
    bindings: &[TermHandle],
    term: TermHandle,
    expected: TermHandle,
    budget: &mut Budget,
) -> Result<(), CoreError> {
    let mut pooled = VerifyScratch::acquire(arena);
    let scratch = pooled.get_mut();
    check_proof_evidence_context_with_stack(
        arena,
        &mut context,
        bindings,
        term,
        expected,
        budget,
        JudgmentScratch {
            stack: &mut scratch.stack,
            inferred: &mut scratch.inferred,
        },
    )
}

pub(crate) fn check_proof_evidence_context_with_stack(
    arena: &mut TermArena,
    context: &mut Context,
    bindings: &[TermHandle],
    term: TermHandle,
    expected: TermHandle,
    budget: &mut Budget,
    scratch: JudgmentScratch<'_>,
) -> Result<(), CoreError> {
    let JudgmentScratch { stack, inferred } = scratch;
    // Each binding and the final proof use the same checked signature.
    // The scope key distinguishes terms under different binder prefixes.
    let checked_signature = context.signature().is_checked();
    context.set_checked_environment(checked_signature);
    for &binding in bindings {
        let type_term = drive_in_mut_context(
            arena,
            context,
            stack,
            Operation::Infer(binding),
            budget,
            inferred,
            &|_| false,
        )?
        .require_inferred();
        inferred_sort_handle(arena, context, binding, type_term, budget)?;
        context.bindings.push(binding);
    }
    if !bindings.is_empty() {
        inferred.enter_base_scope(context.bindings.len());
    }
    let result = drive_in_mut_context(
        arena,
        context,
        stack,
        Operation::Check { term, expected },
        budget,
        inferred,
        &|_| false,
    )
    .map(JudgmentValue::require_checked);
    if !bindings.is_empty() {
        inferred.clear_scoped();
    }
    result
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct InferenceScope(u32);

/// Sentinel scope for the fixed assumption prefix of a proof obligation
/// (`initial_bindings > 0` and `context.bindings.len() == initial_bindings`),
/// backed by dense O(1) indexing and O(1) stamp clearing on `clear_scoped()`.
const PROOF_BASE_SCOPE: InferenceScope = InferenceScope(u32::MAX);

trait FlatMapKey: Copy + Eq {
    fn hash_slot(self) -> usize;
}

impl FlatMapKey for TermHandle {
    #[inline]
    fn hash_slot(self) -> usize {
        let handle_bits = (self.arena_index() as u64) | ((self.generation() as u64) << 32);
        let mixed = handle_bits.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        (mixed ^ (mixed >> 32)) as usize
    }
}

impl FlatMapKey for (InferenceScope, TermHandle) {
    #[inline]
    fn hash_slot(self) -> usize {
        let scope_bits = self.0.0 as u64;
        let handle_bits = (self.1.arena_index() as u64) | ((self.1.generation() as u64) << 32);
        let mixed = scope_bits.wrapping_mul(0x9e37_79b9_7f4a_7c15)
            ^ handle_bits.wrapping_mul(0x517c_c1b7_2722_0a95);
        (mixed ^ (mixed >> 32)) as usize
    }
}

const FLAT_MAP_LINEAR_LIMIT: usize = 8;

/// Flat open-addressed table staying zero-allocation when empty, scanning
/// linearly up to 8 entries without a bucket table, and spilling to a
/// power-of-two `buckets: Vec<u32>` (`0` = empty, `entry - 1` = index in
/// `entries`) for larger scopes while retaining capacity across `clear()`.
struct FlatOpenMap<K: FlatMapKey, V: Copy> {
    entries: Vec<(K, V)>, // Dense key-value storage; scanned linearly while `buckets.is_empty()`.
    buckets: Vec<u32>, // Power-of-2 open-addressed index table (`0` = empty, `entry - 1` = index in `entries`).
}

impl<K: FlatMapKey, V: Copy> Default for FlatOpenMap<K, V> {
    #[inline]
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            buckets: Vec::new(),
        }
    }
}

impl<K: FlatMapKey, V: Copy> FlatOpenMap<K, V> {
    #[inline]
    fn len(&self) -> usize {
        self.entries.len()
    }

    #[cfg(test)]
    #[inline]
    fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    #[inline]
    fn clear(&mut self) {
        if self.entries.capacity() > 512 || self.buckets.len() > 1024 {
            self.entries = Vec::new();
            self.buckets = Vec::new();
            return;
        }
        if !self.entries.is_empty() {
            self.entries.clear();
            if !self.buckets.is_empty() {
                self.buckets.fill(0);
            }
        }
    }

    #[inline]
    fn get(&self, key: K) -> Option<V> {
        if self.buckets.is_empty() {
            for &(k, v) in &self.entries {
                if k == key {
                    return Some(v);
                }
            }
            return None;
        }
        let mask = self.buckets.len() - 1;
        let mut slot = key.hash_slot() & mask;
        loop {
            let entry = self.buckets[slot];
            if entry == 0 {
                return None;
            }
            let (entry_key, entry_value) = self.entries[(entry - 1) as usize];
            if entry_key == key {
                return Some(entry_value);
            }
            slot = (slot + 1) & mask;
        }
    }

    #[inline]
    fn insert(&mut self, key: K, value: V) {
        if self.buckets.is_empty() {
            for (k, v) in &mut self.entries {
                if *k == key {
                    *v = value;
                    return;
                }
            }
            if self.entries.len() < FLAT_MAP_LINEAR_LIMIT {
                self.entries.push((key, value));
                return;
            }
            self.grow_buckets(32);
        }
        if (self.entries.len() + 1) * 2 > self.buckets.len() {
            let new_len = (self.buckets.len() * 2).max(32);
            self.grow_buckets(new_len);
        }
        let mask = self.buckets.len() - 1;
        let mut slot = key.hash_slot() & mask;
        loop {
            let entry = self.buckets[slot];
            if entry == 0 {
                self.entries.push((key, value));
                debug_assert!(self.entries.len() <= u32::MAX as usize);
                self.buckets[slot] = self.entries.len() as u32;
                return;
            }
            let entry_index = (entry - 1) as usize;
            if self.entries[entry_index].0 == key {
                self.entries[entry_index].1 = value;
                return;
            }
            slot = (slot + 1) & mask;
        }
    }

    #[inline]
    fn get_or_insert(&mut self, key: K, default: V) -> V {
        if self.buckets.is_empty() {
            for &(k, v) in &self.entries {
                if k == key {
                    return v;
                }
            }
            if self.entries.len() < FLAT_MAP_LINEAR_LIMIT {
                self.entries.push((key, default));
                return default;
            }
            self.grow_buckets(32);
        }
        if (self.entries.len() + 1) * 2 > self.buckets.len() {
            let new_len = (self.buckets.len() * 2).max(32);
            self.grow_buckets(new_len);
        }
        let mask = self.buckets.len() - 1;
        let mut slot = key.hash_slot() & mask;
        loop {
            let entry = self.buckets[slot];
            if entry == 0 {
                self.entries.push((key, default));
                debug_assert!(self.entries.len() <= u32::MAX as usize);
                self.buckets[slot] = self.entries.len() as u32;
                return default;
            }
            let (entry_key, entry_value) = self.entries[(entry - 1) as usize];
            if entry_key == key {
                return entry_value;
            }
            slot = (slot + 1) & mask;
        }
    }

    #[cold]
    #[inline(never)]
    fn grow_buckets(&mut self, new_len: usize) {
        self.buckets.clear();
        self.buckets.resize(new_len, 0);
        let mask = new_len - 1;
        for (index, &(key, _)) in self.entries.iter().enumerate() {
            let mut slot = key.hash_slot() & mask;
            while self.buckets[slot] != 0 {
                slot = (slot + 1) & mask;
            }
            self.buckets[slot] = (index + 1) as u32;
        }
    }
}

const MAX_DENSE_LOCAL_DELTA: usize = 8_192;
const MAX_RETAINED_SCOPE_ZERO: usize = 4_096;

#[derive(Clone, Copy)]
struct ScopeZeroSlot {
    stamp: u32, // Matches `scope_zero_stamp` (bit 31 clear) or `base_scope_stamp` (bit 31 set) when live.
    generation: u32, // Handle generation guard preventing stale slot reuse.
    ty: TermHandle,
}

impl ScopeZeroSlot {
    const EMPTY: Self = Self {
        stamp: 0,
        generation: 0,
        ty: TermHandle::invalid(),
    };
}

#[inline]
fn dense_existing_terms(arena: &TermArena) -> usize {
    let base = arena.base_len_u32() as usize;
    let term_count = arena.len();
    // For frozen-prefix delta arenas, the local suffix (`base + 1..=len`) holds
    // the obligation's own terms; indexing it directly avoids hash probing on
    // every local scope-0 inference while keeping the frozen prefix sparse.
    if base > 0 && term_count.saturating_sub(base) <= MAX_DENSE_LOCAL_DELTA {
        base
    } else {
        term_count
    }
}

/// One drive keeps its signature, universe scope and initial bindings.
/// Inference and comparison can both extend that context. Distinguish
/// their actual local bindings even at the same depth.
pub(crate) struct InferredTypes {
    initial_bindings: usize,
    // A judgment may touch only one high-index term from a large local arena.
    // Index pre-existing terms by full handle and allocate dense slots only
    // for the suffix created after `existing_terms`. Handles are one-based.
    existing_terms: usize,
    scopes: FlatOpenMap<(InferenceScope, TermHandle), InferenceScope>, // Trie mapping `(parent_scope, domain)` to a unique nested scope ID.
    active_bindings: Vec<(TermHandle, InferenceScope)>, // Cached path from `initial_bindings` to the last queried `context.bindings`.
    existing_scope_zero: FlatOpenMap<TermHandle, TermHandle>, // Sparse cache for closed terms with `arena_index <= existing_terms`.
    existing_base_scope: FlatOpenMap<TermHandle, TermHandle>, // Sparse cache for `PROOF_BASE_SCOPE` terms with `arena_index <= existing_terms`.
    scope_zero: Vec<ScopeZeroSlot>, // Dense stamped cache for terms with `arena_index > existing_terms`.
    scope_zero_stamp: u32, // Monotonic stamp in `1..BASE_SCOPE_STAMP_BIT` for closed terms.
    base_scope_stamp: u32, // Monotonic stamp with `BASE_SCOPE_STAMP_BIT` set for `PROOF_BASE_SCOPE` terms.
    types: FlatOpenMap<(InferenceScope, TermHandle), TermHandle>, // General cache for nested non-base scopes.
}

const BASE_SCOPE_STAMP_BIT: u32 = 1u32 << 31;

impl Default for InferredTypes {
    fn default() -> Self {
        Self {
            initial_bindings: 0,
            existing_terms: 0,
            scopes: FlatOpenMap::default(),
            active_bindings: Vec::new(),
            existing_scope_zero: FlatOpenMap::default(),
            existing_base_scope: FlatOpenMap::default(),
            scope_zero: Vec::new(),
            scope_zero_stamp: 1,
            base_scope_stamp: BASE_SCOPE_STAMP_BIT | 1,
            types: FlatOpenMap::default(),
        }
    }
}

impl InferredTypes {
    pub(crate) fn for_arena(arena: &TermArena) -> Self {
        Self {
            existing_terms: dense_existing_terms(arena),
            ..Self::default()
        }
    }

    pub(crate) fn clear_scoped(&mut self) {
        self.initial_bindings = 0;
        self.scopes.clear();
        self.active_bindings.clear();
        self.existing_base_scope.clear();
        if !self.scope_zero.is_empty() {
            if self.base_scope_stamp == u32::MAX {
                for entry in &mut self.scope_zero {
                    if (entry.stamp & BASE_SCOPE_STAMP_BIT) != 0 {
                        entry.stamp = 0;
                    }
                }
                self.base_scope_stamp = BASE_SCOPE_STAMP_BIT | 1;
            } else {
                self.base_scope_stamp += 1;
            }
        }
        self.types.clear();
    }

    /// Promotes a fixed non-empty assumption prefix to the O(1) base scope
    /// while preserving closed-term inferences stored in `scope_zero`.
    #[inline]
    pub(crate) fn enter_base_scope(&mut self, bindings_len: usize) {
        self.clear_scoped();
        self.initial_bindings = bindings_len;
    }

    pub(crate) fn reset_for_arena(&mut self, arena: &TermArena) {
        self.initial_bindings = 0;
        let next_existing = dense_existing_terms(arena);
        self.existing_terms = next_existing;
        self.scopes.clear();
        self.active_bindings.clear();
        self.existing_scope_zero.clear();
        self.existing_base_scope.clear();
        if self.scope_zero.capacity() > MAX_RETAINED_SCOPE_ZERO {
            self.scope_zero = Vec::new();
            self.scope_zero_stamp = 1;
            self.base_scope_stamp = BASE_SCOPE_STAMP_BIT | 1;
        } else if (arena.base_len_u32() == 0 && next_existing == arena.len())
            || self.scope_zero_stamp == BASE_SCOPE_STAMP_BIT - 1
            || self.base_scope_stamp == u32::MAX
        {
            self.scope_zero.clear();
            self.scope_zero_stamp = 1;
            self.base_scope_stamp = BASE_SCOPE_STAMP_BIT | 1;
        } else {
            self.scope_zero_stamp += 1;
            self.base_scope_stamp += 1;
        }
        self.types.clear();
    }

    #[inline]
    fn is_base_scope(&self, context: &Context) -> bool {
        context.bindings.len() == self.initial_bindings
    }

    #[inline]
    fn base_scope(&self) -> InferenceScope {
        if self.initial_bindings == 0 {
            InferenceScope(0)
        } else {
            PROOF_BASE_SCOPE
        }
    }

    #[inline]
    fn scope_for_term(
        &mut self,
        arena: &TermArena,
        context: &Context,
        term: TermHandle,
    ) -> InferenceScope {
        if context.bindings.len() == self.initial_bindings {
            self.base_scope()
        } else if arena.required_bindings(term) == Some(0) {
            InferenceScope(0)
        } else {
            self.scope(context)
        }
    }

    #[cfg(test)]
    fn under(context: &Context) -> Self {
        Self {
            initial_bindings: context.len(),
            ..Self::default()
        }
    }

    fn under_arena(arena: &TermArena, context: &Context) -> Self {
        Self {
            initial_bindings: context.len(),
            existing_terms: dense_existing_terms(arena),
            ..Self::default()
        }
    }

    #[inline]
    fn get_scope_zero(&self, term: TermHandle) -> Option<TermHandle> {
        let index = term.arena_index() as usize;
        if index <= self.existing_terms {
            return self.existing_scope_zero.get(term);
        }
        let entry = *self.scope_zero.get(index - self.existing_terms - 1)?;
        (entry.stamp == self.scope_zero_stamp && entry.generation == term.generation())
            .then_some(entry.ty)
    }

    #[inline]
    fn get(&self, scope: InferenceScope, term: TermHandle) -> Option<TermHandle> {
        if scope.0 == 0 {
            self.get_scope_zero(term)
        } else if scope == PROOF_BASE_SCOPE {
            let index = term.arena_index() as usize;
            if index <= self.existing_terms {
                return self
                    .existing_base_scope
                    .get(term)
                    .or_else(|| self.existing_scope_zero.get(term));
            }
            let entry = *self.scope_zero.get(index - self.existing_terms - 1)?;
            ((entry.stamp == self.base_scope_stamp || entry.stamp == self.scope_zero_stamp)
                && entry.generation == term.generation())
            .then_some(entry.ty)
        } else {
            self.types.get((scope, term))
        }
    }

    #[inline]
    fn insert(&mut self, scope: InferenceScope, term: TermHandle, ty: TermHandle) {
        if scope.0 == 0 || scope == PROOF_BASE_SCOPE {
            let index = term.arena_index() as usize;
            if index <= self.existing_terms {
                if scope.0 == 0 {
                    self.existing_scope_zero.insert(term, ty);
                } else {
                    self.existing_base_scope.insert(term, ty);
                }
                return;
            }
            let slot = index - self.existing_terms - 1;
            if slot >= self.scope_zero.len() {
                self.scope_zero.resize(slot + 1, ScopeZeroSlot::EMPTY);
            }
            let stamp = if scope.0 == 0 {
                self.scope_zero_stamp
            } else {
                self.base_scope_stamp
            };
            self.scope_zero[slot] = ScopeZeroSlot {
                stamp,
                generation: term.generation(),
                ty,
            };
        } else {
            self.types.insert((scope, term), ty);
        }
    }

    #[inline]
    fn scope(&mut self, context: &Context) -> InferenceScope {
        let bindings = &context.bindings[self.initial_bindings..];
        if bindings.is_empty() {
            if !self.active_bindings.is_empty() {
                self.active_bindings.clear();
            }
            return InferenceScope(0);
        }
        let mut common = 0;
        while common < self.active_bindings.len()
            && common < bindings.len()
            && self.active_bindings[common].0 == bindings[common]
        {
            common += 1;
        }
        self.active_bindings.truncate(common);
        let mut scope = self
            .active_bindings
            .last()
            .map_or(InferenceScope(0), |&(_, scope)| scope);
        for &binding in &bindings[common..] {
            let next = InferenceScope(
                u32::try_from(self.scopes.len() + 1).expect("inference scope overflow"),
            );
            scope = self.scopes.get_or_insert((scope, binding), next);
            self.active_bindings.push((binding, scope));
        }
        scope
    }
}

#[test]
fn only_binders_introduced_during_inference_receive_scope_keys() {
    let mut arena = TermArena::new();
    let two = arena.insert(Term::Two);
    let empty = arena.insert(Term::Empty);
    let mut context = Context::empty();
    context.bindings.resize(2_048, two);
    let mut inferred = InferredTypes::under(&context);
    let base = inferred.scope(&context);
    assert!(inferred.scopes.is_empty());

    let first = inferred.scope(&context.extend(two));
    let second = inferred.scope(&context.extend(empty));
    assert_ne!(first, second);
    assert_eq!(inferred.scope(&context.extend(two)), first);
    assert_eq!(inferred.scope(&context), base);
    assert_eq!(inferred.scopes.len(), 2);
}

#[test]
fn flat_inferred_types_spills_buckets_and_preserves_scope_zero_across_clear_scoped() {
    let mut arena = TermArena::new();
    let base_type = arena.insert(Term::Two);
    let mut context = Context::empty();
    let mut inferred = InferredTypes::for_arena(&arena);
    inferred.insert(InferenceScope(0), base_type, base_type);
    assert_eq!(inferred.get(InferenceScope(0), base_type), Some(base_type));

    // Create 20 distinct scopes (> FLAT_MAP_LINEAR_LIMIT = 8) so both `scopes`
    // and `types` spill and rehash their open-addressed bucket tables.
    let mut handles = Vec::new();
    let mut scope_ids = Vec::new();
    for var_index in 0..20u32 {
        let var_term = arena.insert(Term::Variable(var_index));
        handles.push(var_term);
        let sc = inferred.scope(&context.extend(var_term));
        scope_ids.push(sc);
        inferred.insert(sc, var_term, base_type);
    }
    for (scope_index, (&var_term, &sc)) in handles.iter().zip(scope_ids.iter()).enumerate() {
        assert_eq!(
            inferred.scope(&context.extend(var_term)),
            sc,
            "scope {scope_index}"
        );
        assert_eq!(inferred.get(sc, var_term), Some(base_type));
    }
    // `clear_scoped` wipes scoped entries & trie but retains scope-zero cache.
    inferred.clear_scoped();
    assert!(inferred.scopes.is_empty());
    assert_eq!(inferred.get(InferenceScope(0), base_type), Some(base_type));
    assert_eq!(inferred.get(scope_ids[0], handles[0]), None);
    // Re-inserting into cleared spilled buckets works cleanly.
    context.bindings.push(handles[0]);
    let reopened = inferred.scope(&context);
    assert_eq!(reopened, InferenceScope(1));
    inferred.insert(reopened, handles[0], handles[1]);
    assert_eq!(inferred.get(reopened, handles[0]), Some(handles[1]));

    // Sparse O(dirty) clear and dense full-fill clear both leave the map empty and reusable.
    let mut map = FlatOpenMap::<TermHandle, TermHandle>::default();
    for entry_num in 1..=40u32 {
        let key = TermHandle::from_parts(entry_num, 1);
        let value_handle = TermHandle::from_parts(entry_num + 100, 1);
        map.insert(key, value_handle);
    }
    assert_eq!(map.len(), 40);
    // Overwrite in place does not inflate len/dirty.
    map.insert(TermHandle::from_parts(5, 1), TermHandle::from_parts(999, 1));
    assert_eq!(map.len(), 40);
    assert_eq!(
        map.get(TermHandle::from_parts(5, 1)),
        Some(TermHandle::from_parts(999, 1))
    );
    // Dense clear (dirty * 4 > slots.len()).
    map.clear();
    assert!(map.is_empty());
    assert_eq!(map.get(TermHandle::from_parts(5, 1)), None);
    // Sparse O(dirty) clear (2 entries in a 128-slot table).
    map.insert(TermHandle::from_parts(7, 1), TermHandle::from_parts(70, 1));
    map.insert(TermHandle::from_parts(9, 1), TermHandle::from_parts(90, 1));
    assert_eq!(map.len(), 2);
    assert_eq!(
        map.get(TermHandle::from_parts(7, 1)),
        Some(TermHandle::from_parts(70, 1))
    );
    map.clear();
    assert!(map.is_empty());
    assert_eq!(map.get(TermHandle::from_parts(7, 1)), None);
    assert_eq!(map.get(TermHandle::from_parts(9, 1)), None);
}

#[test]
fn apply_spine_matches_dependent_telescope_and_reports_exact_errors() {
    let mut arena = TermArena::new();
    let two = arena.insert(Term::Two);
    let zero = arena.insert(Term::TwoZero);
    let one = arena.insert(Term::TwoOne);
    let v0 = arena.insert(Term::Variable(0));
    let v1 = arena.insert(Term::Variable(1));
    let v2 = arena.insert(Term::Variable(2));
    // Dependent 3-argument function type:
    // Π (a : Two). Π (b : Two). Π (p : Id Two a b). Id Two b a
    let return_type = arena.insert(Term::Id {
        ty: two,
        left: v1,
        right: v2,
    });
    let dom_p = arena.insert(Term::Id {
        ty: two,
        left: v1,
        right: v0,
    });
    let pi2 = arena.insert(Term::Pi {
        domain: dom_p,
        codomain: return_type,
    });
    let pi1 = arena.insert(Term::Pi {
        domain: two,
        codomain: pi2,
    });
    let function_type = arena.insert(Term::Pi {
        domain: two,
        codomain: pi1,
    });
    let refl_zero = arena.insert(Term::Refl {
        ty: two,
        value: zero,
    });
    let mut context = Context::empty().extend(function_type);
    context.set_checked_environment(true);
    let fn_var = arena.insert(Term::Variable(0));
    let app1 = arena.insert(Term::Apply {
        function: fn_var,
        argument: zero,
    });
    let app2 = arena.insert(Term::Apply {
        function: app1,
        argument: zero,
    });
    let app3 = arena.insert(Term::Apply {
        function: app2,
        argument: refl_zero,
    });
    let expected = arena.insert(Term::Id {
        ty: two,
        left: zero,
        right: zero,
    });
    let inferred = infer(&mut arena, &context, app3, &mut Budget::default()).unwrap();
    assert_eq!(inferred, expected);

    // Negative twin 1: mismatched dependent third argument refuses with exact domain.
    let bad_app2 = arena.insert(Term::Apply {
        function: app1,
        argument: one,
    });
    let bad_app3 = arena.insert(Term::Apply {
        function: bad_app2,
        argument: refl_zero,
    });
    let expected_bad_dom = arena.insert(Term::Id {
        ty: two,
        left: zero,
        right: one,
    });
    assert_eq!(
        infer(&mut arena, &context, bad_app3, &mut Budget::default()),
        Err(CoreError::ArgumentTypeMismatch {
            application: bad_app3,
            bindings: Box::new([function_type]),
            expected: expected_bad_dom,
            actual: expected,
        })
    );

    // Negative twin 2: over-applied spine reports exact intermediate prefix handle.
    let over_applied = arena.insert(Term::Apply {
        function: app3,
        argument: zero,
    });
    assert_eq!(
        infer(&mut arena, &context, over_applied, &mut Budget::default()),
        Err(CoreError::NotAFunction {
            function: app3,
            actual_type: expected,
        })
    );
}

enum Formation {
    Pi,
    Sigma,
}

enum Layer {
    Squash,
    Box,
}

enum IdentityUse {
    Formation { left: TermHandle, right: TermHandle },
    Reflexivity { value: TermHandle },
}

#[derive(Clone, Copy)]
struct IdentityElimination {
    motive: TermHandle,
    base: TermHandle,
    endpoint: TermHandle,
    proof: TermHandle,
    ty: TermHandle,
    fixed: TermHandle,
}

#[derive(Clone, Copy)]
enum MotiveUse {
    Identity(u32),
    Two {
        zero_branch: TermHandle,
        one_branch: TermHandle,
        scrutinee: TermHandle,
    },
    Box {
        payload: TermHandle,
        body: TermHandle,
        scrutinee: TermHandle,
    },
}

#[derive(Clone, Copy)]
struct IdentityMotiveFrame {
    elim: u32,
    proof_domain: TermHandle,
    motive_codomain: TermHandle,
    expected_domain: TermHandle,
    prefix: usize,
}

struct ConversionLeftFrame {
    query: comparison::Query,
    shared_sort: TermHandle,
}

struct ConversionRightFrame {
    query: comparison::Query,
    shared_sort: TermHandle,
}

struct CheckLambdaAnnotationFrame {
    domain: TermHandle,
    body: TermHandle,
    expected_domain: TermHandle,
    codomain: TermHandle,
    shared_domain: TermHandle,
}

enum Compared {
    Endpoint {
        elim: u32,
        recorded: TermHandle,
    },
    IdentityMotive(u32),
    Motive {
        motive: TermHandle,
        domain: TermHandle,
        codomain: TermHandle,
        scrutinee_type: TermHandle,
        use_idx: u32,
    },
    Argument {
        application: TermHandle,
        domain: TermHandle,
        codomain: TermHandle,
        argument: TermHandle,
        argument_type: TermHandle,
    },
    SpineArgument {
        state: ApplySpineState,
        domain: TermHandle,
        codomain: TermHandle,
        argument_type: TermHandle,
    },
    Annotation {
        domain: TermHandle,
        body: TermHandle,
        expected_domain: TermHandle,
        codomain: TermHandle,
    },
    Check {
        expected: TermHandle,
        actual: TermHandle,
    },
}

enum Pending {
    RememberInference {
        scope: InferenceScope,
        term: TermHandle,
    },
    Compared(Compared),
    ConversionScope {
        prefix: usize,
    },
    Conversion(comparison::Work),
    ConversionType(comparison::Query),
    ConversionLeft(ConversionLeftFrame),
    ConversionRight(ConversionRightFrame),
    IdentityProof {
        motive: TermHandle,
        base: TermHandle,
        endpoint: TermHandle,
        proof: TermHandle,
    },
    IdentityEndpoint {
        elim: u32,
        recorded: TermHandle,
    },
    IdentityMotiveDomain(u32),

    MotiveType {
        motive: TermHandle,
        scrutinee_type: TermHandle,
        use_idx: u32,
    },
    MotiveDomain {
        motive: TermHandle,
        domain: TermHandle,
        codomain: TermHandle,
        scrutinee_type: TermHandle,
        use_idx: u32,
    },
    CaseScrutinee {
        motive: TermHandle,
        zero_branch: TermHandle,
        one_branch: TermHandle,
        scrutinee: TermHandle,
        motive_sort: TermHandle,
    },
    CaseZero {
        motive: TermHandle,
        one_branch: TermHandle,
        scrutinee: TermHandle,
        motive_sort: TermHandle,
    },
    ReturnApplication {
        function: TermHandle,
        argument: TermHandle,
    },
    BoxScrutinee {
        motive: TermHandle,
        body: TermHandle,
        scrutinee: TermHandle,
    },
    SquashScrutinee {
        proposition: TermHandle,
        function: TermHandle,
        scrutinee: TermHandle,
    },
    SquashTarget {
        proposition: TermHandle,
        function: TermHandle,
        carrier: TermHandle,
    },

    IdentityDomain {
        ty: TermHandle,
        use_kind: IdentityUse,
    },
    IdentityLeft {
        ty: TermHandle,
        right: TermHandle,
        sort: TermHandle,
    },
    IdentityRight {
        sort: TermHandle,
    },
    ReflexivityValue {
        ty: TermHandle,
        value: TermHandle,
    },
    LayerDomain {
        layer: Layer,
        ty: TermHandle,
        value: TermHandle,
    },
    LayerIntroduction {
        layer: Layer,
        ty: TermHandle,
    },
    EmptyTarget {
        ty: TermHandle,
        scrutinee: TermHandle,
    },
    ReturnType {
        ty: TermHandle,
    },

    CheckScope {
        prefix: usize,
    },
    CheckExpected {
        term: TermHandle,
        expected: TermHandle,
    },
    CheckActual {
        expected: TermHandle,
        expected_sort: Option<TermHandle>,
    },
    CheckActualSort {
        expected: TermHandle,
        actual: TermHandle,
    },
    CheckPairSecond {
        first: TermHandle,
        second: TermHandle,
        codomain: TermHandle,
        prefix: usize,
    },
    CheckLambdaDomain {
        domain: TermHandle,
        body: TermHandle,
        expected_domain: TermHandle,
        codomain: TermHandle,
    },
    CheckLambdaAnnotation(CheckLambdaAnnotationFrame),
    ApplyPair {
        argument: TermHandle,
        codomain: TermHandle,
    },
    ApplySpinePair {
        state: ApplySpineState,
        codomain: TermHandle,
    },

    FormationDomain {
        formation: Formation,
        domain: TermHandle,
        codomain: TermHandle,
    },
    FormationCodomain {
        formation: Formation,
        codomain: TermHandle,
        domain_sort: TermHandle,
        prefix: usize,
    },
    Layer {
        layer: Layer,
        domain: TermHandle,
    },
    LambdaDomain {
        domain: TermHandle,
        body: TermHandle,
    },
    LambdaBody {
        domain: TermHandle,
        prefix: usize,
    },
    PairFirst {
        second: TermHandle,
    },
    PairSecond {
        first_type: TermHandle,
    },
    ApplyFunction {
        application: TermHandle,
        function: TermHandle,
        argument: TermHandle,
    },
    ApplyArgument {
        application: TermHandle,
        domain: TermHandle,
        codomain: TermHandle,
        argument: TermHandle,
    },
    ApplyDomain {
        application: TermHandle,
        domain: TermHandle,
        codomain: TermHandle,
        argument: TermHandle,
        argument_type: TermHandle,
    },
    ApplySpineHead {
        state: ApplySpineState,
    },
    ApplySpineArg {
        state: ApplySpineState,
        domain: TermHandle,
        codomain: TermHandle,
    },
    ApplySpineDomain {
        state: ApplySpineState,
        domain: TermHandle,
        codomain: TermHandle,
        argument_type: TermHandle,
    },
    Projection {
        is_first: bool,
        pair: TermHandle,
    },
}

#[derive(Clone, Copy)]
enum Operation {
    CheckConversion(comparison::Query),
    Convert(comparison::Query),
    Infer(TermHandle),
    Check {
        term: TermHandle,
        expected: TermHandle,
    },
    // Only a completed expected-type check or a checked binder introduction
    // constructs this state. Substitution preserves formation after the first
    // pair component checks; it does not establish that component's type.
    CheckFormed {
        term: TermHandle,
        expected: TermHandle,
        sort: Option<TermHandle>,
    },
}

enum JudgmentValue {
    Inferred(TermHandle),
    Checked,
    Converted(bool),
}

impl JudgmentValue {
    fn require_inferred(self) -> TermHandle {
        match self {
            Self::Inferred(ty) => ty,
            Self::Checked | Self::Converted(_) => {
                unreachable!("inference continuation consumes an inferred type")
            }
        }
    }

    fn require_converted(self) -> bool {
        match self {
            Self::Converted(equal) => equal,
            Self::Inferred(_) | Self::Checked => {
                unreachable!("conversion continuation consumes a comparison")
            }
        }
    }

    fn require_checked(self) {
        match self {
            Self::Checked => {}
            Self::Inferred(_) | Self::Converted(_) => {
                unreachable!("checking continuation consumes a completed check")
            }
        }
    }
}

#[test]
fn existing_terms_stay_sparse_across_inference_resets() {
    let mut arena = TermArena::new();
    let carrier = arena.insert(Term::Two);
    let mut existing = carrier;
    for variable in 0..4096 {
        existing = arena.insert(Term::Variable(variable));
    }
    let mut inferred = InferredTypes::under_arena(&arena, &Context::empty());
    let scope = InferenceScope(0);
    inferred.insert(scope, existing, carrier);
    assert_eq!(inferred.get(scope, existing), Some(carrier));
    assert!(inferred.scope_zero.is_empty());
    let fresh = arena.insert(Term::TwoZero);
    inferred.insert(scope, fresh, carrier);
    assert_eq!(inferred.get(scope, fresh), Some(carrier));
    assert_eq!(inferred.scope_zero.len(), 1);
    inferred.reset_for_arena(&arena);
    assert_eq!(inferred.get(scope, existing), None);
    assert_eq!(inferred.get(scope, fresh), None);
    inferred.insert(scope, fresh, carrier);
    assert!(inferred.scope_zero.is_empty());
    assert_eq!(inferred.get(scope, fresh), Some(carrier));
}

#[test]
fn frozen_prefix_local_terms_use_dense_stamped_scope_zero() {
    let mut base_arena = TermArena::new();
    let two = base_arena.insert_two();
    let zero = base_arena.insert_two_zero();
    let frozen = base_arena.seal_frozen_prefix();

    let mut arena = TermArena::from_frozen_prefix(frozen);
    let local_a = arena.insert_apply(two, zero);
    let local_b = arena.insert_apply(local_a, zero);

    let mut inferred = InferredTypes::default();
    inferred.reset_for_arena(&arena);
    let scope = InferenceScope(0);
    inferred.insert(scope, local_a, two);
    inferred.insert(scope, local_b, zero);
    assert_eq!(inferred.get(scope, local_a), Some(two));
    assert_eq!(inferred.get(scope, local_b), Some(zero));
    assert!(inferred.existing_scope_zero.is_empty());
    assert_eq!(inferred.scope_zero.len(), 2);

    // Resetting against the same frozen prefix invalidates prior entries via
    // stamp bump without shrinking or zeroing the dense buffer.
    let prior_stamp = inferred.scope_zero_stamp;
    inferred.reset_for_arena(&arena);
    assert_eq!(inferred.scope_zero_stamp, prior_stamp + 1);
    assert_eq!(inferred.get(scope, local_a), None);
    assert_eq!(inferred.get(scope, local_b), None);
    inferred.insert(scope, local_a, zero);
    assert_eq!(inferred.get(scope, local_a), Some(zero));
    assert_eq!(inferred.get(scope, local_b), None);
}
