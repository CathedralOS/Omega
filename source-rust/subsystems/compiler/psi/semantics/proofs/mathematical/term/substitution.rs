// Capture-avoiding De Bruijn shifting, substitution, telescope instantiation, and universe-level instantiation over `TermArena`.

use crate::{KernelTerm, TermId};
use std::cell::RefCell;
use std::hash::Hasher;

#[derive(Default)]
pub(crate) struct FastHasher(u64);

impl Hasher for FastHasher {
    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }

    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        let (chunks, tail) = bytes.as_chunks::<8>();
        for &chunk in chunks {
            self.write_u64(u64::from_ne_bytes(chunk));
        }
        let (four, rest) = tail.as_chunks::<4>();
        for &chunk in four {
            self.write_u32(u32::from_ne_bytes(chunk));
        }
        for &byte in rest {
            self.0 = (self.0.rotate_left(5) ^ u64::from(byte)).wrapping_mul(0x517cc1b727220a95);
        }
    }

    #[inline]
    fn write_u32(&mut self, i: u32) {
        self.0 = (self.0.rotate_left(5) ^ u64::from(i)).wrapping_mul(0x517cc1b727220a95);
    }

    #[inline]
    fn write_u64(&mut self, i: u64) {
        self.0 = (self.0.rotate_left(5) ^ i).wrapping_mul(0x517cc1b727220a95);
    }

    #[inline]
    fn write_usize(&mut self, i: usize) {
        self.0 = (self.0.rotate_left(5) ^ (i as u64)).wrapping_mul(0x517cc1b727220a95);
    }
}

use super::term::{Level, MAX_SUBTERMS, Sort, Term, TermArena, TermHandle, instantiate_level};

#[cfg(test)]
std::thread_local! {
    static REMAPPED_NODES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
pub(super) fn remapped_nodes() -> usize {
    REMAPPED_NODES.get()
}

#[inline]
pub fn shift(arena: &mut TermArena, term: TermHandle, cutoff: u32, amount: u32) -> TermHandle {
    if amount == 0
        || arena
            .required_bindings(term)
            .is_some_and(|required| required <= cutoff)
    {
        return term;
    }
    remap(arena, term, cutoff, Remapping::Shift { amount })
        .expect("a term shift has no universe parameters to refuse")
}

/// Reuse one application prefix across queries while the arena is append-only.
/// The query-local DAG table handles all other scopes and remapping operations.
#[derive(Clone, Copy)]
pub(super) struct SubstitutionPrefix {
    body: TermHandle,
    argument: TermHandle,
    result: TermHandle,
}

impl SubstitutionPrefix {
    #[inline]
    fn lookup(arena: &TermArena, body: TermHandle, argument: TermHandle) -> Option<TermHandle> {
        let prefix = arena.substitution_prefix?;
        (arena.is_all_valid_and_interned() && prefix.body == body && prefix.argument == argument)
            .then_some(prefix.result)
    }
}

#[inline]
pub fn substitute(arena: &mut TermArena, body: TermHandle, argument: TermHandle) -> TermHandle {
    if arena.required_bindings(body) == Some(0) {
        return body;
    }
    if let Some(result) = SubstitutionPrefix::lookup(arena, body, argument) {
        return result;
    }
    let cacheable = arena.is_all_valid_and_interned()
        && arena.try_node(argument).is_some()
        && arena.try_node(body).is_some_and(|node| !node.is_leaf());
    let result = remap(arena, body, 0, Remapping::Substitute { argument })
        .expect("a term substitution has no universe parameters to refuse");
    if cacheable && arena.is_all_valid_and_interned() {
        arena.substitution_prefix = Some(SubstitutionPrefix {
            body,
            argument,
            result,
        });
    }
    result
}

/// Replace every free variable of `term` by a term of the caller's context.
/// `arguments` lists them outermost first, so the last one replaces index 0.
#[inline]
pub fn instantiate(
    arena: &mut TermArena,
    term: TermHandle,
    arguments: &[TermHandle],
) -> TermHandle {
    if arguments.is_empty() || arena.required_bindings(term) == Some(0) {
        return term;
    }
    match arguments {
        [argument] => substitute(arena, term, *argument),
        _ => remap(arena, term, 0, Remapping::Instantiate { arguments })
            .expect("term instantiation has no universe parameters to refuse"),
    }
}

#[inline]
pub fn instantiate_levels(
    arena: &mut TermArena,
    term: TermHandle,
    arguments: &[Level],
) -> Result<TermHandle, u32> {
    if arena.has_level_params(term) == Some(false) {
        return Ok(term);
    }
    remap(arena, term, 0, Remapping::Levels { arguments })
}

/// The universe telescope needed by these terms, without opening declaration
/// bodies. Constants retain their explicit level applications. This describes
/// syntax only; the ordinary kernel judgment still checks every parameter.
pub fn universe_parameter_arity(arena: &TermArena, roots: &[TermHandle]) -> u32 {
    let mut pending = Vec::new();
    for &root in roots {
        if arena.has_level_params(root) != Some(false) {
            pending.push(root);
        }
    }
    if pending.is_empty() {
        return 0;
    }
    let mut seen = Vec::<u64>::new();
    let mut arity = 0;
    while let Some(term) = pending.pop() {
        // Resolve the complete generational handle before using its dense
        // slot. A stale sibling cannot hide the current node behind a bit.
        // Dummy contributes no syntax; the kernel still rejects it wherever
        // this query's result is used to form a judgment.
        let node = arena.node(term);
        if matches!(node, KernelTerm::Dummy) {
            continue;
        }
        let position = term.arena_index() as usize;
        let word = position / 64;
        if word >= seen.len() {
            seen.resize(word + 1, 0);
        }
        let bit = 1u64 << (position % 64);
        if seen[word] & bit != 0 {
            continue;
        }
        seen[word] |= bit;
        match &node {
            KernelTerm::Sort(sort) => {
                arity = arity.max(arena.columns().with_level(*sort, Level::parameter_arity))
            }
            KernelTerm::Constant {
                levels_start,
                levels_len,
                ..
            } => {
                for level in arena.constant_levels(*levels_start, *levels_len) {
                    arity = arity.max(level.parameter_arity());
                }
            }
            KernelTerm::Dummy
            | KernelTerm::Variable(_)
            | KernelTerm::Pi { .. }
            | KernelTerm::Lambda { .. }
            | KernelTerm::Apply { .. }
            | KernelTerm::Sigma { .. }
            | KernelTerm::Pair { .. }
            | KernelTerm::Fst { .. }
            | KernelTerm::Snd { .. }
            | KernelTerm::Two
            | KernelTerm::TwoZero
            | KernelTerm::TwoOne
            | KernelTerm::CaseTwo { .. }
            | KernelTerm::Id { .. }
            | KernelTerm::Refl { .. }
            | KernelTerm::IdEliminate { .. }
            | KernelTerm::Empty
            | KernelTerm::EmptyEliminate { .. }
            | KernelTerm::Squash { .. }
            | KernelTerm::SquashIntro { .. }
            | KernelTerm::SquashEliminate { .. }
            | KernelTerm::Box { .. }
            | KernelTerm::BoxIntro { .. }
            | KernelTerm::BoxEliminate { .. } => {}
        }
        for (child, _) in node.subterms().iter() {
            if arena.has_level_params(child) != Some(false) {
                pending.push(child);
            }
        }
    }
    arity
}

#[derive(Clone, Copy)]
enum Remapping<'a> {
    Shift { amount: u32 },
    Substitute { argument: TermHandle },
    Instantiate { arguments: &'a [TermHandle] },
    Levels { arguments: &'a [Level] },
}

impl Remapping<'_> {
    #[inline]
    fn cached_prefix(self, arena: &TermArena, term: TermHandle, scope: u32) -> Option<TermHandle> {
        if let Self::Substitute { argument } = self
            && scope == 0
        {
            SubstitutionPrefix::lookup(arena, term, argument)
        } else {
            None
        }
    }

    #[inline]
    fn preserves(self, arena: &TermArena, term: TermHandle, scope: u32) -> bool {
        match self {
            Self::Shift { .. } | Self::Substitute { .. } | Self::Instantiate { .. } => arena
                .required_bindings(term)
                .is_some_and(|required| required <= scope),
            Self::Levels { .. } => arena.has_level_params(term) == Some(false),
        }
    }

    #[inline]
    fn child_scope(self, scope: u32, binders: u32) -> u32 {
        match self {
            Self::Levels { .. } => 0,
            Self::Shift { .. } | Self::Substitute { .. } | Self::Instantiate { .. } => scope
                .checked_add(binders)
                .expect("term binder depth overflow"),
        }
    }

    #[inline]
    fn leaf_small(
        self,
        arena: &mut TermArena,
        term: TermHandle,
        scope: u32,
        shifted_argument: &mut [Option<TermHandle>; 8],
    ) -> Result<TermHandle, u32> {
        Ok(match (self, arena.node(term)) {
            (Self::Shift { amount }, KernelTerm::Variable(index)) if index >= scope => {
                let index = index.checked_add(amount).expect("variable shift overflow");
                arena.insert_variable(index)
            }
            (Self::Substitute { argument }, KernelTerm::Variable(index)) => match index.cmp(&scope)
            {
                std::cmp::Ordering::Equal => {
                    if scope == 0 || arena.required_bindings(argument) == Some(0) {
                        return Ok(argument);
                    }
                    let depth = scope as usize;
                    if let Some(&Some(shifted)) = shifted_argument.get(depth) {
                        return Ok(shifted);
                    }
                    let shifted = shift(arena, argument, 0, scope);
                    if let Some(slot) = shifted_argument.get_mut(depth) {
                        *slot = Some(shifted);
                    }
                    shifted
                }
                std::cmp::Ordering::Greater => {
                    let index = index - 1;
                    arena.insert_variable(index)
                }
                std::cmp::Ordering::Less => term,
            },
            (Self::Instantiate { arguments }, KernelTerm::Variable(index)) if index >= scope => {
                let count = u32::try_from(arguments.len())
                    .expect("a telescope fits the variable index width");
                let free = index - scope;
                if free < count {
                    let argument = arguments[(count - 1 - free) as usize];
                    if scope == 0 || arena.required_bindings(argument) == Some(0) {
                        argument
                    } else {
                        shift(arena, argument, 0, scope)
                    }
                } else {
                    arena.insert_variable(index - count)
                }
            }
            (Self::Levels { arguments }, KernelTerm::Sort(sort)) => {
                let Some(level) = arena.columns().with_level(sort, |level| {
                    (level.parameter_arity() != 0).then(|| instantiate_level(level, arguments))
                }) else {
                    return Ok(term);
                };
                let sort = if sort.is_strict() {
                    Sort::Strict(level?)
                } else {
                    Sort::Type(level?)
                };
                arena.insert(Term::Sort(sort))
            }
            (
                Self::Levels { arguments },
                KernelTerm::Constant {
                    declaration,
                    levels_start,
                    levels_len,
                },
            ) => {
                let levels = arena.constant_levels(levels_start, levels_len);
                if levels.iter().all(|level| level.parameter_arity() == 0) {
                    return Ok(term);
                }

                let levels = levels
                    .iter()
                    .map(|level| instantiate_level(level, arguments))
                    .collect::<Result<Vec<_>, _>>()?;
                arena.insert(Term::Constant {
                    declaration,
                    levels,
                })
            }
            _ => term,
        })
    }

    #[inline]
    fn leaf(
        self,
        arena: &mut TermArena,
        term: TermHandle,
        scope: u32,
        shifted_argument: &mut Vec<Option<TermHandle>>,
    ) -> Result<TermHandle, u32> {
        Ok(match (self, arena.node(term)) {
            (Self::Shift { amount }, KernelTerm::Variable(index)) if index >= scope => {
                let index = index.checked_add(amount).expect("variable shift overflow");
                arena.insert_variable(index)
            }
            (Self::Substitute { argument }, KernelTerm::Variable(index)) => match index.cmp(&scope)
            {
                std::cmp::Ordering::Equal => {
                    if scope == 0 || arena.required_bindings(argument) == Some(0) {
                        return Ok(argument);
                    }
                    let depth = scope as usize;
                    if let Some(&Some(shifted)) = shifted_argument.get(depth) {
                        return Ok(shifted);
                    }
                    let shifted = shift(arena, argument, 0, scope);
                    if depth >= shifted_argument.len() {
                        shifted_argument.resize(depth + 1, None);
                    }
                    shifted_argument[depth] = Some(shifted);
                    shifted
                }
                std::cmp::Ordering::Greater => {
                    let index = index - 1;
                    arena.insert_variable(index)
                }
                std::cmp::Ordering::Less => term,
            },
            (Self::Instantiate { arguments }, KernelTerm::Variable(index)) if index >= scope => {
                let count = u32::try_from(arguments.len())
                    .expect("a telescope fits the variable index width");
                let free = index - scope;
                if free < count {
                    let argument = arguments[(count - 1 - free) as usize];
                    if scope == 0 || arena.required_bindings(argument) == Some(0) {
                        argument
                    } else {
                        shift(arena, argument, 0, scope)
                    }
                } else {
                    arena.insert_variable(index - count)
                }
            }
            (Self::Levels { arguments }, KernelTerm::Sort(sort)) => {
                let Some(level) = arena.columns().with_level(sort, |level| {
                    (level.parameter_arity() != 0).then(|| instantiate_level(level, arguments))
                }) else {
                    return Ok(term);
                };
                let sort = if sort.is_strict() {
                    Sort::Strict(level?)
                } else {
                    Sort::Type(level?)
                };
                arena.insert(Term::Sort(sort))
            }
            (
                Self::Levels { arguments },
                KernelTerm::Constant {
                    declaration,
                    levels_start,
                    levels_len,
                },
            ) => {
                let levels = arena.constant_levels(levels_start, levels_len);
                if levels.iter().all(|level| level.parameter_arity() == 0) {
                    return Ok(term);
                }

                let levels = levels
                    .iter()
                    .map(|level| instantiate_level(level, arguments))
                    .collect::<Result<Vec<_>, _>>()?;
                arena.insert(Term::Constant {
                    declaration,
                    levels,
                })
            }
            _ => term,
        })
    }
}

#[derive(Clone, Copy)]
enum Work {
    Enter { term: TermHandle, scope: u32 },
    Finish { term: TermHandle, scope: u32 },
    FinishBinarySecondPreserved { term: TermHandle, scope: u32 },
}

const INITIAL_DAG_TABLE_SLOTS: usize = 1024;

#[derive(Clone, Copy)]
struct DagTableSlot {
    term: TermId,
    scope: u32,
    result: TermId,
}

impl DagTableSlot {
    const EMPTY: Self = Self {
        term: TermId(0),
        scope: 0,
        result: TermId(0),
    };
}

const _: () = assert!(std::mem::size_of::<DagTableSlot>() == 12);
/// Flat power-of-2 open-addressed DAG remap table with O(dirty) resets
/// and growable doubling (zero hard caps, zero `HashMap`/`BTreeMap`).
///
/// Sizing is proportional only to the active DAG visited in a query (starting at
/// 1024 slots so hot remaps stay L1-resident regardless of `TermArena::len()`),
/// and `reset()` clears only the slot indices recorded in `dirty`.
struct DirtyDagTable {
    slots: Vec<DagTableSlot>, // Power-of-2 open-addressed table; empty slots have `term.0 == 0`.
    shift: u32, // Right-shift count (`32 - log2(slots.len())`) for Fibonacci slot hashing.
    dirty: Vec<u32>, // Occupied slot indices written since the last `reset()`, keeping resets O(dirty).
}

impl Default for DirtyDagTable {
    fn default() -> Self {
        Self {
            slots: vec![DagTableSlot::EMPTY; INITIAL_DAG_TABLE_SLOTS],
            shift: 32 - INITIAL_DAG_TABLE_SLOTS.trailing_zeros(),
            dirty: Vec::with_capacity(64),
        }
    }
}

impl DirtyDagTable {
    #[inline]
    fn hash_slot(term: TermHandle, scope: u32, shift: u32) -> usize {
        let mixed = term
            .arena_index()
            .wrapping_mul(0x9e37_79b1)
            .wrapping_add(scope.wrapping_mul(0x85eb_ca6b));
        (mixed >> shift) as usize
    }

    #[inline]
    fn reset(&mut self) {
        for &slot_index in &self.dirty {
            self.slots[slot_index as usize].term = TermId(0);
        }
        self.dirty.clear();
    }

    #[inline]
    fn get(&self, term: TermHandle, scope: u32) -> Option<TermHandle> {
        let mask = self.slots.len() - 1;
        let mut slot_index = Self::hash_slot(term, scope, self.shift);
        loop {
            let slot = self.slots[slot_index];
            if slot.term.0 == 0 {
                return None;
            }
            if slot.term == TermId::from(term) && slot.scope == scope {
                return Some(slot.result.handle());
            }
            slot_index = (slot_index + 1) & mask;
        }
    }

    #[inline]
    fn put(&mut self, term: TermHandle, scope: u32, result: TermHandle) {
        if (self.dirty.len() + 1) * 2 > self.slots.len() {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let mut slot_index = Self::hash_slot(term, scope, self.shift);
        loop {
            let slot = &mut self.slots[slot_index];
            if slot.term.0 == 0 {
                *slot = DagTableSlot {
                    term: term.into(),
                    scope,
                    result: result.into(),
                };
                self.dirty.push(slot_index as u32);
                return;
            }
            if slot.term == TermId::from(term) && slot.scope == scope {
                slot.result = result.into();
                return;
            }
            slot_index = (slot_index + 1) & mask;
        }
    }

    #[cold]
    #[inline(never)]
    fn grow(&mut self) {
        let new_capacity = self
            .slots
            .len()
            .checked_mul(2)
            .expect("DAG cache capacity overflow");
        let new_shift = 32 - new_capacity.trailing_zeros();
        let mask = new_capacity - 1;
        let mut next_slots = vec![DagTableSlot::EMPTY; new_capacity];
        for dirty_entry in &mut self.dirty {
            let entry = self.slots[*dirty_entry as usize];
            let mut slot_index = Self::hash_slot(entry.term.handle(), entry.scope, new_shift);
            while next_slots[slot_index].term.0 != 0 {
                slot_index = (slot_index + 1) & mask;
            }
            next_slots[slot_index] = entry;
            *dirty_entry = slot_index as u32;
        }
        self.slots = next_slots;
        self.shift = new_shift;
    }
}

/// Reusable per-query traversal workspace with O(dirty) DAG table resets.
#[derive(Default)]
struct RemapScratch {
    pending: Vec<Work>,       // Explicit traversal stack for spilled DAG remaps.
    values: Vec<TermHandle>, // Post-order rebuilt child handles paired with `Work::Finish*` frames.
    dag_table: DirtyDagTable, // Memoizes `(term, scope) -> remapped` within one query.
    shifted_argument: Vec<Option<TermHandle>>, // Caches `shift(argument, 0, depth)` per binder depth during `Substitute`.
}

impl RemapScratch {
    #[inline]
    fn begin(&mut self) {
        self.pending.clear();
        self.values.clear();
        self.dag_table.reset();
        if !self.shifted_argument.is_empty() {
            self.shifted_argument.clear();
        }
    }

    #[inline]
    fn get(&self, term: TermHandle, scope: u32) -> Option<TermHandle> {
        self.dag_table.get(term, scope)
    }

    #[inline]
    fn put(&mut self, term: TermHandle, scope: u32, result: TermHandle) {
        self.dag_table.put(term, scope, result);
    }
}

std::thread_local! {
    static REMAP_SCRATCH_POOL: RefCell<Vec<RemapScratch>> = const { RefCell::new(Vec::new()) };
}

pub(crate) fn purge_thread_local_scratch() {
    let _ = REMAP_SCRATCH_POOL.try_with(|pool| {
        if let Ok(mut entries) = pool.try_borrow_mut() {
            *entries = Vec::new();
        }
    });
}

struct PooledScratch {
    scratch: Option<RemapScratch>,
}

impl PooledScratch {
    #[inline]
    fn acquire() -> Self {
        let scratch = REMAP_SCRATCH_POOL
            .with(|pool| pool.borrow_mut().pop())
            .unwrap_or_default();
        Self {
            scratch: Some(scratch),
        }
    }
}

impl Drop for PooledScratch {
    #[inline]
    fn drop(&mut self) {
        if let Some(scratch) = self.scratch.take() {
            let _ = REMAP_SCRATCH_POOL.try_with(|pool| {
                let mut pool = pool.borrow_mut();
                if pool.len() < 4 {
                    pool.push(scratch);
                }
            });
        }
    }
}

const SMALL_REMAP_SEEN_CAP: usize = 8;
const SMALL_REMAP_WORK_CAP: usize = 16;
const SMALL_REMAP_VALUES_CAP: usize = 16;

#[derive(Clone, Copy)]
enum BinaryKind {
    Apply,
    Pi,
    Lambda,
    Refl,
    Sigma,
    Pair,
}

#[inline]
fn binary_children(node: KernelTerm) -> Option<(BinaryKind, TermHandle, TermHandle, u32)> {
    match node {
        KernelTerm::Apply { function, argument } => {
            Some((BinaryKind::Apply, function.handle(), argument.handle(), 0))
        }
        KernelTerm::Pi { domain, codomain } => {
            Some((BinaryKind::Pi, domain.handle(), codomain.handle(), 1))
        }
        KernelTerm::Lambda { domain, body } => {
            Some((BinaryKind::Lambda, domain.handle(), body.handle(), 1))
        }
        KernelTerm::Refl { ty, value } => Some((BinaryKind::Refl, ty.handle(), value.handle(), 0)),
        KernelTerm::Sigma { domain, codomain } => {
            Some((BinaryKind::Sigma, domain.handle(), codomain.handle(), 1))
        }
        KernelTerm::Pair { first, second } => {
            Some((BinaryKind::Pair, first.handle(), second.handle(), 0))
        }
        KernelTerm::Dummy
        | KernelTerm::Variable(_)
        | KernelTerm::Sort(_)
        | KernelTerm::Fst { .. }
        | KernelTerm::Snd { .. }
        | KernelTerm::Two
        | KernelTerm::TwoZero
        | KernelTerm::TwoOne
        | KernelTerm::CaseTwo { .. }
        | KernelTerm::Id { .. }
        | KernelTerm::IdEliminate { .. }
        | KernelTerm::Empty
        | KernelTerm::EmptyEliminate { .. }
        | KernelTerm::Squash { .. }
        | KernelTerm::SquashIntro { .. }
        | KernelTerm::SquashEliminate { .. }
        | KernelTerm::Box { .. }
        | KernelTerm::BoxIntro { .. }
        | KernelTerm::BoxEliminate { .. }
        | KernelTerm::Constant { .. } => None,
    }
}

#[inline]
fn rebuild_binary_kind_if_changed(
    arena: &mut TermArena,
    kind: BinaryKind,
    term: TermHandle,
    old0: TermHandle,
    old1: TermHandle,
    c0: TermHandle,
    c1: TermHandle,
) -> TermHandle {
    if c0 == old0 && c1 == old1 {
        return term;
    }
    match kind {
        BinaryKind::Apply => arena.insert_apply(c0, c1),
        BinaryKind::Pi => arena.insert_pi(c0, c1),
        BinaryKind::Lambda => arena.insert_lambda(c0, c1),
        BinaryKind::Refl => arena.insert_refl(c0, c1),
        BinaryKind::Sigma => arena.insert_sigma(c0, c1),
        BinaryKind::Pair => arena.insert_pair(c0, c1),
    }
}

fn remap(
    arena: &mut TermArena,
    root: TermHandle,
    scope: u32,
    operation: Remapping<'_>,
) -> Result<TermHandle, u32> {
    if operation.preserves(arena, root, scope) {
        return Ok(root);
    }
    let root_node = arena.node(root);
    if root_node.is_leaf() {
        #[cfg(test)]
        REMAPPED_NODES.set(REMAPPED_NODES.get().saturating_add(1));
        let mut shifted_arg = [None; 8];
        return operation.leaf_small(arena, root, scope, &mut shifted_arg);
    }
    let binary_root = if let Some((kind, first, second, second_binders)) =
        binary_children(root_node)
    {
        let first_scope = scope;
        let second_scope = operation.child_scope(scope, second_binders);
        let first_preserved = operation.preserves(arena, first, first_scope);
        let second_preserved = operation.preserves(arena, second, second_scope);
        let first_leaf = !first_preserved && arena.node(first).is_leaf();
        let second_leaf = !second_preserved && arena.node(second).is_leaf();
        if (first_preserved || first_leaf) && (second_preserved || second_leaf) {
            #[cfg(test)]
            REMAPPED_NODES.set(REMAPPED_NODES.get().saturating_add(1));
            let mut shifted_arg = [None; 8];
            let c0 = if first_preserved {
                first
            } else {
                #[cfg(test)]
                REMAPPED_NODES.set(REMAPPED_NODES.get().saturating_add(1));
                operation.leaf_small(arena, first, first_scope, &mut shifted_arg)?
            };
            let c1 = if second_preserved {
                second
            } else {
                #[cfg(test)]
                REMAPPED_NODES.set(REMAPPED_NODES.get().saturating_add(1));
                operation.leaf_small(arena, second, second_scope, &mut shifted_arg)?
            };
            return Ok(rebuild_binary_kind_if_changed(
                arena, kind, root, first, second, c0, c1,
            ));
        }
        // Left-nested binary spine fast path (e.g. `f a0 a1 ... a_k`):
        // every right child is preserved or a leaf, so no spine prefix can be
        // DAG-shared and we avoid initializing the general stack worklist.
        if !first_preserved && !first_leaf && (second_preserved || second_leaf) {
            const SPINE_CAP: usize = 8;
            let mut spine =
                [(kind, root, first, second, second_scope, second_preserved); SPINE_CAP];
            let mut spine_len = 1usize;
            let mut head = first;
            let mut head_preserved = false;
            let mut head_leaf = false;
            while spine_len < SPINE_CAP {
                if let Some(mapped) = operation.cached_prefix(arena, head, scope) {
                    head = mapped;
                    head_preserved = true;
                    break;
                }
                let Some((kind, first_child, second_child, sb)) = binary_children(arena.node(head))
                else {
                    break;
                };
                let s_scope = operation.child_scope(scope, sb);
                let s_preserved = operation.preserves(arena, second_child, s_scope);
                let s_leaf = !s_preserved && arena.node(second_child).is_leaf();
                if !s_preserved && !s_leaf {
                    break;
                }
                spine[spine_len] = (kind, head, first_child, second_child, s_scope, s_preserved);
                spine_len += 1;
                head = first_child;
                head_preserved = operation.preserves(arena, head, scope);
                if head_preserved {
                    break;
                }
                head_leaf = arena.node(head).is_leaf();
                if head_leaf {
                    break;
                }
            }
            if head_preserved || head_leaf {
                let mut shifted_arg = [None; 8];
                let mut accumulated = if head_preserved {
                    head
                } else {
                    #[cfg(test)]
                    REMAPPED_NODES.set(REMAPPED_NODES.get().saturating_add(1));
                    operation.leaf_small(arena, head, scope, &mut shifted_arg)?
                };
                for spine_index in (0..spine_len).rev() {
                    let (kind, node_term, old0, old1, s_scope, s_preserved) = spine[spine_index];
                    #[cfg(test)]
                    REMAPPED_NODES.set(REMAPPED_NODES.get().saturating_add(1));
                    let c1 = if s_preserved {
                        old1
                    } else {
                        #[cfg(test)]
                        REMAPPED_NODES.set(REMAPPED_NODES.get().saturating_add(1));
                        operation.leaf_small(arena, old1, s_scope, &mut shifted_arg)?
                    };
                    accumulated = rebuild_binary_kind_if_changed(
                        arena,
                        kind,
                        node_term,
                        old0,
                        old1,
                        accumulated,
                        c1,
                    );
                }
                return Ok(accumulated);
            }
        }
        Some((
            first,
            second,
            second_scope,
            first_preserved,
            second_preserved,
        ))
    } else {
        let root_slots = root_node.subterms();
        let root_count = root_slots.len();
        // Depth-1 fast path: when every immediate child of `root` is preserved or a
        // leaf (for example `Id(ty, v1, v0)`), remap directly without initializing
        // stack worklist buffers.
        let mut all_shallow = true;
        for slot_index in 0..root_count {
            let child = root_slots.handle(slot_index);
            let child_scope = operation.child_scope(scope, root_slots.binders(slot_index));
            if !operation.preserves(arena, child, child_scope) && !arena.node(child).is_leaf() {
                all_shallow = false;
                break;
            }
        }
        if all_shallow {
            #[cfg(test)]
            REMAPPED_NODES.set(REMAPPED_NODES.get().saturating_add(1));
            let mut shifted_arg = [None; 8];
            let mut children = [root; MAX_SUBTERMS];
            let mut changed = false;
            for (i, slot) in children.iter_mut().enumerate().take(root_count) {
                let child = root_slots.handle(i);
                let child_scope = operation.child_scope(scope, root_slots.binders(i));
                let mapped = if operation.preserves(arena, child, child_scope) {
                    child
                } else {
                    #[cfg(test)]
                    REMAPPED_NODES.set(REMAPPED_NODES.get().saturating_add(1));
                    operation.leaf_small(arena, child, child_scope, &mut shifted_arg)?
                };
                if mapped != child {
                    changed = true;
                }
                *slot = mapped;
            }
            return Ok(if changed {
                let rebuilt = arena
                    .node(root)
                    .with_children(arena, &children[..root_count]);
                arena.insert(rebuilt)
            } else {
                root
            });
        }
        None
    };

    // Small-tree fast path: stay in L1 stack buffers without acquiring the
    // thread-local pool. Spills cleanly to `PooledScratch` when the DAG grows
    // past the inline stack bounds.
    let mut pending = [Work::Enter { term: root, scope }; SMALL_REMAP_WORK_CAP];
    let mut values = [TermHandle::invalid(); SMALL_REMAP_VALUES_CAP];
    let mut values_len = 0usize;
    let mut seen = [(TermHandle::invalid(), 0u32, TermHandle::invalid()); SMALL_REMAP_SEEN_CAP];
    let mut seen_len = 0usize;
    let mut shifted_arg = [None; 8];

    #[cfg(test)]
    REMAPPED_NODES.set(REMAPPED_NODES.get().saturating_add(1));
    let mut pending_len;
    if let Some((first, second, second_scope, first_preserved, second_preserved)) = binary_root {
        if second_preserved {
            pending[0] = Work::FinishBinarySecondPreserved { term: root, scope };
            pending[1] = Work::Enter { term: first, scope };
            pending_len = 2;
        } else {
            pending[0] = Work::Finish { term: root, scope };
            pending[1] = Work::Enter {
                term: second,
                scope: second_scope,
            };
            pending_len = 2;
            if first_preserved {
                values[0] = first;
                values_len = 1;
            } else if arena.node(first).is_leaf() {
                #[cfg(test)]
                REMAPPED_NODES.set(REMAPPED_NODES.get().saturating_add(1));
                values[0] = operation.leaf_small(arena, first, scope, &mut shifted_arg)?;
                values_len = 1;
            } else {
                pending[2] = Work::Enter { term: first, scope };
                pending_len = 3;
            }
        }
    } else {
        pending[0] = Work::Finish { term: root, scope };
        pending_len = 1;
        let root_slots = arena.node(root).subterms();
        let root_count = root_slots.len();
        for slot_index in (0..root_count).rev() {
            pending[pending_len] = Work::Enter {
                term: root_slots.handle(slot_index),
                scope: operation.child_scope(scope, root_slots.binders(slot_index)),
            };
            pending_len += 1;
        }
    }

    while pending_len > 0 {
        pending_len -= 1;
        let work = pending[pending_len];
        match work {
            Work::Enter { term, scope } => {
                if operation.preserves(arena, term, scope) {
                    if values_len >= SMALL_REMAP_VALUES_CAP {
                        pending[pending_len] = work;
                        pending_len += 1;
                        return spill_remap_to_scratch(
                            arena,
                            operation,
                            &pending[..pending_len],
                            &values[..values_len],
                            &seen[..seen_len],
                            &shifted_arg,
                        );
                    }
                    values[values_len] = term;
                    values_len += 1;
                    continue;
                }
                let mut found = operation.cached_prefix(arena, term, scope);
                for &(t, s, r) in &seen[..seen_len] {
                    if t == term && s == scope {
                        found = Some(r);
                        break;
                    }
                }
                if let Some(result) = found {
                    if values_len >= SMALL_REMAP_VALUES_CAP {
                        pending[pending_len] = work;
                        pending_len += 1;
                        return spill_remap_to_scratch(
                            arena,
                            operation,
                            &pending[..pending_len],
                            &values[..values_len],
                            &seen[..seen_len],
                            &shifted_arg,
                        );
                    }
                    values[values_len] = result;
                    values_len += 1;
                    continue;
                }
                let node = arena.node(term);
                if node.is_leaf() {
                    if values_len >= SMALL_REMAP_VALUES_CAP {
                        pending[pending_len] = work;
                        pending_len += 1;
                        return spill_remap_to_scratch(
                            arena,
                            operation,
                            &pending[..pending_len],
                            &values[..values_len],
                            &seen[..seen_len],
                            &shifted_arg,
                        );
                    }
                    #[cfg(test)]
                    REMAPPED_NODES.set(REMAPPED_NODES.get().saturating_add(1));
                    let result = operation.leaf_small(arena, term, scope, &mut shifted_arg)?;
                    values[values_len] = result;
                    values_len += 1;
                } else if let Some((kind, first, second, second_binders)) = binary_children(node) {
                    let second_scope = operation.child_scope(scope, second_binders);
                    let first_preserved = operation.preserves(arena, first, scope);
                    let second_preserved = operation.preserves(arena, second, second_scope);
                    let first_leaf = !first_preserved && arena.node(first).is_leaf();
                    let second_leaf = !second_preserved && arena.node(second).is_leaf();
                    if (first_preserved || first_leaf) && (second_preserved || second_leaf) {
                        if values_len >= SMALL_REMAP_VALUES_CAP {
                            pending[pending_len] = work;
                            pending_len += 1;
                            return spill_remap_to_scratch(
                                arena,
                                operation,
                                &pending[..pending_len],
                                &values[..values_len],
                                &seen[..seen_len],
                                &shifted_arg,
                            );
                        }
                        #[cfg(test)]
                        REMAPPED_NODES.set(REMAPPED_NODES.get().saturating_add(1));
                        let c0 = if first_preserved {
                            first
                        } else {
                            #[cfg(test)]
                            REMAPPED_NODES.set(REMAPPED_NODES.get().saturating_add(1));
                            operation.leaf_small(arena, first, scope, &mut shifted_arg)?
                        };
                        let c1 = if second_preserved {
                            second
                        } else {
                            #[cfg(test)]
                            REMAPPED_NODES.set(REMAPPED_NODES.get().saturating_add(1));
                            operation.leaf_small(arena, second, second_scope, &mut shifted_arg)?
                        };
                        let result = rebuild_binary_kind_if_changed(
                            arena, kind, term, first, second, c0, c1,
                        );
                        if seen_len < SMALL_REMAP_SEEN_CAP {
                            seen[seen_len] = (term, scope, result);
                            seen_len += 1;
                        }
                        values[values_len] = result;
                        values_len += 1;
                        continue;
                    }
                    let first_immediate = first_preserved || first_leaf;
                    let needed_pending = if second_preserved || first_immediate {
                        2
                    } else {
                        3
                    };
                    if pending_len + needed_pending > SMALL_REMAP_WORK_CAP
                        || (first_immediate && values_len >= SMALL_REMAP_VALUES_CAP)
                        || seen_len >= SMALL_REMAP_SEEN_CAP
                    {
                        pending[pending_len] = work;
                        pending_len += 1;
                        return spill_remap_to_scratch(
                            arena,
                            operation,
                            &pending[..pending_len],
                            &values[..values_len],
                            &seen[..seen_len],
                            &shifted_arg,
                        );
                    }
                    #[cfg(test)]
                    REMAPPED_NODES.set(REMAPPED_NODES.get().saturating_add(1));
                    if second_preserved {
                        pending[pending_len] = Work::FinishBinarySecondPreserved { term, scope };
                        pending_len += 1;
                        pending[pending_len] = Work::Enter { term: first, scope };
                        pending_len += 1;
                    } else {
                        pending[pending_len] = Work::Finish { term, scope };
                        pending_len += 1;
                        pending[pending_len] = Work::Enter {
                            term: second,
                            scope: second_scope,
                        };
                        pending_len += 1;
                        if first_preserved {
                            values[values_len] = first;
                            values_len += 1;
                        } else if first_leaf {
                            #[cfg(test)]
                            REMAPPED_NODES.set(REMAPPED_NODES.get().saturating_add(1));
                            values[values_len] =
                                operation.leaf_small(arena, first, scope, &mut shifted_arg)?;
                            values_len += 1;
                        } else {
                            pending[pending_len] = Work::Enter { term: first, scope };
                            pending_len += 1;
                        }
                    }
                } else {
                    let slots = node.subterms();
                    let count = slots.len();
                    if pending_len + 1 + count > SMALL_REMAP_WORK_CAP
                        || seen_len >= SMALL_REMAP_SEEN_CAP
                    {
                        pending[pending_len] = work;
                        pending_len += 1;
                        return spill_remap_to_scratch(
                            arena,
                            operation,
                            &pending[..pending_len],
                            &values[..values_len],
                            &seen[..seen_len],
                            &shifted_arg,
                        );
                    }
                    #[cfg(test)]
                    REMAPPED_NODES.set(REMAPPED_NODES.get().saturating_add(1));
                    pending[pending_len] = Work::Finish { term, scope };
                    pending_len += 1;
                    for slot_index in (0..count).rev() {
                        pending[pending_len] = Work::Enter {
                            term: slots.handle(slot_index),
                            scope: operation.child_scope(scope, slots.binders(slot_index)),
                        };
                        pending_len += 1;
                    }
                }
            }
            Work::Finish { term, scope } => {
                let result = match arena.node(term) {
                    KernelTerm::Apply { function, argument } => {
                        values_len -= 2;
                        let c0 = values[values_len];
                        let c1 = values[values_len + 1];
                        if c0 == function.handle() && c1 == argument.handle() {
                            term
                        } else {
                            arena.insert_apply(c0, c1)
                        }
                    }
                    KernelTerm::Pi { domain, codomain } => {
                        values_len -= 2;
                        let c0 = values[values_len];
                        let c1 = values[values_len + 1];
                        if c0 == domain.handle() && c1 == codomain.handle() {
                            term
                        } else {
                            arena.insert_pi(c0, c1)
                        }
                    }
                    KernelTerm::Lambda { domain, body } => {
                        values_len -= 2;
                        let c0 = values[values_len];
                        let c1 = values[values_len + 1];
                        if c0 == domain.handle() && c1 == body.handle() {
                            term
                        } else {
                            arena.insert_lambda(c0, c1)
                        }
                    }
                    KernelTerm::Refl { ty, value } => {
                        values_len -= 2;
                        let c0 = values[values_len];
                        let c1 = values[values_len + 1];
                        if c0 == ty.handle() && c1 == value.handle() {
                            term
                        } else {
                            arena.insert_refl(c0, c1)
                        }
                    }
                    KernelTerm::Sigma { domain, codomain } => {
                        values_len -= 2;
                        let c0 = values[values_len];
                        let c1 = values[values_len + 1];
                        if c0 == domain.handle() && c1 == codomain.handle() {
                            term
                        } else {
                            arena.insert_sigma(c0, c1)
                        }
                    }
                    KernelTerm::Pair { first, second } => {
                        values_len -= 2;
                        let c0 = values[values_len];
                        let c1 = values[values_len + 1];
                        if c0 == first.handle() && c1 == second.handle() {
                            term
                        } else {
                            arena.insert_pair(c0, c1)
                        }
                    }
                    KernelTerm::Dummy
                    | KernelTerm::Variable(_)
                    | KernelTerm::Sort(_)
                    | KernelTerm::Fst { .. }
                    | KernelTerm::Snd { .. }
                    | KernelTerm::Two
                    | KernelTerm::TwoZero
                    | KernelTerm::TwoOne
                    | KernelTerm::CaseTwo { .. }
                    | KernelTerm::Id { .. }
                    | KernelTerm::IdEliminate { .. }
                    | KernelTerm::Empty
                    | KernelTerm::EmptyEliminate { .. }
                    | KernelTerm::Squash { .. }
                    | KernelTerm::SquashIntro { .. }
                    | KernelTerm::SquashEliminate { .. }
                    | KernelTerm::Box { .. }
                    | KernelTerm::BoxIntro { .. }
                    | KernelTerm::BoxEliminate { .. }
                    | KernelTerm::Constant { .. } => {
                        let node = arena.node(term);
                        let slots = node.subterms();
                        let count = slots.len();
                        let mut children = [term; MAX_SUBTERMS];
                        let mut changed = false;
                        for index in (0..count).rev() {
                            values_len -= 1;
                            let new = values[values_len];
                            if new != slots.handle(index) {
                                changed = true;
                            }
                            children[index] = new;
                        }
                        if changed {
                            let rebuilt = node.with_children(arena, &children[..count]);
                            arena.insert(rebuilt)
                        } else {
                            term
                        }
                    }
                };
                if seen_len < SMALL_REMAP_SEEN_CAP {
                    seen[seen_len] = (term, scope, result);
                    seen_len += 1;
                }
                values[values_len] = result;
                values_len += 1;
            }
            Work::FinishBinarySecondPreserved { term, scope } => {
                values_len -= 1;
                let c0 = values[values_len];
                let result = match arena.node(term) {
                    KernelTerm::Apply { function, argument } => {
                        if c0 == function.handle() {
                            term
                        } else {
                            arena.insert_apply(c0, argument.handle())
                        }
                    }
                    KernelTerm::Pi { domain, codomain } => {
                        if c0 == domain.handle() {
                            term
                        } else {
                            arena.insert_pi(c0, codomain.handle())
                        }
                    }
                    KernelTerm::Lambda { domain, body } => {
                        if c0 == domain.handle() {
                            term
                        } else {
                            arena.insert_lambda(c0, body.handle())
                        }
                    }
                    KernelTerm::Refl { ty, value } => {
                        if c0 == ty.handle() {
                            term
                        } else {
                            arena.insert_refl(c0, value.handle())
                        }
                    }
                    KernelTerm::Sigma { domain, codomain } => {
                        if c0 == domain.handle() {
                            term
                        } else {
                            arena.insert_sigma(c0, codomain.handle())
                        }
                    }
                    KernelTerm::Pair { first, second } => {
                        if c0 == first.handle() {
                            term
                        } else {
                            arena.insert_pair(c0, second.handle())
                        }
                    }
                    KernelTerm::Dummy
                    | KernelTerm::Variable(_)
                    | KernelTerm::Sort(_)
                    | KernelTerm::Fst { .. }
                    | KernelTerm::Snd { .. }
                    | KernelTerm::Two
                    | KernelTerm::TwoZero
                    | KernelTerm::TwoOne
                    | KernelTerm::CaseTwo { .. }
                    | KernelTerm::Id { .. }
                    | KernelTerm::IdEliminate { .. }
                    | KernelTerm::Empty
                    | KernelTerm::EmptyEliminate { .. }
                    | KernelTerm::Squash { .. }
                    | KernelTerm::SquashIntro { .. }
                    | KernelTerm::SquashEliminate { .. }
                    | KernelTerm::Box { .. }
                    | KernelTerm::BoxIntro { .. }
                    | KernelTerm::BoxEliminate { .. }
                    | KernelTerm::Constant { .. } => {
                        unreachable!("FinishBinarySecondPreserved only covers binary nodes")
                    }
                };
                if seen_len < SMALL_REMAP_SEEN_CAP {
                    seen[seen_len] = (term, scope, result);
                    seen_len += 1;
                }
                values[values_len] = result;
                values_len += 1;
            }
        }
    }
    debug_assert_eq!(values_len, 1);
    Ok(values[0])
}

fn spill_remap_to_scratch(
    arena: &mut TermArena,
    operation: Remapping<'_>,
    pending: &[Work],
    values: &[TermHandle],
    seen: &[(TermHandle, u32, TermHandle)],
    shifted_argument: &[Option<TermHandle>; 8],
) -> Result<TermHandle, u32> {
    let mut pooled = PooledScratch::acquire();
    let scratch = pooled
        .scratch
        .as_mut()
        .expect("pooled scratch stays live until drop");
    scratch.begin();
    scratch.pending.extend_from_slice(pending);
    scratch.values.extend_from_slice(values);
    for &(term, scope, result) in seen {
        scratch.put(term, scope, result);
    }
    if shifted_argument.iter().any(Option::is_some) {
        scratch.shifted_argument.extend_from_slice(shifted_argument);
    }
    remap_with_scratch_loop(arena, operation, scratch)
}

#[inline(never)]
fn remap_with_scratch_loop(
    arena: &mut TermArena,
    operation: Remapping<'_>,
    scratch: &mut RemapScratch,
) -> Result<TermHandle, u32> {
    while let Some(work) = scratch.pending.pop() {
        match work {
            Work::Enter { term, scope } => {
                if operation.preserves(arena, term, scope) {
                    scratch.values.push(term);
                    continue;
                }
                if let Some(result) = scratch
                    .get(term, scope)
                    .or_else(|| operation.cached_prefix(arena, term, scope))
                {
                    scratch.values.push(result);
                    continue;
                }
                #[cfg(test)]
                REMAPPED_NODES.set(REMAPPED_NODES.get().saturating_add(1));
                let node = arena.node(term);
                if node.is_leaf() {
                    let result =
                        operation.leaf(arena, term, scope, &mut scratch.shifted_argument)?;
                    scratch.values.push(result);
                } else if let Some((kind, first, second, second_binders)) = binary_children(node) {
                    let second_scope = operation.child_scope(scope, second_binders);
                    let first_preserved = operation.preserves(arena, first, scope);
                    let second_preserved = operation.preserves(arena, second, second_scope);
                    let first_leaf = !first_preserved && arena.node(first).is_leaf();
                    let second_leaf = !second_preserved && arena.node(second).is_leaf();
                    if (first_preserved || first_leaf) && (second_preserved || second_leaf) {
                        let c0 = if first_preserved {
                            first
                        } else {
                            #[cfg(test)]
                            REMAPPED_NODES.set(REMAPPED_NODES.get().saturating_add(1));
                            operation.leaf(arena, first, scope, &mut scratch.shifted_argument)?
                        };
                        let c1 = if second_preserved {
                            second
                        } else {
                            #[cfg(test)]
                            REMAPPED_NODES.set(REMAPPED_NODES.get().saturating_add(1));
                            operation.leaf(
                                arena,
                                second,
                                second_scope,
                                &mut scratch.shifted_argument,
                            )?
                        };
                        let result = rebuild_binary_kind_if_changed(
                            arena, kind, term, first, second, c0, c1,
                        );
                        scratch.put(term, scope, result);
                        scratch.values.push(result);
                        continue;
                    }
                    if second_preserved {
                        scratch
                            .pending
                            .push(Work::FinishBinarySecondPreserved { term, scope });
                        scratch.pending.push(Work::Enter { term: first, scope });
                    } else {
                        scratch.pending.push(Work::Finish { term, scope });
                        scratch.pending.push(Work::Enter {
                            term: second,
                            scope: second_scope,
                        });
                        if first_preserved {
                            scratch.values.push(first);
                        } else if first_leaf {
                            #[cfg(test)]
                            REMAPPED_NODES.set(REMAPPED_NODES.get().saturating_add(1));
                            let mapped = operation.leaf(
                                arena,
                                first,
                                scope,
                                &mut scratch.shifted_argument,
                            )?;
                            scratch.values.push(mapped);
                        } else {
                            scratch.pending.push(Work::Enter { term: first, scope });
                        }
                    }
                } else {
                    let slots = node.subterms();
                    let count = slots.len();
                    scratch.pending.push(Work::Finish { term, scope });
                    for slot_index in (0..count).rev() {
                        scratch.pending.push(Work::Enter {
                            term: slots.handle(slot_index),
                            scope: operation.child_scope(scope, slots.binders(slot_index)),
                        });
                    }
                }
            }
            Work::Finish { term, scope } => {
                let result = match arena.node(term) {
                    KernelTerm::Apply { function, argument } => {
                        let c1 = scratch.values.pop().expect("second child result");
                        let c0 = scratch.values.pop().expect("first child result");
                        if c0 == function.handle() && c1 == argument.handle() {
                            term
                        } else {
                            arena.insert_apply(c0, c1)
                        }
                    }
                    KernelTerm::Pi { domain, codomain } => {
                        let c1 = scratch.values.pop().expect("second child result");
                        let c0 = scratch.values.pop().expect("first child result");
                        if c0 == domain.handle() && c1 == codomain.handle() {
                            term
                        } else {
                            arena.insert_pi(c0, c1)
                        }
                    }
                    KernelTerm::Lambda { domain, body } => {
                        let c1 = scratch.values.pop().expect("second child result");
                        let c0 = scratch.values.pop().expect("first child result");
                        if c0 == domain.handle() && c1 == body.handle() {
                            term
                        } else {
                            arena.insert_lambda(c0, c1)
                        }
                    }
                    KernelTerm::Refl { ty, value } => {
                        let c1 = scratch.values.pop().expect("second child result");
                        let c0 = scratch.values.pop().expect("first child result");
                        if c0 == ty.handle() && c1 == value.handle() {
                            term
                        } else {
                            arena.insert_refl(c0, c1)
                        }
                    }
                    KernelTerm::Sigma { domain, codomain } => {
                        let c1 = scratch.values.pop().expect("second child result");
                        let c0 = scratch.values.pop().expect("first child result");
                        if c0 == domain.handle() && c1 == codomain.handle() {
                            term
                        } else {
                            arena.insert_sigma(c0, c1)
                        }
                    }
                    KernelTerm::Pair { first, second } => {
                        let c1 = scratch.values.pop().expect("second child result");
                        let c0 = scratch.values.pop().expect("first child result");
                        if c0 == first.handle() && c1 == second.handle() {
                            term
                        } else {
                            arena.insert_pair(c0, c1)
                        }
                    }
                    KernelTerm::Dummy
                    | KernelTerm::Variable(_)
                    | KernelTerm::Sort(_)
                    | KernelTerm::Fst { .. }
                    | KernelTerm::Snd { .. }
                    | KernelTerm::Two
                    | KernelTerm::TwoZero
                    | KernelTerm::TwoOne
                    | KernelTerm::CaseTwo { .. }
                    | KernelTerm::Id { .. }
                    | KernelTerm::IdEliminate { .. }
                    | KernelTerm::Empty
                    | KernelTerm::EmptyEliminate { .. }
                    | KernelTerm::Squash { .. }
                    | KernelTerm::SquashIntro { .. }
                    | KernelTerm::SquashEliminate { .. }
                    | KernelTerm::Box { .. }
                    | KernelTerm::BoxIntro { .. }
                    | KernelTerm::BoxEliminate { .. }
                    | KernelTerm::Constant { .. } => {
                        let node = arena.node(term);
                        let slots = node.subterms();
                        let count = slots.len();
                        let mut children = [term; MAX_SUBTERMS];
                        let mut changed = false;
                        for index in (0..count).rev() {
                            let new = scratch.values.pop().expect("one result per child slot");
                            if new != slots.handle(index) {
                                changed = true;
                            }
                            children[index] = new;
                        }
                        if changed {
                            let rebuilt = node.with_children(arena, &children[..count]);
                            arena.insert(rebuilt)
                        } else {
                            term
                        }
                    }
                };
                scratch.put(term, scope, result);
                scratch.values.push(result);
            }
            Work::FinishBinarySecondPreserved { term, scope } => {
                let c0 = scratch.values.pop().expect("first child result");
                let result = match arena.node(term) {
                    KernelTerm::Apply { function, argument } => {
                        if c0 == function.handle() {
                            term
                        } else {
                            arena.insert_apply(c0, argument.handle())
                        }
                    }
                    KernelTerm::Pi { domain, codomain } => {
                        if c0 == domain.handle() {
                            term
                        } else {
                            arena.insert_pi(c0, codomain.handle())
                        }
                    }
                    KernelTerm::Lambda { domain, body } => {
                        if c0 == domain.handle() {
                            term
                        } else {
                            arena.insert_lambda(c0, body.handle())
                        }
                    }
                    KernelTerm::Refl { ty, value } => {
                        if c0 == ty.handle() {
                            term
                        } else {
                            arena.insert_refl(c0, value.handle())
                        }
                    }
                    KernelTerm::Sigma { domain, codomain } => {
                        if c0 == domain.handle() {
                            term
                        } else {
                            arena.insert_sigma(c0, codomain.handle())
                        }
                    }
                    KernelTerm::Pair { first, second } => {
                        if c0 == first.handle() {
                            term
                        } else {
                            arena.insert_pair(c0, second.handle())
                        }
                    }
                    KernelTerm::Dummy
                    | KernelTerm::Variable(_)
                    | KernelTerm::Sort(_)
                    | KernelTerm::Fst { .. }
                    | KernelTerm::Snd { .. }
                    | KernelTerm::Two
                    | KernelTerm::TwoZero
                    | KernelTerm::TwoOne
                    | KernelTerm::CaseTwo { .. }
                    | KernelTerm::Id { .. }
                    | KernelTerm::IdEliminate { .. }
                    | KernelTerm::Empty
                    | KernelTerm::EmptyEliminate { .. }
                    | KernelTerm::Squash { .. }
                    | KernelTerm::SquashIntro { .. }
                    | KernelTerm::SquashEliminate { .. }
                    | KernelTerm::Box { .. }
                    | KernelTerm::BoxIntro { .. }
                    | KernelTerm::BoxEliminate { .. }
                    | KernelTerm::Constant { .. } => {
                        unreachable!("FinishBinarySecondPreserved only covers binary nodes")
                    }
                };
                scratch.put(term, scope, result);
                scratch.values.push(result);
            }
        }
    }
    let result = scratch
        .values
        .pop()
        .expect("the root has one remapped result");
    debug_assert!(scratch.values.is_empty());
    Ok(result)
}
