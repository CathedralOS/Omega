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

#[inline]
pub fn substitute(arena: &mut TermArena, body: TermHandle, argument: TermHandle) -> TermHandle {
    if arena.required_bindings(body) == Some(0) {
        return body;
    }
    remap(arena, body, 0, Remapping::Substitute { argument })
        .expect("a term substitution has no universe parameters to refuse")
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
        [argument] => remap(
            arena,
            term,
            0,
            Remapping::Substitute {
                argument: *argument,
            },
        )
        .expect("a term substitution has no universe parameters to refuse"),
        _ => remap(arena, term, 0, Remapping::Instantiate { arguments })
            .expect("term instantiation has no universe parameters to refuse"),
    }
}

pub fn instantiate_levels(
    arena: &mut TermArena,
    term: TermHandle,
    arguments: &[Level],
) -> Result<TermHandle, u32> {
    remap(arena, term, 0, Remapping::Levels { arguments })
}

/// The same term with every constant naming the declaration `offset` places
/// later. A block of declarations that name only each other, moved as a
/// whole to start at `offset`, means what it meant at zero.
pub fn relocate_constants(arena: &mut TermArena, term: TermHandle, offset: u32) -> TermHandle {
    if offset == 0 {
        return term;
    }
    remap(arena, term, 0, Remapping::Constants { offset })
        .expect("moving a constant has no universe parameters to refuse")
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
        let node = arena.get(term);
        if matches!(node, Term::Dummy) {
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
            Term::Sort(sort) => arity = arity.max(sort.level_ref().parameter_arity()),
            Term::Constant { levels, .. } => {
                for level in levels {
                    arity = arity.max(level.parameter_arity());
                }
            }
            _ => {}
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
    Constants { offset: u32 },
}

impl Remapping<'_> {
    #[inline]
    fn preserves(self, arena: &TermArena, term: TermHandle, scope: u32) -> bool {
        match self {
            Self::Shift { .. } | Self::Substitute { .. } | Self::Instantiate { .. } => arena
                .required_bindings(term)
                .is_some_and(|required| required <= scope),
            Self::Levels { .. } => arena.has_level_params(term) == Some(false),
            Self::Constants { .. } => false,
        }
    }

    #[inline]
    fn child_scope(self, scope: u32, binders: u32) -> u32 {
        match self {
            Self::Levels { .. } | Self::Constants { .. } => 0,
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
        match (self, arena.node(term)) {
            (Self::Shift { amount }, Term::Variable(index)) if *index >= scope => {
                let index = index.checked_add(amount).expect("variable shift overflow");
                Ok(arena.insert(Term::Variable(index)))
            }
            (Self::Substitute { argument }, Term::Variable(index)) => match index.cmp(&scope) {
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
                    Ok(shifted)
                }
                std::cmp::Ordering::Greater => {
                    let index = index - 1;
                    Ok(arena.insert(Term::Variable(index)))
                }
                std::cmp::Ordering::Less => Ok(term),
            },
            (Self::Instantiate { arguments }, Term::Variable(index)) if *index >= scope => {
                let count = u32::try_from(arguments.len())
                    .expect("a telescope fits the variable index width");
                let free = *index - scope;
                if free < count {
                    let argument = arguments[(count - 1 - free) as usize];
                    if scope == 0 || arena.required_bindings(argument) == Some(0) {
                        Ok(argument)
                    } else {
                        Ok(shift(arena, argument, 0, scope))
                    }
                } else {
                    Ok(arena.insert(Term::Variable(*index - count)))
                }
            }
            (Self::Levels { arguments }, Term::Sort(sort)) => {
                let old_level = sort.level_ref();
                if old_level.parameter_arity() == 0 {
                    return Ok(term);
                }
                let level = instantiate_level(old_level, arguments)?;
                let sort = match sort {
                    Sort::Type(_) => Sort::Type(level),
                    Sort::Strict(_) => Sort::Strict(level),
                };
                Ok(arena.insert(Term::Sort(sort)))
            }
            (
                Self::Levels { arguments },
                Term::Constant {
                    declaration,
                    levels,
                },
            ) => {
                if levels.iter().all(|level| level.parameter_arity() == 0) {
                    return Ok(term);
                }
                let declaration = *declaration;
                let levels = levels
                    .iter()
                    .map(|level| instantiate_level(level, arguments))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(arena.insert(Term::Constant {
                    declaration,
                    levels,
                }))
            }
            (
                Self::Constants { offset },
                Term::Constant {
                    declaration,
                    levels,
                },
            ) => {
                let declaration = declaration
                    .checked_add(offset)
                    .expect("declaration position overflow");
                let levels = levels.clone();
                Ok(arena.insert(Term::Constant {
                    declaration,
                    levels,
                }))
            }
            _ => Ok(term),
        }
    }

    #[inline]
    fn leaf(
        self,
        arena: &mut TermArena,
        term: TermHandle,
        scope: u32,
        shifted_argument: &mut Vec<Option<TermHandle>>,
    ) -> Result<TermHandle, u32> {
        match (self, arena.node(term)) {
            (Self::Shift { amount }, Term::Variable(index)) if *index >= scope => {
                let index = index.checked_add(amount).expect("variable shift overflow");
                Ok(arena.insert(Term::Variable(index)))
            }
            (Self::Substitute { argument }, Term::Variable(index)) => match index.cmp(&scope) {
                std::cmp::Ordering::Equal => {
                    if scope == 0 || arena.required_bindings(argument) == Some(0) {
                        return Ok(argument);
                    }
                    let depth = scope as usize;
                    if let Some(&Some(shifted)) = shifted_argument.get(depth) {
                        return Ok(shifted);
                    }
                    let shifted = shift(arena, argument, 0, scope);
                    if depth < 1024 {
                        if depth >= shifted_argument.len() {
                            shifted_argument.resize(depth + 1, None);
                        }
                        shifted_argument[depth] = Some(shifted);
                    }
                    Ok(shifted)
                }
                std::cmp::Ordering::Greater => {
                    let index = index - 1;
                    Ok(arena.insert(Term::Variable(index)))
                }
                std::cmp::Ordering::Less => Ok(term),
            },
            (Self::Instantiate { arguments }, Term::Variable(index)) if *index >= scope => {
                let count = u32::try_from(arguments.len())
                    .expect("a telescope fits the variable index width");
                let free = *index - scope;
                if free < count {
                    let argument = arguments[(count - 1 - free) as usize];
                    if scope == 0 || arena.required_bindings(argument) == Some(0) {
                        Ok(argument)
                    } else {
                        Ok(shift(arena, argument, 0, scope))
                    }
                } else {
                    Ok(arena.insert(Term::Variable(*index - count)))
                }
            }
            (Self::Levels { arguments }, Term::Sort(sort)) => {
                let old_level = sort.level_ref();
                if old_level.parameter_arity() == 0 {
                    return Ok(term);
                }
                let level = instantiate_level(old_level, arguments)?;
                let sort = match sort {
                    Sort::Type(_) => Sort::Type(level),
                    Sort::Strict(_) => Sort::Strict(level),
                };
                Ok(arena.insert(Term::Sort(sort)))
            }
            (
                Self::Levels { arguments },
                Term::Constant {
                    declaration,
                    levels,
                },
            ) => {
                if levels.iter().all(|level| level.parameter_arity() == 0) {
                    return Ok(term);
                }
                let declaration = *declaration;
                let levels = levels
                    .iter()
                    .map(|level| instantiate_level(level, arguments))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(arena.insert(Term::Constant {
                    declaration,
                    levels,
                }))
            }
            (
                Self::Constants { offset },
                Term::Constant {
                    declaration,
                    levels,
                },
            ) => {
                let declaration = declaration
                    .checked_add(offset)
                    .expect("declaration position overflow");
                let levels = levels.clone();
                Ok(arena.insert(Term::Constant {
                    declaration,
                    levels,
                }))
            }
            _ => Ok(term),
        }
    }
}

#[derive(Clone, Copy)]
enum Work {
    Enter { term: TermHandle, scope: u32 },
    Finish { term: TermHandle, scope: u32 },
}

#[derive(Clone, Copy)]
struct RemapSlot {
    stamp: u32,
    generation: u32,
    scope: u32,
    result: TermHandle,
}

impl RemapSlot {
    const EMPTY: Self = Self {
        stamp: 0,
        generation: 0,
        scope: 0,
        result: TermHandle::invalid(),
    };
}

#[derive(Default)]
struct FlatOverflowMap {
    entries: Vec<(TermHandle, u32, TermHandle)>,
    buckets: Vec<u32>,
}

impl FlatOverflowMap {
    #[inline]
    fn hash_slot(term: TermHandle, scope: u32) -> usize {
        let a = (term.arena_index() as u64) | ((term.generation() as u64) << 32);
        let h = a.wrapping_mul(0x9e37_79b9_7f4a_7c15)
            ^ (scope as u64).wrapping_mul(0x517c_c1b7_2722_0a95);
        (h ^ (h >> 32)) as usize
    }

    #[inline]
    fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    #[inline]
    fn clear(&mut self) {
        if !self.entries.is_empty() {
            self.entries.clear();
            if !self.buckets.is_empty() {
                self.buckets.fill(0);
            }
        }
    }

    #[inline]
    fn get(&self, term: TermHandle, scope: u32) -> Option<TermHandle> {
        if self.buckets.is_empty() {
            for &(t, s, r) in &self.entries {
                if t == term && s == scope {
                    return Some(r);
                }
            }
            return None;
        }
        let mask = self.buckets.len() - 1;
        let mut slot = Self::hash_slot(term, scope) & mask;
        loop {
            let entry = self.buckets[slot];
            if entry == 0 {
                return None;
            }
            let (t, s, r) = self.entries[(entry - 1) as usize];
            if t == term && s == scope {
                return Some(r);
            }
            slot = (slot + 1) & mask;
        }
    }

    #[inline]
    fn insert(&mut self, term: TermHandle, scope: u32, result: TermHandle) {
        if self.buckets.is_empty() {
            for (t, s, r) in &mut self.entries {
                if *t == term && *s == scope {
                    *r = result;
                    return;
                }
            }
            if self.entries.len() < 8 {
                self.entries.push((term, scope, result));
                return;
            }
            self.grow_buckets(32);
        }
        if (self.entries.len() + 1) * 2 > self.buckets.len() {
            let new_len = (self.buckets.len() * 2).max(32);
            self.grow_buckets(new_len);
        }
        let mask = self.buckets.len() - 1;
        let mut slot = Self::hash_slot(term, scope) & mask;
        loop {
            let entry = self.buckets[slot];
            if entry == 0 {
                self.entries.push((term, scope, result));
                debug_assert!(self.entries.len() <= u32::MAX as usize);
                self.buckets[slot] = self.entries.len() as u32;
                return;
            }
            let idx = (entry - 1) as usize;
            if self.entries[idx].0 == term && self.entries[idx].1 == scope {
                self.entries[idx].2 = result;
                return;
            }
            slot = (slot + 1) & mask;
        }
    }

    fn grow_buckets(&mut self, new_len: usize) {
        self.buckets.clear();
        self.buckets.resize(new_len, 0);
        let mask = new_len - 1;
        for (index, &(term, scope, _)) in self.entries.iter().enumerate() {
            let mut slot = Self::hash_slot(term, scope) & mask;
            while self.buckets[slot] != 0 {
                slot = (slot + 1) & mask;
            }
            self.buckets[slot] = (index + 1) as u32;
        }
    }
}

/// Reusable per-query traversal workspace.
///
/// The fast path stores one `(term, scope) -> result` entry per arena slot
/// stamped with a monotonically advancing query counter so resetting between
/// calls is O(1) without clearing a hash table. Rare multi-scope visits to the
/// same DAG node within one query spill to `overflow`.
#[derive(Default)]
struct RemapScratch {
    pending: Vec<Work>,
    values: Vec<TermHandle>,
    slots: Vec<RemapSlot>,
    stamp: u32,
    overflow: FlatOverflowMap,
    shifted_argument: Vec<Option<TermHandle>>,
}

impl RemapScratch {
    #[inline]
    fn begin(&mut self) {
        self.pending.clear();
        self.values.clear();
        if !self.overflow.is_empty() {
            self.overflow.clear();
        }
        if !self.shifted_argument.is_empty() {
            self.shifted_argument.clear();
        }
        self.stamp = self.stamp.wrapping_add(1);
        if self.stamp == 0 {
            self.slots.fill(RemapSlot::EMPTY);
            self.stamp = 1;
        }
    }

    #[inline]
    fn get(&self, term: TermHandle, scope: u32) -> Option<TermHandle> {
        let index = term.arena_index() as usize;
        if let Some(slot) = self.slots.get(index)
            && slot.stamp == self.stamp
        {
            if slot.generation == term.generation() && slot.scope == scope {
                return Some(slot.result);
            }
            if !self.overflow.is_empty() {
                return self.overflow.get(term, scope);
            }
            return None;
        }
        if !self.overflow.is_empty() {
            return self.overflow.get(term, scope);
        }
        None
    }

    #[inline]
    fn put(&mut self, term: TermHandle, scope: u32, result: TermHandle, dense_limit: usize) {
        let index = term.arena_index() as usize;
        if index < dense_limit {
            if index >= self.slots.len() {
                self.slots.resize(index + 1, RemapSlot::EMPTY);
            }
            let slot = &mut self.slots[index];
            if slot.stamp != self.stamp {
                *slot = RemapSlot {
                    stamp: self.stamp,
                    generation: term.generation(),
                    scope,
                    result,
                };
                return;
            }
            if slot.generation == term.generation() && slot.scope == scope {
                slot.result = result;
                return;
            }
        }
        self.overflow.insert(term, scope, result);
    }
}

std::thread_local! {
    static REMAP_SCRATCH_POOL: RefCell<Vec<RemapScratch>> = const { RefCell::new(Vec::new()) };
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

const SMALL_REMAP_MEMO_CAP: usize = 8;
const SMALL_REMAP_WORK_CAP: usize = 16;
const SMALL_REMAP_VALUES_CAP: usize = 16;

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
    let root_slots = root_node.subterms();
    // Depth-1 fast path: when every immediate child of `root` is preserved or a
    // leaf (for example `Apply(f, v0)`, `Id(ty, v1, v0)`, `Pi(closed, v0)`),
    // remap directly without zero-initializing stack worklist/memo buffers.
    let mut all_shallow = true;
    for (child, binders) in root_slots.iter() {
        let child_scope = operation.child_scope(scope, binders);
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
        for (index, (child, binders)) in root_slots.iter().enumerate() {
            let child_scope = operation.child_scope(scope, binders);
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
            children[index] = mapped;
        }
        return Ok(if changed {
            let rebuilt = arena
                .node(root)
                .with_children(&children[..root_slots.len()]);
            arena.insert(rebuilt)
        } else {
            root
        });
    }
    // Small-tree fast path: stay in L1 stack buffers without acquiring the
    // thread-local pool or touching the dense arena-sized stamp table.
    // Spills seamlessly to `PooledScratch` if the DAG exceeds inline bounds.
    let mut pending = [Work::Enter { term: root, scope }; SMALL_REMAP_WORK_CAP];
    let mut values = [TermHandle::invalid(); SMALL_REMAP_VALUES_CAP];
    let mut values_len = 0usize;
    let mut memo = [(TermHandle::invalid(), 0u32, TermHandle::invalid()); SMALL_REMAP_MEMO_CAP];
    let mut memo_len = 0usize;
    let mut shifted_arg = [None; 8];

    #[cfg(test)]
    REMAPPED_NODES.set(REMAPPED_NODES.get().saturating_add(1));
    pending[0] = Work::Finish { term: root, scope };
    let mut pending_len = 1usize;
    for (child, binders) in root_slots.iter().rev() {
        pending[pending_len] = Work::Enter {
            term: child,
            scope: operation.child_scope(scope, binders),
        };
        pending_len += 1;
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
                            &memo[..memo_len],
                            &shifted_arg,
                        );
                    }
                    values[values_len] = term;
                    values_len += 1;
                    continue;
                }
                let mut found = None;
                for &(t, s, r) in &memo[..memo_len] {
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
                            &memo[..memo_len],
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
                            &memo[..memo_len],
                            &shifted_arg,
                        );
                    }
                    #[cfg(test)]
                    REMAPPED_NODES.set(REMAPPED_NODES.get().saturating_add(1));
                    let result = operation.leaf_small(arena, term, scope, &mut shifted_arg)?;
                    values[values_len] = result;
                    values_len += 1;
                } else {
                    let slots = node.subterms();
                    if pending_len + 1 + slots.len() > SMALL_REMAP_WORK_CAP
                        || memo_len >= SMALL_REMAP_MEMO_CAP
                    {
                        pending[pending_len] = work;
                        pending_len += 1;
                        return spill_remap_to_scratch(
                            arena,
                            operation,
                            &pending[..pending_len],
                            &values[..values_len],
                            &memo[..memo_len],
                            &shifted_arg,
                        );
                    }
                    #[cfg(test)]
                    REMAPPED_NODES.set(REMAPPED_NODES.get().saturating_add(1));
                    pending[pending_len] = Work::Finish { term, scope };
                    pending_len += 1;
                    for (child, binders) in slots.iter().rev() {
                        pending[pending_len] = Work::Enter {
                            term: child,
                            scope: operation.child_scope(scope, binders),
                        };
                        pending_len += 1;
                    }
                }
            }
            Work::Finish { term, scope } => {
                let node = arena.node(term);
                let slots = node.subterms();
                let mut children = [term; MAX_SUBTERMS];
                for index in (0..slots.len()).rev() {
                    values_len -= 1;
                    children[index] = values[values_len];
                }
                let changed = slots
                    .iter()
                    .zip(children)
                    .any(|((child, _), new)| child != new);
                let result = if changed {
                    let rebuilt = node.with_children(&children[..slots.len()]);
                    arena.insert(rebuilt)
                } else {
                    term
                };
                if memo_len < SMALL_REMAP_MEMO_CAP {
                    memo[memo_len] = (term, scope, result);
                    memo_len += 1;
                }
                values[values_len] = result;
                values_len += 1;
            }
        }
    }
    debug_assert_eq!(values_len, 1);
    Ok(values[0])
}

#[cold]
fn spill_remap_to_scratch(
    arena: &mut TermArena,
    operation: Remapping<'_>,
    pending: &[Work],
    values: &[TermHandle],
    memo: &[(TermHandle, u32, TermHandle)],
    shifted_arg: &[Option<TermHandle>; 8],
) -> Result<TermHandle, u32> {
    let mut pooled = PooledScratch::acquire();
    let scratch = pooled
        .scratch
        .as_mut()
        .expect("pooled scratch stays live until drop");
    scratch.begin();
    let dense_limit = arena.len().saturating_add(1);
    scratch.pending.extend_from_slice(pending);
    scratch.values.extend_from_slice(values);
    for &(term, scope, result) in memo {
        scratch.put(term, scope, result, dense_limit);
    }
    if shifted_arg.iter().any(Option::is_some) {
        scratch.shifted_argument.extend_from_slice(shifted_arg);
    }
    remap_with_scratch_loop(arena, operation, scratch, dense_limit)
}

fn remap_with_scratch_loop(
    arena: &mut TermArena,
    operation: Remapping<'_>,
    scratch: &mut RemapScratch,
    dense_limit: usize,
) -> Result<TermHandle, u32> {
    while let Some(work) = scratch.pending.pop() {
        match work {
            Work::Enter { term, scope } => {
                if operation.preserves(arena, term, scope) {
                    scratch.values.push(term);
                    continue;
                }
                if let Some(result) = scratch.get(term, scope) {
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
                } else {
                    let slots = node.subterms();
                    scratch.pending.push(Work::Finish { term, scope });
                    scratch
                        .pending
                        .extend(slots.iter().rev().map(|(term, binders)| Work::Enter {
                            term,
                            scope: operation.child_scope(scope, binders),
                        }));
                }
            }
            Work::Finish { term, scope } => {
                let node = arena.node(term);
                let slots = node.subterms();
                let mut children = [term; MAX_SUBTERMS];
                for index in (0..slots.len()).rev() {
                    children[index] = scratch.values.pop().expect("one result per child slot");
                }
                let changed = slots
                    .iter()
                    .zip(children)
                    .any(|((child, _), new)| child != new);
                let result = if changed {
                    let rebuilt = node.with_children(&children[..slots.len()]);
                    arena.insert(rebuilt)
                } else {
                    term
                };
                scratch.put(term, scope, result, dense_limit);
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
