use std::cell::RefCell;
use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};

#[derive(Default)]
pub(crate) struct FastHasher(u64);

impl Hasher for FastHasher {
    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }

    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        for &byte in bytes {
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

pub(crate) type FastHashMap<K, V> = HashMap<K, V, BuildHasherDefault<FastHasher>>;

use super::term::{Level, MAX_SUBTERMS, Sort, Term, TermArena, TermHandle, instantiate_level};

#[cfg(test)]
std::thread_local! {
    static REMAPPED_NODES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
pub(super) fn remapped_nodes() -> usize {
    REMAPPED_NODES.get()
}

pub fn shift(arena: &mut TermArena, term: TermHandle, cutoff: u32, amount: u32) -> TermHandle {
    if amount == 0 {
        return term;
    }
    remap(arena, term, cutoff, Remapping::Shift { amount })
        .expect("a term shift has no universe parameters to refuse")
}

pub fn substitute(arena: &mut TermArena, body: TermHandle, argument: TermHandle) -> TermHandle {
    remap(arena, body, 0, Remapping::Substitute { argument })
        .expect("a term substitution has no universe parameters to refuse")
}

/// Replace every free variable of `term` by a term of the caller's context.
/// `arguments` lists them outermost first, so the last one replaces index 0.
pub fn instantiate(
    arena: &mut TermArena,
    term: TermHandle,
    arguments: &[TermHandle],
) -> TermHandle {
    let mut term = term;
    for (outer, &argument) in arguments.iter().enumerate().rev() {
        let outer = u32::try_from(outer).expect("a telescope fits the variable index width");
        let lifted = shift(arena, argument, 0, outer);
        term = substitute(arena, term, lifted);
    }
    term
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
    let mut pending = roots.to_vec();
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
            Term::Sort(sort) => arity = arity.max(sort.level().parameter_arity()),
            Term::Constant { levels, .. } => {
                for level in levels {
                    arity = arity.max(level.parameter_arity());
                }
            }
            _ => {}
        }
        pending.extend(node.subterms().iter().map(|(child, _)| child));
    }
    arity
}

#[derive(Clone, Copy)]
enum Remapping<'a> {
    Shift { amount: u32 },
    Substitute { argument: TermHandle },
    Levels { arguments: &'a [Level] },
    Constants { offset: u32 },
}

impl Remapping<'_> {
    fn preserves(self, arena: &TermArena, term: TermHandle, scope: u32) -> bool {
        match self {
            Self::Shift { .. } | Self::Substitute { .. } => arena
                .required_bindings(term)
                .is_some_and(|required| required <= scope),
            Self::Levels { .. } => arena.has_level_params(term) == Some(false),
            Self::Constants { .. } => false,
        }
    }

    fn child_scope(self, scope: u32, binders: u32) -> u32 {
        match self {
            Self::Levels { .. } | Self::Constants { .. } => 0,
            Self::Shift { .. } | Self::Substitute { .. } => scope
                .checked_add(binders)
                .expect("term binder depth overflow"),
        }
    }

    fn leaf(self, arena: &mut TermArena, term: TermHandle, scope: u32) -> Result<TermHandle, u32> {
        match (self, arena.node(term)) {
            (Self::Shift { amount }, Term::Variable(index)) if *index >= scope => {
                let index = index.checked_add(amount).expect("variable shift overflow");
                Ok(arena.insert(Term::Variable(index)))
            }
            (Self::Substitute { argument }, Term::Variable(index)) => match index.cmp(&scope) {
                std::cmp::Ordering::Equal => Ok(shift(arena, argument, 0, scope)),
                std::cmp::Ordering::Greater => {
                    let index = index - 1;
                    Ok(arena.insert(Term::Variable(index)))
                }
                std::cmp::Ordering::Less => Ok(term),
            },
            (Self::Levels { arguments }, Term::Sort(sort)) => {
                let old_level = sort.level();
                if old_level.parameter_arity() == 0 {
                    return Ok(term);
                }
                let level = instantiate_level(&old_level, arguments)?;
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

#[derive(Default)]
struct RemapScratch {
    pending: Vec<Work>,
    values: Vec<TermHandle>,
    mapped: FastHashMap<(TermHandle, u32), TermHandle>,
}

std::thread_local! {
    static REMAP_SCRATCH: RefCell<RemapScratch> = RefCell::new(RemapScratch::default());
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
    REMAP_SCRATCH.with(|cell| {
        if let Ok(mut scratch) = cell.try_borrow_mut() {
            let result = remap_with_scratch(arena, root, scope, operation, &mut scratch);
            scratch.pending.clear();
            scratch.values.clear();
            scratch.mapped.clear();
            result
        } else {
            let mut scratch = RemapScratch::default();
            remap_with_scratch(arena, root, scope, operation, &mut scratch)
        }
    })
}

fn remap_with_scratch(
    arena: &mut TermArena,
    root: TermHandle,
    scope: u32,
    operation: Remapping<'_>,
    scratch: &mut RemapScratch,
) -> Result<TermHandle, u32> {
    let RemapScratch {
        pending,
        values,
        mapped,
    } = scratch;
    pending.push(Work::Enter { term: root, scope });
    while let Some(work) = pending.pop() {
        match work {
            Work::Enter { term, scope } => {
                if let Some(&result) = mapped.get(&(term, scope)) {
                    values.push(result);
                    continue;
                }
                if operation.preserves(arena, term, scope) {
                    mapped.insert((term, scope), term);
                    values.push(term);
                    continue;
                }
                #[cfg(test)]
                REMAPPED_NODES.set(REMAPPED_NODES.get().saturating_add(1));
                let slots = arena.node(term).subterms();
                if slots.is_empty() {
                    let result = operation.leaf(arena, term, scope)?;
                    mapped.insert((term, scope), result);
                    values.push(result);
                } else {
                    pending.push(Work::Finish { term, scope });
                    pending.extend(slots.iter().rev().map(|(term, binders)| Work::Enter {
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
                    children[index] = values.pop().expect("one result per child slot");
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
                mapped.insert((term, scope), result);
                values.push(result);
            }
        }
    }
    let result = values.pop().expect("the root has one remapped result");
    debug_assert!(values.is_empty());
    Ok(result)
}
