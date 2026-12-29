use crate::KernelTerm;
// Checked declaration signatures, inductive/constructor/recursor tables, and assumption-closure walks for the mathematical proof kernel.

use std::sync::Arc;

use super::conversion::Budget;
use super::inductive::{ConstructorInfo, RecursorInfo, check_inductive_block};
use super::term::{TermArena, TermHandle};
use super::typing::{Context, CoreError, check_type, infer_sort};

#[derive(Clone, Debug, PartialEq, Eq, Default, record_storage::Record)]
pub enum DeclarationKind {
    #[default]
    Ordinary,
    Inductive {
        num_mutual: u32,
        mutual_index: u32,
        num_params: u32,
        num_constructors: u32,
    },
    Constructor {
        inductive: u32,
        constructor_index: u32,
    },
    Recursor {
        inductive: u32,
    },
}

#[derive(Clone, Debug, PartialEq, Eq, record_storage::Record)]
pub struct Declaration {
    pub level_arity: u32, // Number of universe parameters bound across `ty` and `body`.
    pub ty: TermHandle,
    pub body: Option<TermHandle>, // `None` for assumptions, inductives, constructors, and recursors.
    pub kind: DeclarationKind,
}

impl Declaration {
    pub fn definition(level_arity: u32, ty: TermHandle, body: TermHandle) -> Self {
        Self {
            level_arity,
            ty,
            body: Some(body),
            kind: DeclarationKind::Ordinary,
        }
    }

    pub fn assumption(level_arity: u32, ty: TermHandle) -> Self {
        Self {
            level_arity,
            ty,
            body: None,
            kind: DeclarationKind::Ordinary,
        }
    }

    pub fn inductive(
        level_arity: u32,
        parameter_count: u32,
        num_constructors: u32,
        type_term: TermHandle,
    ) -> Self {
        Self::mutual_inductive(
            level_arity,
            1,
            0,
            parameter_count,
            num_constructors,
            type_term,
        )
    }

    pub fn mutual_inductive(
        level_arity: u32,
        num_mutual: u32,
        mutual_index: u32,
        num_params: u32,
        num_constructors: u32,
        ty: TermHandle,
    ) -> Self {
        Self {
            level_arity,
            ty,
            body: None,
            kind: DeclarationKind::Inductive {
                num_mutual,
                mutual_index,
                num_params,
                num_constructors,
            },
        }
    }

    pub fn constructor(
        level_arity: u32,
        inductive: u32,
        constructor_index: u32,
        ty: TermHandle,
    ) -> Self {
        Self {
            level_arity,
            ty,
            body: None,
            kind: DeclarationKind::Constructor {
                inductive,
                constructor_index,
            },
        }
    }

    pub fn recursor(level_arity: u32, inductive: u32, ty: TermHandle) -> Self {
        Self {
            level_arity,
            ty,
            body: None,
            kind: DeclarationKind::Recursor { inductive },
        }
    }

    pub fn is_assumption(&self) -> bool {
        self.body.is_none() && matches!(self.kind, DeclarationKind::Ordinary)
    }
}

#[derive(Clone, Debug, Default)]
pub struct Signature {
    base: Option<Arc<Vec<Declaration>>>, // Shared immutable prefix for delta forks; `None` on flat signatures.
    base_len: usize, // Cached prefix length (0 when flat) so local lookups avoid touching `base`.
    declarations: Arc<Vec<Declaration>>, // Flat declarations, or the local tail appended after `base_len`.
    constructors: Arc<Vec<(u32, ConstructorInfo)>>, // Sorted by declaration index for binary search.
    recursors: Arc<Vec<(u32, RecursorInfo)>>, // Sorted by declaration index for binary search.
    checked: bool, // True once every declaration in `base` and `declarations` has passed kernel checking.
}

impl Signature {
    pub fn new() -> Self {
        Self {
            checked: true,
            ..Self::default()
        }
    }

    pub fn from_declarations(declarations: Vec<Declaration>) -> Self {
        Self {
            base: None,
            base_len: 0,
            declarations: Arc::new(declarations),
            constructors: Arc::new(Vec::new()),
            recursors: Arc::new(Vec::new()),
            checked: false,
        }
    }

    #[inline]
    pub(crate) fn is_checked(&self) -> bool {
        self.checked
    }

    /// Creates a delta signature backed by this flat signature's immutable
    /// declaration vector, reusing `buffer` so checking a short proof evidence
    /// record tail avoids per-obligation `Vec<Declaration>` heap allocation.
    pub(crate) fn fork_delta_reusing(
        &self,
        mut buffer: Vec<Declaration>,
        extra_capacity: usize,
    ) -> Self {
        debug_assert!(self.base.is_none(), "fork_delta requires a flat signature");
        buffer.clear();
        if buffer.capacity() < extra_capacity {
            buffer.reserve(extra_capacity - buffer.len());
        }
        Self {
            base: Some(Arc::clone(&self.declarations)),
            base_len: self.declarations.len(),
            declarations: Arc::new(buffer),
            constructors: Arc::clone(&self.constructors),
            recursors: Arc::clone(&self.recursors),
            checked: self.checked,
        }
    }

    /// Reclaims the local delta declaration buffer when this signature is the
    /// sole remaining owner of its delta tail.
    pub(crate) fn reclaim_delta_declarations(self) -> Vec<Declaration> {
        let mut buffer = Arc::try_unwrap(self.declarations).unwrap_or_default();
        buffer.clear();
        buffer
    }

    /// Returns a checked prefix of length `len`, preserving all admitted
    /// constructor and recursor tables for declarations below `len`.
    pub fn prefix(&self, len: usize) -> Self {
        let len = len.min(self.len());
        if len == self.len() && self.base.is_none() {
            return self.clone();
        }
        let limit = len as u32;
        let constructors = if !self
            .constructors
            .last()
            .is_some_and(|&(last, _)| last >= limit)
        {
            Arc::clone(&self.constructors)
        } else {
            let ctor_cut = self
                .constructors
                .partition_point(|&(entry_index, _)| entry_index < limit);
            Arc::new(self.constructors[..ctor_cut].to_vec())
        };
        let recursors = if !self
            .recursors
            .last()
            .is_some_and(|&(last, _)| last >= limit)
        {
            Arc::clone(&self.recursors)
        } else {
            let rec_cut = self
                .recursors
                .partition_point(|&(entry_index, _)| entry_index < limit);
            Arc::new(self.recursors[..rec_cut].to_vec())
        };
        let declarations = if let Some(base) = &self.base {
            let mut out = Vec::with_capacity(len);
            let from_base = len.min(self.base_len);
            out.extend_from_slice(&base[..from_base]);
            if len > self.base_len {
                out.extend_from_slice(&self.declarations[..len - self.base_len]);
            }
            out
        } else {
            self.declarations[..len].to_vec()
        };
        Self {
            base: None,
            base_len: 0,
            declarations: Arc::new(declarations),
            constructors,
            recursors,
            checked: self.checked,
        }
    }

    #[inline]
    pub fn get(&self, index: u32) -> Option<&Declaration> {
        let declaration_index = index as usize;
        if declaration_index < self.base_len {
            self.base.as_ref()?.get(declaration_index)
        } else {
            self.declarations.get(declaration_index - self.base_len)
        }
    }

    #[inline]
    pub(crate) fn get_constructor(&self, index: u32) -> Option<&ConstructorInfo> {
        lookup_sorted_entry(&self.constructors, index)
    }

    #[inline]
    pub(crate) fn get_recursor(&self, index: u32) -> Option<&RecursorInfo> {
        lookup_sorted_entry(&self.recursors, index)
    }

    pub fn len(&self) -> usize {
        self.base_len + self.declarations.len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn declarations(&self) -> &[Declaration] {
        debug_assert!(
            self.base.is_none(),
            "delta signatures are internal and never expose a flat slice"
        );
        &self.declarations
    }

    pub(crate) fn push(&mut self, declaration: Declaration) {
        Arc::make_mut(&mut self.declarations).push(declaration);
    }

    pub(crate) fn reserve(&mut self, additional: usize) {
        if additional > 0 {
            Arc::make_mut(&mut self.declarations).reserve(additional);
        }
    }

    pub(crate) fn register_constructor(&mut self, index: u32, info: ConstructorInfo) {
        insert_sorted(Arc::make_mut(&mut self.constructors), index, info);
    }

    pub(crate) fn register_recursor(&mut self, index: u32, info: RecursorInfo) {
        insert_sorted(Arc::make_mut(&mut self.recursors), index, info);
    }
}

// Check the two endpoints before binary-searching: most registrations append
// monotonically at the tail, and out-of-range probes short-circuit in two comparisons.
#[inline]
fn lookup_sorted_entry<T>(entries: &[(u32, T)], index: u32) -> Option<&T> {
    let &(first, _) = entries.first()?;
    if index <= first {
        return (index == first).then_some(&entries[0].1);
    }
    let last_slot = entries.len() - 1;
    let last = entries[last_slot].0;
    if index >= last {
        return (index == last).then_some(&entries[last_slot].1);
    }
    if last_slot <= 1 {
        return None;
    }
    let slot = entries[1..last_slot]
        .binary_search_by_key(&index, |&(key, _)| key)
        .ok()?;
    Some(&entries[1 + slot].1)
}

fn insert_sorted<T>(entries: &mut Vec<(u32, T)>, index: u32, value: T) {
    let Some(&(last, _)) = entries.last() else {
        entries.push((index, value));
        return;
    };
    let last_slot = entries.len() - 1;
    if index >= last {
        if index == last {
            entries[last_slot].1 = value;
        } else {
            entries.push((index, value));
        }
        return;
    }
    let first = entries[0].0;
    if index <= first {
        if index == first {
            entries[0].1 = value;
        } else {
            entries.push((index, value));
            entries.rotate_right(1);
        }
        return;
    }
    if last_slot <= 1 {
        entries.push((index, value));
        entries[1..].rotate_right(1);
        return;
    }
    match entries[1..last_slot].binary_search_by_key(&index, |&(key, _)| key) {
        Ok(slot) => entries[1 + slot].1 = value,
        Err(slot) => {
            entries.push((index, value));
            entries[1 + slot..].rotate_right(1);
        }
    }
}

#[derive(Debug)]
pub struct SignatureCheckError {
    pub declaration: usize,
    pub error: CoreError,
}

pub fn check_signature(
    arena: &mut TermArena,
    declarations: &[Declaration],
    budget: &mut Budget,
) -> Result<Signature, CoreError> {
    check_signature_with_attribution(arena, declarations, budget).map_err(|failure| failure.error)
}

pub fn check_signature_with_attribution(
    arena: &mut TermArena,
    declarations: &[Declaration],
    budget: &mut Budget,
) -> Result<Signature, SignatureCheckError> {
    let mut pooled = crate::typing::VerifyScratch::acquire(arena);
    let scratch = pooled.get_mut();
    check_from(
        arena,
        Signature::new(),
        declarations,
        0,
        budget,
        crate::typing::JudgmentScratch {
            stack: &mut scratch.stack,
            inferred: &mut scratch.inferred,
        },
        &mut scratch.verified_sort_tys,
    )
}

pub(crate) fn check_signature_with_cache(
    arena: &mut TermArena,
    declarations: &[Declaration],
    budget: &mut Budget,
    inferred: &mut crate::typing::InferredTypes,
) -> Result<Signature, SignatureCheckError> {
    let mut pending = crate::typing::JudgmentStack::new();
    let mut verified_sort_tys = arena::EpochMarks::new(0);
    check_from(
        arena,
        Signature::new(),
        declarations,
        0,
        budget,
        crate::typing::JudgmentScratch {
            stack: &mut pending,
            inferred,
        },
        &mut verified_sort_tys,
    )
}

pub(crate) fn check_signature_extension_with_scratch(
    arena: &mut TermArena,
    checked: Signature,
    declarations: &[Declaration],
    start: usize,
    budget: &mut Budget,
    scratch: &mut crate::typing::VerifyScratch,
) -> Result<Signature, SignatureCheckError> {
    check_from(
        arena,
        checked,
        declarations,
        start,
        budget,
        crate::typing::JudgmentScratch {
            stack: &mut scratch.stack,
            inferred: &mut scratch.inferred,
        },
        &mut scratch.verified_sort_tys,
    )
}

/// Checks only the appended `extra_declarations` after `checked` without
/// requiring the caller to materialize or pass the verified prefix slice.
pub(crate) fn check_signature_extension_delta_with_scratch(
    arena: &mut TermArena,
    checked: Signature,
    extra_declarations: &[Declaration],
    budget: &mut Budget,
    scratch: &mut crate::typing::VerifyScratch,
) -> Result<Signature, SignatureCheckError> {
    if !extra_declarations
        .iter()
        .all(|decl| matches!(decl.kind, DeclarationKind::Ordinary))
    {
        let start = checked.len();
        let mut full = Vec::with_capacity(start + extra_declarations.len());
        if let Some(base) = &checked.base {
            full.extend_from_slice(&base[..checked.base_len]);
        }
        full.extend_from_slice(&checked.declarations);
        full.extend_from_slice(extra_declarations);
        return check_from(
            arena,
            checked,
            &full,
            start,
            budget,
            crate::typing::JudgmentScratch {
                stack: &mut scratch.stack,
                inferred: &mut scratch.inferred,
            },
            &mut scratch.verified_sort_tys,
        );
    }
    let base_position = checked.len();
    let checked_signature = checked.is_checked();
    let mut context = Context::empty().with_signature(checked);
    context.set_checked_environment(checked_signature);
    context.signature_mut().reserve(extra_declarations.len());
    scratch.verified_sort_tys.clear_and_resize(arena.len() + 1);
    for (offset, declaration) in extra_declarations.iter().enumerate() {
        let position = base_position + offset;
        context.set_level_arity(declaration.level_arity);
        let formed = (|| {
            if declaration.level_arity == 0 {
                // Appending declarations preserves the well-sortedness of any
                // already-checked type handle in this arena, so assumptions
                // sharing a previously verified type skip `clear_scoped()` and
                // sort inference even when declaration types alternate.
                let ty_index = declaration.ty.arena_index();
                if declaration.body.is_none() {
                    if scratch.verified_sort_tys.is_marked(ty_index) {
                        return Ok::<_, CoreError>(());
                    }
                    let trivial_sort = match arena.node(declaration.ty) {
                        KernelTerm::Two | KernelTerm::Empty | KernelTerm::Sort(_) => true,
                        KernelTerm::Constant {
                            declaration: target_decl,
                            levels_len: 0,
                            ..
                        } if checked_signature => {
                            context.signature().get(target_decl).is_some_and(|target| {
                                target.level_arity == 0
                                    && matches!(arena.node(target.ty), KernelTerm::Sort(_))
                            })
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
                        | KernelTerm::TwoZero
                        | KernelTerm::TwoOne
                        | KernelTerm::CaseTwo { .. }
                        | KernelTerm::Id { .. }
                        | KernelTerm::Refl { .. }
                        | KernelTerm::IdElim { .. }
                        | KernelTerm::EmptyElim { .. }
                        | KernelTerm::Squash { .. }
                        | KernelTerm::SquashIntro { .. }
                        | KernelTerm::SquashElim { .. }
                        | KernelTerm::Box { .. }
                        | KernelTerm::BoxIntro { .. }
                        | KernelTerm::BoxElim { .. }
                        | KernelTerm::Constant { .. } => false,
                    };
                    if trivial_sort {
                        if (ty_index as usize) < scratch.verified_sort_tys.len() {
                            scratch.verified_sort_tys.mark(ty_index);
                        }
                        return Ok::<_, CoreError>(());
                    }
                }
                scratch.inferred.clear_scoped();
                let ty_sort = crate::typing::infer_sort_handle_with_stack(
                    arena,
                    &mut context,
                    &mut scratch.stack,
                    declaration.ty,
                    budget,
                    &mut scratch.inferred,
                )?;
                if (ty_index as usize) < scratch.verified_sort_tys.len() {
                    scratch.verified_sort_tys.mark(ty_index);
                }
                if let Some(body) = declaration.body {
                    crate::typing::check_formed_with_stack(
                        arena,
                        &mut context,
                        crate::typing::JudgmentScratch {
                            stack: &mut scratch.stack,
                            inferred: &mut scratch.inferred,
                        },
                        body,
                        declaration.ty,
                        ty_sort,
                        budget,
                    )?;
                }
            } else {
                infer_sort(arena, &context, declaration.ty, budget)?;
                if let Some(body) = declaration.body {
                    check_type(arena, &context, body, declaration.ty, budget)?;
                }
            }
            Ok::<_, CoreError>(())
        })();
        formed.map_err(|error| SignatureCheckError {
            declaration: position,
            error,
        })?;
        context.signature_mut().push(declaration.clone());
    }
    Ok(context.into_signature())
}

/// Checks `added` after `checked`, a signature this kernel already checked,
/// and returns the two as one signature. The declarations of `checked` are
/// not checked again, so a table checked once can be extended by each of its
/// users without repeating that work. A refusal's position counts from the
/// start of `checked`.
pub fn extend_signature(
    arena: &mut TermArena,
    checked: &Signature,
    added: &[Declaration],
    budget: &mut Budget,
) -> Result<Signature, SignatureCheckError> {
    let start = checked.len();
    let mut declarations = Vec::with_capacity(start + added.len());
    declarations.extend_from_slice(checked.declarations());
    declarations.extend_from_slice(added);
    let mut pooled = crate::typing::VerifyScratch::acquire(arena);
    let scratch = pooled.get_mut();
    check_from(
        arena,
        checked.clone(),
        &declarations,
        start,
        budget,
        crate::typing::JudgmentScratch {
            stack: &mut scratch.stack,
            inferred: &mut scratch.inferred,
        },
        &mut scratch.verified_sort_tys,
    )
}

fn check_from(
    arena: &mut TermArena,
    signature: Signature,
    declarations: &[Declaration],
    mut position: usize,
    budget: &mut Budget,
    scratch: crate::typing::JudgmentScratch<'_>,
    verified_sort_tys: &mut arena::EpochMarks,
) -> Result<Signature, SignatureCheckError> {
    let crate::typing::JudgmentScratch {
        stack: pending,
        inferred,
    } = scratch;
    let checked_signature = signature.is_checked();
    let mut context = Context::empty().with_signature(signature);
    context.set_checked_environment(checked_signature);
    if position < declarations.len() {
        context
            .signature_mut()
            .reserve(declarations.len() - position);
    }
    verified_sort_tys.clear_and_resize(arena.len() + 1);
    while position < declarations.len() {
        let declaration = &declarations[position];
        match declaration.kind {
            DeclarationKind::Ordinary => {
                context.set_level_arity(declaration.level_arity);
                let formed = (|| {
                    if declaration.level_arity == 0 {
                        let ty_index = declaration.ty.arena_index();
                        if declaration.body.is_none() && verified_sort_tys.is_marked(ty_index) {
                            return Ok::<_, CoreError>(());
                        }
                        inferred.clear_scoped();
                        let ty_sort = crate::typing::infer_sort_handle_with_stack(
                            arena,
                            &mut context,
                            pending,
                            declaration.ty,
                            budget,
                            inferred,
                        )?;
                        if (ty_index as usize) < verified_sort_tys.len() {
                            verified_sort_tys.mark(ty_index);
                        }
                        if let Some(body) = declaration.body {
                            crate::typing::check_formed_with_stack(
                                arena,
                                &mut context,
                                crate::typing::JudgmentScratch {
                                    stack: pending,
                                    inferred,
                                },
                                body,
                                declaration.ty,
                                ty_sort,
                                budget,
                            )?;
                        }
                    } else {
                        infer_sort(arena, &context, declaration.ty, budget)?;
                        if let Some(body) = declaration.body {
                            check_type(arena, &context, body, declaration.ty, budget)?;
                        }
                    }
                    Ok::<_, CoreError>(())
                })();
                formed.map_err(|error| SignatureCheckError {
                    declaration: position,
                    error,
                })?;
                context.signature_mut().push(declaration.clone());
                position += 1;
            }
            DeclarationKind::Inductive {
                num_mutual,
                mutual_index,
                num_params,
                num_constructors,
            } => {
                if num_mutual == 0 || mutual_index != 0 {
                    return Err(SignatureCheckError {
                        declaration: position,
                        error: CoreError::InvalidInductiveDeclaration,
                    });
                }
                let consumed = check_inductive_block(
                    arena,
                    context.signature_mut(),
                    declarations,
                    position,
                    num_mutual,
                    num_params,
                    num_constructors,
                    budget,
                )?;
                verified_sort_tys.clear();
                position += consumed;
            }
            DeclarationKind::Constructor { .. } | DeclarationKind::Recursor { .. } => {
                return Err(SignatureCheckError {
                    declaration: position,
                    error: CoreError::InvalidInductiveDeclaration,
                });
            }
        }
    }
    Ok(context.into_signature())
}

fn mark_bitset(bits: &mut Vec<u64>, index: usize) -> bool {
    let word = index / 64;
    if word >= bits.len() {
        bits.resize(word + 1, 0);
    }
    let mask = 1u64 << (index % 64);
    let fresh = (bits[word] & mask) == 0;
    bits[word] |= mask;
    fresh
}

fn walk_assumption_closure(
    arena: &TermArena,
    declarations: &[Declaration],
    root_terms: impl IntoIterator<Item = TermHandle>,
    root_decls: &[u32],
    mut on_assumption: impl FnMut(u32),
) {
    if declarations.is_empty() {
        return;
    }
    let mut seen_terms = vec![0u64; (arena.len() + 65) / 64];
    let mut visited_decls = vec![0u64; declarations.len().div_ceil(64)];
    let mut term_stack = Vec::new();
    let mut decl_stack = Vec::new();

    for &index in root_decls {
        if (index as usize) < declarations.len() && mark_bitset(&mut visited_decls, index as usize)
        {
            decl_stack.push(index);
        }
    }

    let drain_terms = |term_stack: &mut Vec<TermHandle>,
                       seen_terms: &mut Vec<u64>,
                       visited_decls: &mut Vec<u64>,
                       decl_stack: &mut Vec<u32>| {
        while let Some(term) = term_stack.pop() {
            // Skip subtrees whose binding summary proves they contain no constants.
            if arena.has_constants(term) == Some(false) {
                continue;
            }
            if !mark_bitset(seen_terms, term.arena_index() as usize) {
                continue;
            }
            let node = arena.node(term);
            if let KernelTerm::Constant { declaration, .. } = node {
                let index = declaration;
                if (index as usize) < declarations.len()
                    && mark_bitset(visited_decls, index as usize)
                {
                    decl_stack.push(index);
                }
            } else {
                term_stack.extend(node.children());
            }
        }
    };

    term_stack.extend(root_terms);
    drain_terms(
        &mut term_stack,
        &mut seen_terms,
        &mut visited_decls,
        &mut decl_stack,
    );

    while let Some(index) = decl_stack.pop() {
        let declaration = &declarations[index as usize];
        if declaration.is_assumption() {
            on_assumption(index);
        }
        term_stack.push(declaration.ty);
        if let Some(body) = declaration.body {
            term_stack.push(body);
        }
        drain_terms(
            &mut term_stack,
            &mut seen_terms,
            &mut visited_decls,
            &mut decl_stack,
        );
    }
}

pub(crate) fn declaration_assumption_closure(
    arena: &TermArena,
    declarations: &[Declaration],
    roots: impl IntoIterator<Item = TermHandle>,
) -> Vec<u32> {
    let mut assumptions = Vec::new();
    walk_assumption_closure(arena, declarations, roots, &[], |index| {
        assumptions.push(index);
    });
    if assumptions.len() > 1 && !assumptions.is_sorted() {
        assumptions.sort_unstable();
    }
    assumptions
}

pub(crate) fn declaration_assumption_closure_count(
    arena: &TermArena,
    declarations: &[Declaration],
    roots: impl IntoIterator<Item = TermHandle>,
) -> usize {
    let mut count = 0;
    walk_assumption_closure(arena, declarations, roots, &[], |_| {
        count += 1;
    });
    count
}

/// Counts reachable assumption declarations when every term in `1..=prefix_terms`
/// and every declaration in `0..prefix_decls` is already known to be closed and
/// assumption-free (such as a sealed `CheckedIntegerPrefix`).
pub(crate) fn declaration_assumption_closure_count_beyond_prefix(
    arena: &TermArena,
    declarations: &[Declaration],
    roots: impl IntoIterator<Item = TermHandle>,
    prefix_terms: u32,
    prefix_decls: usize,
) -> usize {
    if declarations.len() <= prefix_decls {
        return 0;
    }
    declaration_assumption_closure_count_beyond_prefix_delta(
        arena,
        &declarations[prefix_decls..],
        roots,
        prefix_terms,
        prefix_decls,
    )
}

/// Zero-allocation variant of [`declaration_assumption_closure_count_beyond_prefix_delta`]
/// reusing `scratch.verified_sort_tys` and `scratch.stack.spines.args` after judgment checking.
pub(crate) fn declaration_assumption_closure_count_beyond_prefix_delta_with_scratch(
    arena: &TermArena,
    extra_declarations: &[Declaration],
    roots: impl IntoIterator<Item = TermHandle>,
    prefix_terms: u32,
    prefix_decls: usize,
    scratch: &mut crate::typing::VerifyScratch,
) -> usize {
    if extra_declarations.is_empty() || !extra_declarations.iter().any(Declaration::is_assumption) {
        return 0;
    }
    let delta_len = arena.delta_len() + 2;
    scratch.verified_sort_tys.clear_and_resize(delta_len);
    let mut inline_visited_decls = [0u64; 4];
    let mut heap_visited_decls = Vec::new();
    let visited_decls: &mut [u64] = if extra_declarations.len() <= 256 {
        &mut inline_visited_decls[..extra_declarations.len().div_ceil(64)]
    } else {
        heap_visited_decls.resize(extra_declarations.len().div_ceil(64), 0u64);
        &mut heap_visited_decls
    };
    let term_stack = scratch.stack.term_stack_mut();
    term_stack.clear();
    let mut inline_decl_stack = [0u32; 32];
    let mut inline_decl_len = 0usize;
    let mut overflow_decl_stack = Vec::new();
    let mut count = 0usize;

    let mark_decl = |bits: &mut [u64], index: usize| -> bool {
        let word = index >> 6;
        let mask = 1u64 << (index & 63);
        let already = (bits[word] & mask) != 0;
        bits[word] |= mask;
        !already
    };

    let drain_terms = |term_stack: &mut Vec<TermHandle>,
                       seen_terms: &mut arena::EpochMarks,
                       visited_decls: &mut [u64],
                       inline_decl_stack: &mut [u32; 32],
                       inline_decl_len: &mut usize,
                       overflow_decl_stack: &mut Vec<u32>| {
        while let Some(term) = term_stack.pop() {
            let slot = term.arena_index();
            if slot <= prefix_terms {
                continue;
            }
            let local_slot = slot - prefix_terms;
            if seen_terms.is_marked(local_slot) {
                continue;
            }
            seen_terms.mark(local_slot);
            let node = arena.node(term);
            if let KernelTerm::Constant { declaration, .. } = node {
                let index = declaration as usize;
                if let Some(delta_index) = index.checked_sub(prefix_decls)
                    && delta_index < extra_declarations.len()
                    && mark_decl(visited_decls, delta_index)
                {
                    if *inline_decl_len < inline_decl_stack.len() {
                        inline_decl_stack[*inline_decl_len] = delta_index as u32;
                        *inline_decl_len += 1;
                    } else {
                        overflow_decl_stack.push(delta_index as u32);
                    }
                }
            } else {
                for child in node.children() {
                    if child.arena_index() > prefix_terms {
                        term_stack.push(child);
                    }
                }
            }
        }
    };

    term_stack.extend(roots);
    drain_terms(
        term_stack,
        &mut scratch.verified_sort_tys,
        visited_decls,
        &mut inline_decl_stack,
        &mut inline_decl_len,
        &mut overflow_decl_stack,
    );

    loop {
        let next_decl = if let Some(decl) = overflow_decl_stack.pop() {
            Some(decl)
        } else if inline_decl_len > 0 {
            inline_decl_len -= 1;
            Some(inline_decl_stack[inline_decl_len])
        } else {
            None
        };
        let Some(delta_index) = next_decl else {
            break;
        };
        let declaration = &extra_declarations[delta_index as usize];
        if declaration.is_assumption() {
            count += 1;
        }
        term_stack.push(declaration.ty);
        if let Some(body) = declaration.body {
            term_stack.push(body);
        }
        drain_terms(
            term_stack,
            &mut scratch.verified_sort_tys,
            visited_decls,
            &mut inline_decl_stack,
            &mut inline_decl_len,
            &mut overflow_decl_stack,
        );
    }
    term_stack.clear();
    count
}

/// Like [`declaration_assumption_closure_count_beyond_prefix`], taking only the
/// declarations appended after `prefix_decls`.
pub(crate) fn declaration_assumption_closure_count_beyond_prefix_delta(
    arena: &TermArena,
    extra_declarations: &[Declaration],
    roots: impl IntoIterator<Item = TermHandle>,
    prefix_terms: u32,
    prefix_decls: usize,
) -> usize {
    if extra_declarations.is_empty() || !extra_declarations.iter().any(Declaration::is_assumption) {
        return 0;
    }
    let mut seen_terms = vec![0u64; (arena.delta_len() + 65) / 64];
    let mut visited_decls = vec![0u64; extra_declarations.len().div_ceil(64)];
    let mut term_stack = Vec::new();
    let mut decl_stack = Vec::new();
    let mut count = 0;

    let drain_terms = |term_stack: &mut Vec<TermHandle>,
                       seen_terms: &mut Vec<u64>,
                       visited_decls: &mut Vec<u64>,
                       decl_stack: &mut Vec<u32>| {
        while let Some(term) = term_stack.pop() {
            let slot = term.arena_index();
            if slot <= prefix_terms {
                continue;
            }
            if !mark_bitset(seen_terms, (slot - prefix_terms) as usize) {
                continue;
            }
            let node = arena.node(term);
            if let KernelTerm::Constant { declaration, .. } = node {
                let index = declaration as usize;
                if let Some(delta_index) = index.checked_sub(prefix_decls)
                    && delta_index < extra_declarations.len()
                    && mark_bitset(visited_decls, delta_index)
                {
                    decl_stack.push(delta_index as u32);
                }
            } else {
                for child in node.children() {
                    if child.arena_index() > prefix_terms {
                        term_stack.push(child);
                    }
                }
            }
        }
    };

    term_stack.extend(roots);
    drain_terms(
        &mut term_stack,
        &mut seen_terms,
        &mut visited_decls,
        &mut decl_stack,
    );

    while let Some(delta_index) = decl_stack.pop() {
        let declaration = &extra_declarations[delta_index as usize];
        if declaration.is_assumption() {
            count += 1;
        }
        term_stack.push(declaration.ty);
        if let Some(body) = declaration.body {
            term_stack.push(body);
        }
        drain_terms(
            &mut term_stack,
            &mut seen_terms,
            &mut visited_decls,
            &mut decl_stack,
        );
    }

    count
}

pub fn assumption_closure(arena: &TermArena, signature: &Signature, roots: &[u32]) -> Vec<u32> {
    let mut assumptions = Vec::new();
    walk_assumption_closure(arena, signature.declarations(), [], roots, |index| {
        assumptions.push(index);
    });
    if assumptions.len() > 1 && !assumptions.is_sorted() {
        assumptions.sort_unstable();
    }
    assumptions
}

pub fn judgment_assumption_closure(
    arena: &TermArena,
    signature: &Signature,
    terms: &[TermHandle],
) -> Vec<u32> {
    declaration_assumption_closure(arena, signature.declarations(), terms.iter().copied())
}
