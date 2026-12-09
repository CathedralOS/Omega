use std::collections::BTreeSet;
use std::sync::Arc;

use super::conversion::Budget;
use super::inductive::{ConstructorInfo, RecursorInfo, check_inductive_block};
use super::term::{Term, TermArena, TermHandle};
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
    pub level_arity: u32,
    pub ty: TermHandle,
    pub body: Option<TermHandle>,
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
        num_params: u32,
        num_constructors: u32,
        ty: TermHandle,
    ) -> Self {
        Self::mutual_inductive(level_arity, 1, 0, num_params, num_constructors, ty)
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
    declarations: Arc<Vec<Declaration>>,
    constructors: Arc<crate::substitution::FastHashMap<u32, ConstructorInfo>>,
    recursors: Arc<crate::substitution::FastHashMap<u32, RecursorInfo>>,
}

impl Signature {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn from_declarations(declarations: Vec<Declaration>) -> Self {
        Self {
            declarations: Arc::new(declarations),
            constructors: Arc::new(crate::substitution::FastHashMap::default()),
            recursors: Arc::new(crate::substitution::FastHashMap::default()),
        }
    }

    /// Returns a checked prefix of length `len`, preserving all admitted
    /// constructor and recursor tables for declarations below `len`.
    pub fn prefix(&self, len: usize) -> Self {
        let len = len.min(self.declarations.len());
        let limit = len as u32;
        let constructors = self
            .constructors
            .iter()
            .filter(|&(&idx, _)| idx < limit)
            .map(|(&k, v)| (k, v.clone()))
            .collect();
        let recursors = self
            .recursors
            .iter()
            .filter(|&(&idx, _)| idx < limit)
            .map(|(&k, v)| (k, v.clone()))
            .collect();
        Self {
            declarations: Arc::new(self.declarations[..len].to_vec()),
            constructors: Arc::new(constructors),
            recursors: Arc::new(recursors),
        }
    }

    pub fn get(&self, index: u32) -> Option<&Declaration> {
        self.declarations.get(usize::try_from(index).ok()?)
    }

    pub(crate) fn get_constructor(&self, index: u32) -> Option<&ConstructorInfo> {
        self.constructors.get(&index)
    }

    pub(crate) fn get_recursor(&self, index: u32) -> Option<&RecursorInfo> {
        self.recursors.get(&index)
    }

    pub fn len(&self) -> usize {
        self.declarations.len()
    }

    pub fn is_empty(&self) -> bool {
        self.declarations.is_empty()
    }

    pub fn declarations(&self) -> &[Declaration] {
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
        Arc::make_mut(&mut self.constructors).insert(index, info);
    }

    pub(crate) fn register_recursor(&mut self, index: u32, info: RecursorInfo) {
        Arc::make_mut(&mut self.recursors).insert(index, info);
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
    let mut inferred = crate::typing::InferredTypes::new();
    check_from(
        arena,
        Signature::new(),
        declarations,
        0,
        budget,
        &mut inferred,
    )
}

pub(crate) fn check_signature_with_cache(
    arena: &mut TermArena,
    declarations: &[Declaration],
    budget: &mut Budget,
    inferred: &mut crate::typing::InferredTypes,
) -> Result<Signature, SignatureCheckError> {
    check_from(arena, Signature::new(), declarations, 0, budget, inferred)
}

pub(crate) fn check_signature_extension_with_cache(
    arena: &mut TermArena,
    checked: Signature,
    declarations: &[Declaration],
    start: usize,
    budget: &mut Budget,
    inferred: &mut crate::typing::InferredTypes,
) -> Result<Signature, SignatureCheckError> {
    check_from(arena, checked, declarations, start, budget, inferred)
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
    let mut declarations = checked.declarations().to_vec();
    declarations.extend_from_slice(added);
    let mut inferred = crate::typing::InferredTypes::new();
    check_from(
        arena,
        checked.clone(),
        &declarations,
        start,
        budget,
        &mut inferred,
    )
}

fn check_from(
    arena: &mut TermArena,
    signature: Signature,
    declarations: &[Declaration],
    mut position: usize,
    budget: &mut Budget,
    inferred: &mut crate::typing::InferredTypes,
) -> Result<Signature, SignatureCheckError> {
    let mut context = Context::empty().with_signature(signature);
    if position < declarations.len() {
        context
            .signature_mut()
            .reserve(declarations.len() - position);
    }
    let mut pending = crate::typing::JudgmentStack::new();
    while position < declarations.len() {
        let declaration = &declarations[position];
        match declaration.kind {
            DeclarationKind::Ordinary => {
                context.set_level_arity(declaration.level_arity);
                let formed = (|| {
                    if declaration.level_arity == 0 {
                        inferred.clear_scoped();
                        crate::typing::infer_sort_cached_in(
                            arena,
                            &mut context,
                            &mut pending,
                            declaration.ty,
                            budget,
                            inferred,
                        )?;
                        if let Some(body) = declaration.body {
                            crate::typing::check_cached_in(
                                arena,
                                &mut context,
                                &mut pending,
                                body,
                                declaration.ty,
                                budget,
                                inferred,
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
            let node = arena.node(term);
            if !mark_bitset(seen_terms, term.arena_index() as usize) {
                continue;
            }
            if let Term::Constant { declaration, .. } = node {
                let index = *declaration;
                if (index as usize) < declarations.len()
                    && mark_bitset(visited_decls, index as usize)
                {
                    decl_stack.push(index);
                }
            } else {
                term_stack.extend(node.subterms().iter().rev().map(|(child, _)| child));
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
) -> BTreeSet<u32> {
    let mut assumptions = BTreeSet::new();
    walk_assumption_closure(arena, declarations, roots, &[], |index| {
        assumptions.insert(index);
    });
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
    let mut seen_terms = vec![0u64; (arena.delta_len() + 65) / 64];
    let mut visited_decls =
        vec![0u64; declarations.len().saturating_sub(prefix_decls).div_ceil(64)];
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
            if let Term::Constant { declaration, .. } = node {
                let index = *declaration as usize;
                if index >= prefix_decls
                    && index < declarations.len()
                    && mark_bitset(visited_decls, index - prefix_decls)
                {
                    decl_stack.push(*declaration);
                }
            } else {
                term_stack.extend(node.subterms().iter().rev().map(|(child, _)| child));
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

    while let Some(index) = decl_stack.pop() {
        let declaration = &declarations[index as usize];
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

pub fn assumption_closure(
    arena: &TermArena,
    signature: &Signature,
    roots: &[u32],
) -> BTreeSet<u32> {
    let mut assumptions = BTreeSet::new();
    walk_assumption_closure(arena, signature.declarations(), [], roots, |index| {
        assumptions.insert(index);
    });
    assumptions
}

pub fn judgment_assumption_closure(
    arena: &TermArena,
    signature: &Signature,
    terms: &[TermHandle],
) -> BTreeSet<u32> {
    declaration_assumption_closure(arena, signature.declarations(), terms.iter().copied())
}
