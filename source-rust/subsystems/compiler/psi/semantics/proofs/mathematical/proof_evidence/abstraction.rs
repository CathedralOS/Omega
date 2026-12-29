// Abstracts selected global assumptions in proof evidence and types into Pi/Lambda binders, inlining dependent definitions.

//! A theorem must hold for arbitrary supplied subjects, not fixed global
//! constants. Turn explicitly selected assumptions into ordinary Pi/Lambda
//! binders, retaining every independent assumption and checking both judgments.

use crate::KernelTerm;
use crate::proof_evidence::{
    ProofEvidenceJudgment, ProofEvidenceScratch,
    verify_mathematical_proof_evidence_returning_signature, verify_proof_evidence_judgment,
};
use crate::typing::InferredTypes;
use crate::{
    Budget, Context, CoreError, Declaration, MathematicalProofEvidence, Signature, Term, TermArena,
    TermHandle, infer_sort, verify_mathematical_proof_evidence,
};

#[derive(Debug)]
pub struct AbstractedProofEvidence {
    pub proof_evidence: MathematicalProofEvidence,
    /// Original declaration positions map only to their retained global rows.
    /// Abstracted inputs and inlined definitions no longer need global grants.
    pub retained_declarations: Vec<Option<u32>>,
}

/// A type judgment has no proof term. Forming a required theorem type must
/// not require a proof of the conclusion it asks its caller to supply.
pub struct MathematicalJudgmentType<'a> {
    pub signature: &'a [Declaration],
    pub level_arity: u32,
    pub context: &'a [TermHandle],
    pub ty: TermHandle,
}

pub struct AbstractedType {
    pub signature: Vec<Declaration>,
    pub level_arity: u32,
    pub ty: TermHandle,
    pub retained_declarations: Vec<Option<u32>>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ProofEvidenceAbstractionError {
    Kernel(CoreError),
    UnknownAssumption(u32),
    DuplicateAssumption(u32),
    NotAnAssumption(u32),
    NotADefinition(u32),
    PolymorphicAssumption(u32),
    DependentAssumption(u32),
    LaterBinder(u32),
    DepthOverflow,
}

impl From<CoreError> for ProofEvidenceAbstractionError {
    fn from(error: CoreError) -> Self {
        Self::Kernel(error)
    }
}

impl std::fmt::Display for ProofEvidenceAbstractionError {
    fn fmt(&self, output: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(output, "{self:?}")
    }
}

impl std::error::Error for ProofEvidenceAbstractionError {}

#[derive(Clone, Copy)]
enum Binding {
    Global(u32),
    Bound(u32),
    Definition(TermHandle, u32),
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Scope {
    available: u32, // how many selected assumptions are in scope at this binder prefix
    context: u32,   // original proof context binders between selected assumptions and `depth`
    depth: u32,     // local binders entered inside the term currently being rewritten
}

impl Scope {
    fn nested(self, binders: u32) -> Result<Self, ProofEvidenceAbstractionError> {
        Ok(Self {
            depth: self
                .depth
                .checked_add(binders)
                .ok_or(ProofEvidenceAbstractionError::DepthOverflow)?,
            ..self
        })
    }
}

const EMPTY_SLOT: u32 = u32::MAX;

enum RewriteWork {
    Visit(TermHandle, Scope),
    Finish {
        original: TermHandle,
        scope: Scope,
        first: usize,
    },
    Alias(TermHandle, Scope),
}

struct Rewriter<'a> {
    arena: &'a mut TermArena,
    bindings: &'a [Binding],
    budget: &'a mut Budget,
    // Scratch belongs to the frozen input arena, before checking appends terms.
    by_slot: Vec<u32>,
    rewritten: Vec<Rewritten>,
    pending: Vec<RewriteWork>,
    values: Vec<TermHandle>,
}

struct Rewritten {
    scope: Scope,
    result: TermHandle,
    next: u32,
}

fn depends_on_selected(
    arena: &TermArena,
    root: TermHandle,
    declarations: &[bool],
    memo: &mut [Option<bool>],
    pending: &mut Vec<(TermHandle, bool)>,
    budget: &mut Budget,
) -> Result<bool, ProofEvidenceAbstractionError> {
    pending.clear();
    pending.push((root, false));
    while let Some((handle, finish)) = pending.pop() {
        budget.consume()?;
        let slot = handle.arena_index() as usize;
        if memo.get(slot).ok_or(CoreError::DummyTerm)?.is_some() {
            continue;
        }
        let node = arena.try_node(handle).ok_or(CoreError::DummyTerm)?;
        if !finish {
            pending.push((handle, true));
            pending.extend(node.children().map(|child| (child, false)));
            continue;
        }
        let dependent = if let KernelTerm::Constant { declaration, .. } = node {
            *declarations
                .get(declaration as usize)
                .ok_or(CoreError::UnknownDeclaration {
                    declaration,
                    signature_len: declarations.len(),
                })?
        } else {
            node.children().any(|child| {
                memo[child.arena_index() as usize]
                    .expect("the verified input's children were visited")
            })
        };
        memo[slot] = Some(dependent);
    }
    Ok(memo[root.arena_index() as usize].expect("the root was visited"))
}

impl<'a> Rewriter<'a> {
    fn new(
        arena: &'a mut TermArena,
        bindings: &'a [Binding],
        budget: &'a mut Budget,
        slots: usize,
        rewritten_cap: usize,
    ) -> Self {
        Self {
            arena,
            bindings,
            budget,
            by_slot: vec![EMPTY_SLOT; slots],
            rewritten: Vec::with_capacity(rewritten_cap),
            pending: Vec::new(),
            values: Vec::new(),
        }
    }

    fn find(&self, handle: TermHandle, scope: Scope) -> Result<Option<TermHandle>, CoreError> {
        let mut row = *self
            .by_slot
            .get(handle.arena_index() as usize)
            .ok_or(CoreError::DummyTerm)?;
        while row != EMPTY_SLOT {
            let saved = &self.rewritten[row as usize];
            if saved.scope == scope {
                return Ok(Some(saved.result));
            }
            row = saved.next;
        }
        Ok(None)
    }

    fn remember(&mut self, handle: TermHandle, scope: Scope, result: TermHandle) {
        let slot = &mut self.by_slot[handle.arena_index() as usize];
        let index = self.rewritten.len() as u32;
        self.rewritten.push(Rewritten {
            scope,
            result,
            next: *slot,
        });
        *slot = index;
    }

    fn term(
        &mut self,
        root: TermHandle,
        scope: Scope,
    ) -> Result<TermHandle, ProofEvidenceAbstractionError> {
        self.pending.clear();
        self.values.clear();
        self.pending.push(RewriteWork::Visit(root, scope));
        while let Some(work) = self.pending.pop() {
            self.budget.consume()?;
            match work {
                RewriteWork::Visit(handle, scope) => {
                    if let Some(result) = self.find(handle, scope)? {
                        self.values.push(result);
                        continue;
                    }
                    let node = self.arena.try_node(handle).ok_or(CoreError::DummyTerm)?;
                    if let KernelTerm::Constant {
                        declaration,
                        levels_start,
                        levels_len,
                    } = node
                    {
                        let levels = self.arena.constant_levels(levels_start, levels_len);
                        let binding = self.bindings.get(declaration as usize).ok_or(
                            CoreError::UnknownDeclaration {
                                declaration,
                                signature_len: self.bindings.len(),
                            },
                        )?;
                        let replacement = match *binding {
                            Binding::Global(mapped) => {
                                if mapped == declaration {
                                    self.remember(handle, scope, handle);
                                    self.values.push(handle);
                                    continue;
                                }
                                Term::Constant {
                                    declaration: mapped,
                                    levels: levels.to_vec(),
                                }
                            }
                            Binding::Bound(ordinal) => {
                                let relative = scope.available.checked_sub(ordinal + 1).ok_or(
                                    ProofEvidenceAbstractionError::LaterBinder(declaration),
                                )?;
                                Term::Variable(
                                    scope
                                        .depth
                                        .checked_add(scope.context)
                                        .and_then(|depth| depth.checked_add(relative))
                                        .ok_or(ProofEvidenceAbstractionError::DepthOverflow)?,
                                )
                            }
                            Binding::Definition(body, level_arity) => {
                                // A dependent definition is expanded under this
                                // exact context; it adds no hypothesis or grant.
                                if levels.len() != level_arity as usize {
                                    return Err(CoreError::DeclarationArityMismatch {
                                        declaration,
                                        expected: level_arity,
                                        supplied: levels.len(),
                                    }
                                    .into());
                                }
                                let levels = levels.to_vec();
                                let body = crate::instantiate_levels(self.arena, body, &levels)
                                    .map_err(|index| CoreError::UnboundLevelParameter {
                                        index,
                                        arity: level_arity,
                                    })?;
                                // Universe instantiation can append fresh terms;
                                // they share the same scoped rewriting table.
                                self.by_slot.resize(self.arena.len() + 1, EMPTY_SLOT);
                                self.pending.push(RewriteWork::Alias(handle, scope));
                                self.pending.push(RewriteWork::Visit(body, scope));
                                continue;
                            }
                        };
                        let result = self.arena.insert(replacement);
                        self.remember(handle, scope, result);
                        self.values.push(result);
                        continue;
                    }
                    let children = node.subterms();
                    if children.is_empty() {
                        self.values.push(handle);
                        continue;
                    }
                    self.pending.push(RewriteWork::Finish {
                        original: handle,
                        scope,
                        first: self.values.len(),
                    });
                    for (child, binders) in children.iter().rev() {
                        self.pending
                            .push(RewriteWork::Visit(child, scope.nested(binders)?));
                    }
                }
                RewriteWork::Finish {
                    original,
                    scope,
                    first,
                } => {
                    let node = self.arena.node(original);
                    let slots = node.subterms();
                    let rewritten = &self.values[first..];
                    let changed = slots
                        .iter()
                        .zip(rewritten.iter())
                        .any(|((child, _), &new_child)| child != new_child);
                    let result = if changed {
                        let rebuilt = node.with_children(self.arena, rewritten);
                        self.arena.insert(rebuilt)
                    } else {
                        original
                    };
                    self.values.truncate(first);
                    self.values.push(result);
                    self.remember(original, scope, result);
                }
                RewriteWork::Alias(original, scope) => {
                    let result = *self
                        .values
                        .last()
                        .expect("an inlined definition has one result");
                    self.remember(original, scope, result);
                }
            }
        }
        Ok(self.values.pop().expect("a root has one rewritten term"))
    }
}

fn parameter_bindings(
    declarations: &[Declaration],
    selected: &[u32],
) -> Result<Vec<Binding>, ProofEvidenceAbstractionError> {
    let mut bindings = (0..u32::try_from(declarations.len())
        .map_err(|_| ProofEvidenceAbstractionError::DepthOverflow)?)
        .map(Binding::Global)
        .collect::<Vec<_>>();
    for (ordinal, &index) in selected.iter().enumerate() {
        let declaration = declarations
            .get(index as usize)
            .ok_or(ProofEvidenceAbstractionError::UnknownAssumption(index))?;
        if !declaration.is_assumption() {
            return Err(ProofEvidenceAbstractionError::NotAnAssumption(index));
        }
        if declaration.level_arity != 0 {
            return Err(ProofEvidenceAbstractionError::PolymorphicAssumption(index));
        }
        let binding = &mut bindings[index as usize];
        if matches!(binding, Binding::Bound(_)) {
            return Err(ProofEvidenceAbstractionError::DuplicateAssumption(index));
        }
        *binding = Binding::Bound(
            u32::try_from(ordinal).map_err(|_| ProofEvidenceAbstractionError::DepthOverflow)?,
        );
    }
    Ok(bindings)
}

/// Form a dependent function type in the original signature. The listed
/// declarations become parameters in order. Other constants keep their
/// identities. This constructs a type only and supplies no inhabitant.
pub fn quantify_declaration_parameters(
    arena: &mut TermArena,
    declarations: &[Declaration],
    selected: &[u32],
    conclusion: TermHandle,
    budget: &mut Budget,
) -> Result<TermHandle, ProofEvidenceAbstractionError> {
    let count =
        u32::try_from(selected.len()).map_err(|_| ProofEvidenceAbstractionError::DepthOverflow)?;
    let bindings = parameter_bindings(declarations, selected)?;
    let slots = arena.len() + 1;
    let mut rewrite = Rewriter::new(arena, &bindings, budget, slots, 0);
    let empty = Scope {
        available: count,
        context: 0,
        depth: 0,
    };
    let mut type_term = rewrite.term(conclusion, empty)?;
    for (ordinal, &index) in selected.iter().enumerate().rev() {
        let domain = rewrite.term(
            declarations[index as usize].ty,
            Scope {
                available: ordinal as u32,
                ..empty
            },
        )?;
        type_term = rewrite.arena.insert(Term::Pi {
            domain,
            codomain: type_term,
        });
    }
    Ok(type_term)
}

/// Abstract a definition over selected assumptions while keeping independent
/// declaration identities in the original signature. Dependent definitions
/// are inlined; a dependent assumption must itself be an explicit parameter.
/// The result is ordinary syntax for the caller's next kernel judgment.
pub fn abstract_definition_parameters(
    arena: &mut TermArena,
    declarations: &[Declaration],
    selected: &[u32],
    definition: u32,
    budget: &mut Budget,
) -> Result<Declaration, ProofEvidenceAbstractionError> {
    let source = declarations
        .get(definition as usize)
        .ok_or(ProofEvidenceAbstractionError::NotADefinition(definition))?;
    let body = source
        .body
        .ok_or(ProofEvidenceAbstractionError::NotADefinition(definition))?;
    let count =
        u32::try_from(selected.len()).map_err(|_| ProofEvidenceAbstractionError::DepthOverflow)?;
    let mut bindings = parameter_bindings(declarations, selected)?;
    let slots = arena.len() + 1;
    let mut dependent = Vec::with_capacity(declarations.len());
    let mut dependencies = vec![None; slots];
    let mut dep_pending = Vec::new();
    for (index, declaration) in declarations.iter().enumerate() {
        let mut depends = matches!(bindings[index], Binding::Bound(_));
        for root in std::iter::once(declaration.ty).chain(declaration.body) {
            depends |= depends_on_selected(
                arena,
                root,
                &dependent,
                &mut dependencies,
                &mut dep_pending,
                budget,
            )?;
        }
        dependent.push(depends);
        if depends && !matches!(bindings[index], Binding::Bound(_)) {
            let body =
                declaration
                    .body
                    .ok_or(ProofEvidenceAbstractionError::DependentAssumption(
                        index as u32,
                    ))?;
            bindings[index] = Binding::Definition(body, declaration.level_arity);
        }
    }
    let mut rewrite = Rewriter::new(arena, &bindings, budget, slots, 0);
    let scope = Scope {
        available: count,
        context: 0,
        depth: 0,
    };
    let mut type_term = rewrite.term(source.ty, scope)?;
    let mut body = rewrite.term(body, scope)?;
    for (ordinal, &index) in selected.iter().enumerate().rev() {
        let domain = rewrite.term(
            declarations[index as usize].ty,
            Scope {
                available: ordinal as u32,
                ..scope
            },
        )?;
        type_term = rewrite.arena.insert(Term::Pi {
            domain,
            codomain: type_term,
        });
        body = rewrite.arena.insert(Term::Lambda { domain, body });
    }
    Ok(Declaration::definition(source.level_arity, type_term, body))
}

/// Select assumptions in the caller's intended binder order. A retained global
/// assumption cannot depend on a new local input: the caller must explicitly
/// include that premise too. Definitions may follow their subjects by inlining.
/// The original proof context closes after those new inputs, in its own order.
/// Neither a successful source query nor an equal declaration number is proof.
pub fn abstract_proof_evidence_assumptions(
    arena: &mut TermArena,
    proof_evidence: &MathematicalProofEvidence,
    selected: &[u32],
    budget: &mut Budget,
) -> Result<AbstractedProofEvidence, ProofEvidenceAbstractionError> {
    abstract_proof_evidence_assumptions_with_signature(
        arena,
        proof_evidence,
        None,
        selected,
        budget,
    )
}

pub(crate) fn abstract_proof_evidence_assumptions_with_signature(
    arena: &mut TermArena,
    proof_evidence: &MathematicalProofEvidence,
    checked: Option<(Signature, InferredTypes)>,
    selected: &[u32],
    budget: &mut Budget,
) -> Result<AbstractedProofEvidence, ProofEvidenceAbstractionError> {
    let (abstracted, _) = abstract_proof_evidence_assumptions_returning_signature(
        arena,
        proof_evidence,
        checked,
        selected,
        budget,
    )?;
    Ok(abstracted)
}

fn abstract_proof_evidence_assumptions_returning_signature(
    arena: &mut TermArena,
    proof_evidence: &MathematicalProofEvidence,
    checked: Option<(Signature, InferredTypes)>,
    selected: &[u32],
    budget: &mut Budget,
) -> Result<(AbstractedProofEvidence, Option<Signature>), ProofEvidenceAbstractionError> {
    let source_slots = arena
        .len()
        .checked_add(1)
        .ok_or(ProofEvidenceAbstractionError::DepthOverflow)?;
    if let Some((signature, mut inferred)) = checked
        && arena.is_all_valid_and_interned()
    {
        verify_proof_evidence_judgment(
            arena,
            signature,
            ProofEvidenceScratch::Inferred(&mut inferred),
            ProofEvidenceJudgment::from_evidence(proof_evidence),
            budget,
        )?;
    } else {
        verify_mathematical_proof_evidence(arena, proof_evidence, budget)?;
    }
    let selection = parameter_bindings(&proof_evidence.signature, selected)?;
    let mut dependent = Vec::with_capacity(proof_evidence.signature.len());
    let mut bindings = Vec::with_capacity(proof_evidence.signature.len());
    let mut retained_declarations = Vec::with_capacity(proof_evidence.signature.len());
    let mut global_count = 0u32;
    let mut dependencies = vec![None; source_slots];
    let mut dep_pending = Vec::new();
    for (index, declaration) in proof_evidence.signature.iter().enumerate() {
        let mut depends = matches!(selection[index], Binding::Bound(_));
        for root in std::iter::once(declaration.ty).chain(declaration.body) {
            depends |= depends_on_selected(
                arena,
                root,
                &dependent,
                &mut dependencies,
                &mut dep_pending,
                budget,
            )?;
        }
        dependent.push(depends);
        if let Binding::Bound(ordinal) = selection[index] {
            bindings.push(Binding::Bound(ordinal));
            retained_declarations.push(None);
        } else if depends {
            let body =
                declaration
                    .body
                    .ok_or(ProofEvidenceAbstractionError::DependentAssumption(
                        u32::try_from(index)
                            .map_err(|_| ProofEvidenceAbstractionError::DepthOverflow)?,
                    ))?;
            if declaration.level_arity != 0 {
                return Err(ProofEvidenceAbstractionError::PolymorphicAssumption(
                    u32::try_from(index)
                        .map_err(|_| ProofEvidenceAbstractionError::DepthOverflow)?,
                ));
            }
            bindings.push(Binding::Definition(body, declaration.level_arity));
            retained_declarations.push(None);
        } else {
            bindings.push(Binding::Global(global_count));
            retained_declarations.push(Some(global_count));
            global_count = global_count
                .checked_add(1)
                .ok_or(ProofEvidenceAbstractionError::DepthOverflow)?;
        }
    }
    let mut rewrite = Rewriter::new(arena, &bindings, budget, source_slots, source_slots);
    let empty = Scope {
        available: 0,
        context: 0,
        depth: 0,
    };
    let mut signature = Vec::with_capacity(global_count as usize);
    for (index, declaration) in proof_evidence.signature.iter().enumerate() {
        if retained_declarations[index].is_some() {
            let kind = match declaration.kind {
                crate::DeclarationKind::Ordinary => crate::DeclarationKind::Ordinary,
                crate::DeclarationKind::Inductive {
                    num_mutual,
                    mutual_index,
                    num_params,
                    num_constructors,
                } => crate::DeclarationKind::Inductive {
                    num_mutual,
                    mutual_index,
                    num_params,
                    num_constructors,
                },
                crate::DeclarationKind::Constructor {
                    inductive,
                    constructor_index,
                } => crate::DeclarationKind::Constructor {
                    inductive: retained_declarations
                        .get(inductive as usize)
                        .and_then(|slot| *slot)
                        .ok_or(ProofEvidenceAbstractionError::Kernel(
                            CoreError::InvalidInductiveDeclaration,
                        ))?,
                    constructor_index,
                },
                crate::DeclarationKind::Recursor { inductive } => {
                    crate::DeclarationKind::Recursor {
                        inductive: retained_declarations
                            .get(inductive as usize)
                            .and_then(|slot| *slot)
                            .ok_or(ProofEvidenceAbstractionError::Kernel(
                                CoreError::InvalidInductiveDeclaration,
                            ))?,
                    }
                }
            };
            signature.push(Declaration {
                level_arity: declaration.level_arity,
                ty: rewrite.term(declaration.ty, empty)?,
                body: declaration
                    .body
                    .map(|body| rewrite.term(body, empty))
                    .transpose()?,
                kind,
            });
        }
    }
    let count =
        u32::try_from(selected.len()).map_err(|_| ProofEvidenceAbstractionError::DepthOverflow)?;
    let mut context = Vec::with_capacity(selected.len() + proof_evidence.context.len());
    for (ordinal, index) in selected.iter().copied().enumerate() {
        context.push(
            rewrite.term(
                proof_evidence.signature[index as usize].ty,
                Scope {
                    available: u32::try_from(ordinal)
                        .map_err(|_| ProofEvidenceAbstractionError::DepthOverflow)?,
                    ..empty
                },
            )?,
        );
    }
    for (position, binding) in proof_evidence.context.iter().copied().enumerate() {
        context.push(
            rewrite.term(
                binding,
                Scope {
                    available: count,
                    context: u32::try_from(position)
                        .map_err(|_| ProofEvidenceAbstractionError::DepthOverflow)?,
                    depth: 0,
                },
            )?,
        );
    }
    let scope = Scope {
        available: count,
        context: u32::try_from(proof_evidence.context.len())
            .map_err(|_| ProofEvidenceAbstractionError::DepthOverflow)?,
        depth: 0,
    };
    let mut term = rewrite.term(proof_evidence.term, scope)?;
    let mut expected = rewrite.term(proof_evidence.expected, scope)?;
    for domain in context.into_iter().rev() {
        term = rewrite.arena.insert(Term::Lambda { domain, body: term });
        expected = rewrite.arena.insert(Term::Pi {
            domain,
            codomain: expected,
        });
    }
    let proof_evidence = MathematicalProofEvidence {
        signature,
        level_arity: proof_evidence.level_arity,
        context: Vec::new(),
        term,
        expected,
    };
    let checked_abstracted = verify_mathematical_proof_evidence_returning_signature(
        rewrite.arena,
        &proof_evidence,
        rewrite.budget,
    )?
    .map(|(sig, _)| sig);
    Ok((
        AbstractedProofEvidence {
            proof_evidence,
            retained_declarations,
        },
        checked_abstracted,
    ))
}

/// Close the same subject and premise telescope for a type alone. The checked
/// type is first abstracted as a type-valued function; replacing its outer
/// lambdas with Pi binders forms the requested implication, without inventing
/// a witness of its conclusion.
pub fn abstract_judgment_type(
    arena: &mut TermArena,
    source: MathematicalJudgmentType<'_>,
    selected: &[u32],
    budget: &mut Budget,
) -> Result<AbstractedType, ProofEvidenceAbstractionError> {
    let mut inferred = InferredTypes::for_arena(arena);
    let signature = crate::signature::check_signature_with_cache(
        arena,
        source.signature,
        budget,
        &mut inferred,
    )
    .map_err(|failure| failure.error)?;
    let mut context =
        Context::with_level_arity(source.level_arity).with_signature(signature.clone());
    for &binding in source.context {
        infer_sort(arena, &context, binding, budget)?;
        context = context.extend(binding);
    }
    let sort = infer_sort(arena, &context, source.ty, budget)?;
    let expected = arena.insert(Term::Sort(sort));
    let checked = arena
        .is_all_valid_and_interned()
        .then_some((signature, inferred));
    let (abstracted, checked_abstracted) = abstract_proof_evidence_assumptions_returning_signature(
        arena,
        &MathematicalProofEvidence {
            signature: source.signature.to_vec(),
            level_arity: source.level_arity,
            context: source.context.to_vec(),
            term: source.ty,
            expected,
        },
        checked,
        selected,
        budget,
    )?;
    let count = selected
        .len()
        .checked_add(source.context.len())
        .ok_or(ProofEvidenceAbstractionError::DepthOverflow)?;
    let mut ty = abstracted.proof_evidence.term;
    let mut domains = Vec::with_capacity(count);
    for _ in 0..count {
        let KernelTerm::Lambda { domain, body } = arena.node(ty) else {
            return Err(ProofEvidenceAbstractionError::Kernel(CoreError::DummyTerm));
        };
        domains.push(domain);
        ty = body.handle();
    }
    for domain in domains.into_iter().rev() {
        ty = arena.insert(Term::Pi {
            domain: domain.handle(),
            codomain: ty,
        });
    }
    let abstracted_signature = match checked_abstracted {
        Some(signature) => signature,
        None => {
            crate::signature::check_signature(arena, &abstracted.proof_evidence.signature, budget)?
        }
    };
    let context =
        Context::with_level_arity(source.level_arity).with_signature(abstracted_signature);
    infer_sort(arena, &context, ty, budget)?;
    Ok(AbstractedType {
        signature: abstracted.proof_evidence.signature,
        level_arity: source.level_arity,
        ty,
        retained_declarations: abstracted.retained_declarations,
    })
}
