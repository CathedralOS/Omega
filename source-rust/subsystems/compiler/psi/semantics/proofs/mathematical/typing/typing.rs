// Predicative dependent typing, sort inference, and typed conversion entry
// points for the mathematical proof kernel (`Pi`, `Sigma`, `Two`, `Id`,
// `Empty`, `Squash`, `Box`, and native inductives).
//
// `Context` pairs an immutable `Signature` and universe `level_arity` with a
// stack of De Bruijn binder domains (`bindings`, outermost first; `lookup`
// shifts the stored domain by `index + 1` into the current scope). Leaf terms
// (`Variable`, `Sort`, `Two`, `TwoZero`, `TwoOne`, `Empty`, `Constant`) are
// inferred directly in `infer_leaf_type`; compound terms, checking, and typed
// conversion delegate to the iterative state machine in `judgments/` so deep
// telescopes never overflow the host call stack.
//
// `checked_environment` records whether the signature and context prefix have
// already been verified by the kernel (for example inside `check_signature` and
// `check_proof_evidence_context`). When set, exact handle matches on already-
// formed domains can skip redundant sort re-checks while preserving regularity.

// Scope boundary: this module owns the public typing API (`Context`,
// `CoreError`, `infer_type`, `infer_sort`, `check_type`, `convert_retaining`),
// leaf inference, and iterative level-scope checking (`check_level`). Signature
// admission lives in `signature.rs`, inductive checking in `inductive/`, and
// weak-head reduction in `conversion/`.

// Companion files: `judgments/judgments.rs` drives the iterative judgment
// engine; `context_lookup_tests.rs` and `inference_reuse_tests.rs` test
// De Bruijn lookup bounds and scope-aware inference caching.

use crate::KernelTerm;
use crate::conversion::{Budget, InlineLevels, weak_head_normalize};
use crate::signature::Signature;
use crate::substitution::{instantiate_levels, shift};
use crate::term::{Level, Sort, Term, TermArena, TermHandle};

macro_rules! row {
    (Apply => $function:expr => $argument:expr) => {
        Term::Apply {
            function: $function,
            argument: $argument,
        }
    };
    (Pi => $domain:expr => $codomain:expr) => {
        Term::Pi {
            domain: $domain,
            codomain: $codomain,
        }
    };
    (TypeMismatch => $expected:expr => $actual:expr) => {
        CoreError::TypeMismatch {
            expected: $expected,
            actual: $actual,
        }
    };
}

#[derive(Clone, Debug, Default)]
pub struct Context {
    bindings: Vec<TermHandle>, // Binder domains outermost-first; `Variable(0)` refers to the last entry.
    level_arity: u32, // Number of universe parameters in scope (`Level::Parameter(0..level_arity)`).
    signature: Signature,
    checked_environment: bool, // True only when `signature` and `bindings` are already kernel-checked; cleared by `extend`/`with_signature`.
}

impl Context {
    pub fn empty() -> Self {
        Self {
            bindings: Vec::new(),
            level_arity: 0,
            signature: Signature::new(),
            checked_environment: false,
        }
    }

    pub fn with_level_arity(level_arity: u32) -> Self {
        Self {
            bindings: Vec::new(),
            level_arity,
            signature: Signature::new(),
            checked_environment: false,
        }
    }

    pub(crate) fn set_checked_environment(&mut self, checked: bool) {
        self.checked_environment = checked;
    }

    #[inline]
    pub(crate) fn has_checked_environment(&self) -> bool {
        self.checked_environment
    }

    pub fn level_arity(&self) -> u32 {
        self.level_arity
    }

    pub fn signature(&self) -> &Signature {
        &self.signature
    }

    pub(crate) fn set_level_arity(&mut self, level_arity: u32) {
        self.level_arity = level_arity;
    }

    pub(crate) fn signature_mut(&mut self) -> &mut Signature {
        &mut self.signature
    }

    pub(crate) fn into_signature(self) -> Signature {
        self.signature
    }

    pub fn with_signature(&self, signature: Signature) -> Context {
        Context {
            bindings: self.bindings.clone(),
            level_arity: self.level_arity,
            signature,
            checked_environment: false,
        }
    }

    pub fn extend(&self, domain: TermHandle) -> Context {
        let mut bindings = Vec::with_capacity(self.bindings.len() + 1);
        bindings.extend_from_slice(&self.bindings);
        bindings.push(domain);
        Context {
            bindings,
            level_arity: self.level_arity,
            signature: self.signature.clone(),
            checked_environment: false,
        }
    }

    pub fn lookup(&self, arena: &mut TermArena, index: u32) -> Option<TermHandle> {
        let (position, distance) = binding_position(self.bindings.len(), index)?;
        let stored = self.bindings[position];
        Some(shift(arena, stored, 0, distance))
    }

    pub fn len(&self) -> usize {
        self.bindings.len()
    }

    pub fn is_empty(&self) -> bool {
        self.bindings.is_empty()
    }
}

/// The binding lies this many slots behind the end of the context. Shifting
/// its stored type needs the same distance in the kernel's variable width.
fn binding_position(depth: usize, index: u32) -> Option<(usize, u32)> {
    let distance = index.checked_add(1)?;
    let position = depth.checked_sub(usize::try_from(distance).ok()?)?;
    Some((position, distance))
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CoreError {
    DummyTerm,
    UnboundVariable {
        index: u32,
        context_depth: usize,
    },
    LevelOverflow,
    UnboundLevelParameter {
        index: u32,
        arity: u32,
    },
    NotASort {
        term: TermHandle,
        actual_type: TermHandle,
    },
    NotAFunction {
        function: TermHandle,
        actual_type: TermHandle,
    },
    NotAPair {
        pair: TermHandle,
        actual_type: TermHandle,
    },
    StrictCaseMotiveCodomain {
        codomain: TermHandle,
    },
    CaseMotiveCodomainNotAUniverse {
        codomain: TermHandle,
    },
    StrictIdentityDomain {
        domain: TermHandle,
    },
    NotAnIdentity {
        proof: TermHandle,
        actual_type: TermHandle,
    },
    IdentityMotiveCodomainNotAFunction {
        codomain: TermHandle,
    },
    StrictIdentityMotiveCodomain {
        codomain: TermHandle,
    },
    IdentityMotiveCodomainNotAUniverse {
        codomain: TermHandle,
    },
    StrictSquashDomain {
        domain: TermHandle,
    },
    NotASquash {
        scrutinee: TermHandle,
        actual_type: TermHandle,
    },
    SquashTargetNotStrict {
        proposition: TermHandle,
    },
    NonStrictBoxDomain {
        domain: TermHandle,
    },
    NotABox {
        scrutinee: TermHandle,
        actual_type: TermHandle,
    },
    BoxMotiveCodomainNotAUniverse {
        codomain: TermHandle,
    },
    UnknownDeclaration {
        declaration: u32,
        signature_len: usize,
    },
    DeclarationArityMismatch {
        declaration: u32,
        expected: u32,
        supplied: usize,
    },
    ArgumentTypeMismatch {
        /// The application ending at the rejected argument, before substitution.
        application: TermHandle,
        /// Outermost first. Interned applications can recur under different domains.
        bindings: Box<[TermHandle]>,
        expected: TermHandle,
        actual: TermHandle,
    },
    TypeMismatch {
        expected: TermHandle,
        actual: TermHandle,
    },
    InvalidInductiveDeclaration,
    InductiveSortNotRelevant,
    InductiveParameterMismatch,
    InductiveUniverseViolation,
    NonStrictlyPositiveOccurrence,
    InvalidConstructorReturnType,
    InvalidRecursorType,
    StepCeiling,
}

pub fn infer_sort(
    arena: &mut TermArena,
    context: &Context,
    term: TermHandle,
    budget: &mut Budget,
) -> Result<Sort, CoreError> {
    let inferred = infer_type(arena, context, term, budget)?;
    inferred_sort(arena, context, term, inferred, budget)
}

#[inline]
fn inferred_sort(
    arena: &mut TermArena,
    context: &Context,
    term: TermHandle,
    inferred: TermHandle,
    budget: &mut Budget,
) -> Result<Sort, CoreError> {
    if let KernelTerm::Sort(sort) = arena.node(inferred) {
        return Ok(arena.sort_of(sort));
    }
    let head = weak_head_normalize(arena, context.signature(), inferred, budget)?;
    if let KernelTerm::Sort(sort) = arena.node(head) {
        Ok(arena.sort_of(sort))
    } else {
        Err(CoreError::NotASort {
            term,
            actual_type: head,
        })
    }
}

/// Checks that `inferred` weak-head normalizes to a universe sort and returns
/// its `TermHandle` directly, avoiding `Sort` cloning and re-interning.
#[inline]
fn inferred_sort_handle(
    arena: &mut TermArena,
    context: &Context,
    term: TermHandle,
    inferred: TermHandle,
    budget: &mut Budget,
) -> Result<TermHandle, CoreError> {
    if matches!(arena.node(inferred), KernelTerm::Sort(_)) {
        return Ok(inferred);
    }
    let head = weak_head_normalize(arena, context.signature(), inferred, budget)?;
    if matches!(arena.node(head), KernelTerm::Sort(_)) {
        Ok(head)
    } else {
        Err(CoreError::NotASort {
            term,
            actual_type: head,
        })
    }
}

/// Checks that `inferred` weak-head normalizes to a universe sort and returns
/// whether that sort is `Strict`, without cloning `Sort` / `Box<Level>`.
#[inline]
fn inferred_sort_is_strict(
    arena: &mut TermArena,
    context: &Context,
    term: TermHandle,
    inferred: TermHandle,
    budget: &mut Budget,
) -> Result<bool, CoreError> {
    if let KernelTerm::Sort(sort) = arena.node(inferred) {
        return Ok(sort.is_strict());
    }
    let head = weak_head_normalize(arena, context.signature(), inferred, budget)?;
    if let KernelTerm::Sort(sort) = arena.node(head) {
        Ok(sort.is_strict())
    } else {
        Err(CoreError::NotASort {
            term,
            actual_type: head,
        })
    }
}

pub fn infer_type(
    arena: &mut TermArena,
    context: &Context,
    term: TermHandle,
    budget: &mut Budget,
) -> Result<TermHandle, CoreError> {
    match arena.node(term) {
        KernelTerm::Pi { .. }
        | KernelTerm::Sigma { .. }
        | KernelTerm::Squash { .. }
        | KernelTerm::Box { .. }
        | KernelTerm::Lambda { .. }
        | KernelTerm::Apply { .. }
        | KernelTerm::Pair { .. }
        | KernelTerm::Fst { .. }
        | KernelTerm::Snd { .. }
        | KernelTerm::Id { .. }
        | KernelTerm::Refl { .. }
        | KernelTerm::SquashIntro { .. }
        | KernelTerm::BoxIntro { .. }
        | KernelTerm::EmptyEliminate { .. }
        | KernelTerm::CaseTwo { .. }
        | KernelTerm::BoxEliminate { .. }
        | KernelTerm::SquashEliminate { .. }
        | KernelTerm::IdEliminate { .. } => judgments::infer(arena, context, term, budget),
        KernelTerm::Dummy
        | KernelTerm::Variable(_)
        | KernelTerm::Sort(_)
        | KernelTerm::Two
        | KernelTerm::TwoZero
        | KernelTerm::TwoOne
        | KernelTerm::Empty
        | KernelTerm::Constant { .. } => infer_leaf_type(arena, context, term),
    }
}

fn infer_leaf_type(
    arena: &mut TermArena,
    context: &Context,
    term: TermHandle,
) -> Result<TermHandle, CoreError> {
    match arena.node(term) {
        KernelTerm::Dummy => Err(CoreError::DummyTerm),
        KernelTerm::Variable(index) => {
            context
                .lookup(arena, index)
                .ok_or(CoreError::UnboundVariable {
                    index,
                    context_depth: context.len(),
                })
        }
        KernelTerm::Sort(sort) => {
            let level_ref = match arena.sort_of(sort) {
                Sort::Type(level) | Sort::Strict(level) => level,
            };
            check_level(context.level_arity(), &level_ref)?;
            let level = level_ref
                .clone()
                .successor()
                .ok_or(CoreError::LevelOverflow)?;
            Ok(arena.insert(Term::Sort(Sort::Type(level))))
        }
        KernelTerm::Pi { .. }
        | KernelTerm::Sigma { .. }
        | KernelTerm::Squash { .. }
        | KernelTerm::Box { .. }
        | KernelTerm::Lambda { .. }
        | KernelTerm::Apply { .. }
        | KernelTerm::Pair { .. }
        | KernelTerm::Fst { .. }
        | KernelTerm::Snd { .. }
        | KernelTerm::Id { .. }
        | KernelTerm::Refl { .. }
        | KernelTerm::SquashIntro { .. }
        | KernelTerm::BoxIntro { .. }
        | KernelTerm::EmptyEliminate { .. }
        | KernelTerm::CaseTwo { .. }
        | KernelTerm::BoxEliminate { .. }
        | KernelTerm::SquashEliminate { .. }
        | KernelTerm::IdEliminate { .. } => unreachable!("constructor inference owns these nodes"),
        KernelTerm::Two => Ok(arena.insert(Term::Sort(Sort::Type(Level::Constant(0))))),
        KernelTerm::TwoZero | KernelTerm::TwoOne => Ok(arena.insert(Term::Two)),
        KernelTerm::Empty => Ok(arena.insert(Term::Sort(Sort::Strict(Level::Constant(0))))),
        KernelTerm::Constant {
            declaration,
            levels_start,
            levels_len,
        } => {
            let levels = arena.constant_levels(levels_start, levels_len);
            let index = declaration;
            let signature = context.signature();
            let Some(declaration) = signature.get(index) else {
                return Err(CoreError::UnknownDeclaration {
                    declaration: index,
                    signature_len: signature.len(),
                });
            };
            if levels.len() != declaration.level_arity as usize {
                return Err(CoreError::DeclarationArityMismatch {
                    declaration: index,
                    expected: declaration.level_arity,
                    supplied: levels.len(),
                });
            }
            for level in levels {
                check_level(context.level_arity(), level)?;
            }
            if levels.is_empty() || arena.has_level_params(declaration.ty) == Some(false) {
                return Ok(declaration.ty);
            }
            let levels = InlineLevels::from_slice(levels);
            instantiate_levels(arena, declaration.ty, levels.as_slice()).map_err(|index| {
                CoreError::UnboundLevelParameter {
                    index,
                    arity: declaration.level_arity,
                }
            })
        }
    }
}

pub(crate) fn convert_retaining(
    arena: &mut TermArena,
    context: &Context,
    left: TermHandle,
    right: TermHandle,
    shared_type: TermHandle,
    budget: &mut Budget,
    retained: &impl Fn(u32) -> bool,
) -> Result<bool, CoreError> {
    judgments::convert(arena, context, left, right, shared_type, budget, retained)
}

#[inline]
fn check_level(arity: u32, level: &Level) -> Result<(), CoreError> {
    match level {
        Level::Constant(_) => Ok(()),
        Level::Parameter(index) if *index < arity => Ok(()),
        Level::Parameter(index) => Err(CoreError::UnboundLevelParameter {
            index: *index,
            arity,
        }),
        Level::Successor(_) | Level::Maximum(_, _) => check_level_compound(arity, level),
    }
}

#[cold]
#[inline(never)]
fn check_level_compound(arity: u32, level: &Level) -> Result<(), CoreError> {
    let mut pending: Vec<&Level> = Vec::new();
    let mut current = level;
    loop {
        match current {
            Level::Constant(_) => {}
            Level::Parameter(index) if *index < arity => {}
            Level::Parameter(index) => {
                return Err(CoreError::UnboundLevelParameter {
                    index: *index,
                    arity,
                });
            }
            Level::Successor(inner) => {
                current = inner;
                continue;
            }
            Level::Maximum(left, right) => {
                pending.push(right);
                current = left;
                continue;
            }
        }
        let Some(next) = pending.pop() else {
            return Ok(());
        };
        current = next;
    }
}

pub(crate) fn box_body_type(
    arena: &mut TermArena,
    payload: TermHandle,
    motive: TermHandle,
) -> TermHandle {
    let shifted_motive = shift(arena, motive, 0, 1);
    let shifted_payload = shift(arena, payload, 0, 1);
    let bound = arena.insert(Term::Variable(0));
    let boxed = arena.insert(Term::BoxIntro {
        ty: shifted_payload,
        value: bound,
    });
    let body_codomain = arena.insert(row!(Apply => shifted_motive => boxed));
    arena.insert(row!(Pi => payload => body_codomain))
}

#[path = "judgments/judgments.rs"]
mod judgments;

pub(crate) use judgments::{
    InferredTypes, JudgmentScratch, JudgmentStack, VerifyScratch, check_formed_with_stack,
    check_proof_evidence_context, check_proof_evidence_context_with_stack,
    infer_sort_handle_with_stack,
};

pub fn check_type(
    arena: &mut TermArena,
    context: &Context,
    term: TermHandle,
    expected: TermHandle,
    budget: &mut Budget,
) -> Result<(), CoreError> {
    judgments::check(arena, context, term, expected, budget)
}

#[macro_export]
macro_rules! argument_error_pair_pattern {
    () => {
        $crate::CoreError::TypeMismatch { .. } | $crate::CoreError::ArgumentTypeMismatch { .. }
    };
}

pub(crate) fn purge_thread_local_scratch() {
    judgments::purge_thread_local_scratch();
}

#[cfg(test)]
mod inference_reuse_tests;

#[cfg(test)]
mod context_lookup_tests;
