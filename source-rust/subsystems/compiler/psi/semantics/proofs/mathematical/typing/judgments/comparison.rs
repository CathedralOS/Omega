// Iterative type-directed conversion state machine with strict proof irrelevance, delta congruence, and speculative spine comparison.

use super::super::{
    Context, CoreError, box_body_type, inferred_sort_handle, inferred_sort_is_strict,
};
use super::JudgmentValue;
use crate::KernelTerm;
use crate::conversion::{Budget, weak_head_normalize_retaining};
use crate::signature::Signature;
use crate::substitution::{instantiate_levels, shift, substitute};
use crate::term::{Term, TermArena, TermHandle, levels_equal};

#[derive(Clone, Copy)]
pub(super) enum Retention {
    ExpandAll,
    Caller,
}

impl Retention {
    #[inline]
    fn retains(self, declaration: u32, caller_retained: &impl Fn(u32) -> bool) -> bool {
        match self {
            Self::ExpandAll => false,
            Self::Caller => caller_retained(declaration),
        }
    }
}

fn expand_all(_: u32) -> bool {
    false
}

fn retain_all(_: u32) -> bool {
    true
}

#[derive(Clone, Copy)]
pub(super) struct Terms {
    pub left: TermHandle,
    pub right: TermHandle,
}

fn terms(left: TermHandle, right: TermHandle) -> Terms {
    Terms { left, right }
}

#[derive(Clone, Copy)]
pub(super) struct Query {
    pub terms: Terms,
    pub shared_type: TermHandle,
    pub retained: Retention, // Policy controlling which definitions stay opaque during WHNF and delta congruence.
}

impl Query {
    pub(super) fn ordinary(left: TermHandle, right: TermHandle, shared_type: TermHandle) -> Self {
        Self {
            terms: Terms { left, right },
            shared_type,
            retained: Retention::ExpandAll,
        }
    }
}

impl Terms {
    fn at(self, shared_type: TermHandle, retained: Retention) -> Query {
        Query {
            terms: self,
            shared_type,
            retained,
        }
    }
}

pub(super) enum Step {
    Infer { term: TermHandle, next: Work },
    Compare { query: Query, next: Option<Work> },
    Complete(bool),
}

fn infer(term: TermHandle, next: Work) -> Step {
    Step::Infer { term, next }
}
fn compare(query: Query, next: Option<Work>) -> Step {
    Step::Compare { query, next }
}

pub(super) enum Second {
    Stored(TermHandle),
    Project(TermHandle),
}

impl Second {
    fn resolve(self, arena: &mut TermArena) -> TermHandle {
        match self {
            Self::Stored(value) => value,
            Self::Project(pair) => arena.insert(Term::Snd { pair }),
        }
    }
}

pub(super) enum TypeTail {
    Return,
    Binders {
        domain: TermHandle,
        codomains: Terms,
    },
    Identity {
        carrier: TermHandle,
        left: Terms,
        right: Terms,
    },
    Empty {
        scrutinees: Terms,
    },
    Squash {
        proposition: TermHandle,
        functions: Terms,
        scrutinees: Terms,
    },
    IdentityElim {
        motives: Terms,
        bases: Terms,
        endpoints: Terms,
        proofs: Terms,
        ty: TermHandle,
        fixed: Terms,
        proof_type: TermHandle,
    },
    BoxEliminate {
        motives: Terms,
        bodies: Terms,
        scrutinees: Terms,
        payload: TermHandle,
        box_type: TermHandle,
    },
}

pub(super) enum Elimination {
    Two {
        motive: TermHandle,
        zero: Terms,
        one: Terms,
        scrutinees: Terms,
    },
    IdentityBases {
        motive: TermHandle,
        bases: Terms,
        ty: TermHandle,
        fixed: TermHandle,
    },
    BoxBodies {
        motive: TermHandle,
        bodies: Terms,
        payload: TermHandle,
    },
}

pub(super) struct PairFirstWork {
    left: Second,
    right: Second,
    codomain: TermHandle,
    substitution: TermHandle,
    retained: Retention,
}

pub(super) struct SpeculativeSpineTypeWork {
    fallback: Query, // Full-WHNF query to resume if any speculative argument check fails.
    remaining: Vec<Terms>, // Argument pairs stored right-to-left so `pop()` visits them left-to-right.
}

pub(super) struct SpeculativeSpineArgWork {
    fallback: Query, // Full-WHNF query to resume if this argument pair is not convertible.
    codomain: TermHandle,
    substitution: TermHandle, // Left argument substituted into `codomain` once the pair is proved equal.
    remaining: Vec<Terms>,    // Remaining argument pairs right-to-left.
}

pub(super) struct MotiveTypeWork {
    motives: Terms,
    tail: Elimination,
    retained: Retention,
}

pub(super) struct MotivesComparedWork {
    tail: Elimination,
    retained: Retention,
}

pub(super) struct CaseScrutineesWork {
    motive: TermHandle,
    zero: Terms,
    one: Terms,
    retained: Retention,
}

pub(super) struct CaseZeroWork {
    motive: TermHandle,
    one: Terms,
    retained: Retention,
}

pub(super) struct IdentityLeftProofTypeWork {
    motives: Terms,
    bases: Terms,
    endpoints: Terms,
    proofs: Terms,
    retained: Retention,
}

pub(super) struct IdentityRightProofTypeWork {
    motives: Terms,
    bases: Terms,
    endpoints: Terms,
    proofs: Terms,
    left_ty: TermHandle,
    left_fixed: TermHandle,
    proof_type: TermHandle,
    retained: Retention,
}

pub(super) struct IdentityFixedWork {
    motives: Terms,
    bases: Terms,
    endpoints: Terms,
    proofs: Terms,
    ty: TermHandle,
    fixed: TermHandle,
    proof_type: TermHandle,
    retained: Retention,
}

pub(super) struct IdentityEndpointsWork {
    motives: Terms,
    bases: Terms,
    proofs: Terms,
    ty: TermHandle,
    fixed: TermHandle,
    proof_type: TermHandle,
    retained: Retention,
}

pub(super) struct IdentityProofsWork {
    motives: Terms,
    bases: Terms,
    ty: TermHandle,
    fixed: TermHandle,
    retained: Retention,
}

pub(super) struct SquashTypeWork {
    proposition: TermHandle,
    functions: Terms,
    scrutinees: Terms,
    retained: Retention,
}

pub(super) struct SquashScrutineesWork {
    proposition: TermHandle,
    functions: Terms,
    carrier: TermHandle,
    retained: Retention,
}

pub(super) struct BoxLeftScrutineeTypeWork {
    motives: Terms,
    bodies: Terms,
    scrutinees: Terms,
    retained: Retention,
}

pub(super) struct BoxRightScrutineeTypeWork {
    motives: Terms,
    bodies: Terms,
    scrutinees: Terms,
    left_payload: TermHandle,
    box_type: TermHandle,
    retained: Retention,
}

pub(super) struct BoxScrutineesWork {
    motives: Terms,
    bodies: Terms,
    payload: TermHandle,
    retained: Retention,
}

pub(super) enum Work {
    SharedSort(Query),
    TypeSort {
        types: Terms,
        tail: TypeTail,
        retained: Retention,
    },
    TypesCompared {
        tail: TypeTail,
        retained: Retention,
    },
    BinderCodomainSort {
        codomains: Terms,
        retained: Retention,
    },
    ThenCompare(Query),
    PairFirst(PairFirstWork),
    FunctionType {
        functions: Terms,
        arguments: Terms,
        retained: Retention,
    },
    SpeculativeSpineType(SpeculativeSpineTypeWork),
    SpeculativeSpineArg(SpeculativeSpineArgWork),
    ProjectionType {
        pairs: Terms,
        retained: Retention,
    },
    MotiveType(MotiveTypeWork),
    MotivesCompared(MotivesComparedWork),
    CaseScrutinees(CaseScrutineesWork),
    CaseZero(CaseZeroWork),
    IdentityLeftProofType(IdentityLeftProofTypeWork),
    IdentityRightProofType(IdentityRightProofTypeWork),
    IdentityFixed(IdentityFixedWork),
    IdentityEndpoints(IdentityEndpointsWork),
    IdentityProofs(IdentityProofsWork),
    SquashType(SquashTypeWork),
    SquashScrutinees(SquashScrutineesWork),
    BoxLeftScrutineeType(BoxLeftScrutineeTypeWork),
    BoxRightScrutineeType(BoxRightScrutineeTypeWork),
    BoxScrutinees(BoxScrutineesWork),
}

fn head(
    arena: &mut TermArena,
    context: &Context,
    term: TermHandle,
    budget: &mut Budget,
    retained: Retention,
    caller_retained: &impl Fn(u32) -> bool,
) -> Result<TermHandle, CoreError> {
    match retained {
        Retention::ExpandAll => {
            weak_head_normalize_retaining(arena, context.signature(), term, budget, &expand_all)
        }
        Retention::Caller => {
            weak_head_normalize_retaining(arena, context.signature(), term, budget, caller_retained)
        }
    }
}

fn unfold_value_definition(
    arena: &mut TermArena,
    signature: &Signature,
    term: TermHandle,
    retained: Retention,
    caller_retained: &impl Fn(u32) -> bool,
) -> Option<(u32, TermHandle)> {
    let KernelTerm::Constant {
        declaration,
        levels_start,
        levels_len,
    } = arena.node(term)
    else {
        return None;
    };
    let levels = arena.constant_levels(levels_start, levels_len);
    let index = declaration;
    if retained.retains(index, caller_retained) {
        return None;
    }
    let decl = signature.get(index)?;
    let body = decl.body?;
    // Only unfold value-shaped definitions (such as binary numeral prefixes),
    // never function or type definitions that require beta/iota reduction.
    if !matches!(
        arena.node(body),
        KernelTerm::Apply { .. } | KernelTerm::Constant { .. }
    ) {
        return None;
    }
    if levels.is_empty() || arena.has_level_params(body) == Some(false) {
        Some((index, body))
    } else {
        let levels = levels.to_vec();
        instantiate_levels(arena, body, &levels)
            .ok()
            .map(|inst| (index, inst))
    }
}

fn can_align_with(arena: &TermArena, unfolded: TermHandle, other: TermHandle) -> bool {
    arena.structurally_equal_dag(unfolded, other)
        || matches!(arena.node(unfolded), KernelTerm::Constant { .. })
        || matches!(
            (arena.node(unfolded), arena.node(other)),
            (KernelTerm::Apply { .. }, KernelTerm::Apply { .. })
        )
}

fn is_pure_apply_spine(arena: &TermArena, signature: &Signature, mut inner: TermHandle) -> bool {
    // Descending edges in an interned arena exclude cycles.
    if !arena.is_all_valid_and_interned() {
        return false;
    }
    while let KernelTerm::Apply { function, argument } = arena.node(inner) {
        let KernelTerm::Constant {
            declaration,
            levels_len,
            ..
        } = arena.node(function.handle())
        else {
            return false;
        };
        let Some(head) = signature.get(declaration) else {
            return false;
        };
        if head.level_arity != levels_len
            || matches!(head.kind, crate::DeclarationKind::Recursor { .. })
        {
            return false;
        }
        inner = argument.handle();
    }
    matches!(arena.node(inner), KernelTerm::Variable(0))
}

fn spine_redex(
    arena: &TermArena,
    signature: &Signature,
    term: KernelTerm,
    retained: Retention,
    caller_retained: &impl Fn(u32) -> bool,
) -> Option<(TermHandle, TermHandle)> {
    let KernelTerm::Apply { function, argument } = term else {
        return None;
    };
    let KernelTerm::Constant {
        declaration,
        levels_len,
        ..
    } = arena.node(function.handle())
    else {
        return None;
    };
    if levels_len != 0 || retained.retains(declaration, caller_retained) {
        return None;
    }
    let definition = signature.get(declaration)?;
    if definition.level_arity != 0 || definition.kind != crate::signature::DeclarationKind::Ordinary
    {
        return None;
    }
    let KernelTerm::Lambda { body, .. } = arena.node(definition.body?) else {
        return None;
    };
    is_pure_apply_spine(arena, signature, body.handle())
        .then_some((body.handle(), argument.handle()))
}

/// Congruence under value unfolding and one-step pure-spine delta/beta reduction.
///
/// Comparing `f a` against `f b` where `a` is a named definition whose body is
/// `b` (for example binary numeral prefixes under `int_pow2`, `int_mul`, or
/// `int_double`) closes by application congruence and one delta step without
/// weak-head normalizing `f` into unary `Nat`. Every delta unfold charges
/// `budget` and respects `retained`; any mismatch returns `Ok(false)` so the
/// caller falls back to full weak-head normalization.
fn try_delta_congruent(
    arena: &mut TermArena,
    signature: &Signature,
    left: TermHandle,
    right: TermHandle,
    budget: &mut Budget,
    retained: Retention,
    caller_retained: &impl Fn(u32) -> bool,
) -> Result<bool, CoreError> {
    let mut inline = [(TermHandle::invalid(), TermHandle::invalid()); 16];
    let mut inline_len = 0usize;
    let mut overflow: Vec<(TermHandle, TermHandle)> = Vec::new();
    let mut pair = Some((left, right));
    while let Some((current_left, current_right)) = pair.take().or_else(|| {
        if !overflow.is_empty() {
            overflow.pop()
        } else if inline_len > 0 {
            inline_len -= 1;
            Some(inline[inline_len])
        } else {
            None
        }
    }) {
        if current_left == current_right
            || arena.structurally_equal_dag(current_left, current_right)
        {
            continue;
        }
        let nodes = (arena.node(current_left), arena.node(current_right));
        // Decomposing mismatched heads first would lose the argument needed for beta.
        let same_head = matches!(
            nodes,
            (KernelTerm::Apply { function: left, .. }, KernelTerm::Apply { function: right, .. })
                if left == right
        );
        if !same_head {
            if let Some((inner, argument)) =
                spine_redex(arena, signature, nodes.0, retained, caller_retained)
            {
                budget.consume()?;
                budget.consume()?;
                pair = Some((substitute(arena, inner, argument), current_right));
                continue;
            }
            if let Some((inner, argument)) =
                spine_redex(arena, signature, nodes.1, retained, caller_retained)
            {
                budget.consume()?;
                budget.consume()?;
                pair = Some((current_left, substitute(arena, inner, argument)));
                continue;
            }
        }
        match nodes {
            (
                KernelTerm::Apply {
                    function: left_function,
                    argument: left_argument,
                },
                KernelTerm::Apply {
                    function: right_function,
                    argument: right_argument,
                },
            ) => {
                if inline_len < inline.len() && overflow.is_empty() {
                    inline[inline_len] = (left_argument.handle(), right_argument.handle());
                    inline_len += 1;
                } else {
                    overflow.push((left_argument.handle(), right_argument.handle()));
                }
                pair = Some((left_function.handle(), right_function.handle()));
            }
            (
                KernelTerm::Constant {
                    declaration: left_declaration,
                    levels_start: left_start,
                    levels_len: left_len,
                },
                KernelTerm::Constant {
                    declaration: right_declaration,
                    levels_start: right_start,
                    levels_len: right_len,
                },
            ) if left_declaration == right_declaration => {
                let left_levels = arena.constant_levels(left_start, left_len);
                let right_levels = arena.constant_levels(right_start, right_len);
                if left_levels.len() == right_levels.len()
                    && left_levels
                        .iter()
                        .zip(right_levels)
                        .all(|(left_level, right_level)| levels_equal(left_level, right_level))
                {
                    continue;
                }
                return Ok(false);
            }
            _ => {
                let left_unfolded = unfold_value_definition(
                    arena,
                    signature,
                    current_left,
                    retained,
                    caller_retained,
                );
                let right_unfolded = unfold_value_definition(
                    arena,
                    signature,
                    current_right,
                    retained,
                    caller_retained,
                );
                let Some(next_pair) = (match (left_unfolded, right_unfolded) {
                    (Some((left_decl, left_body)), Some((right_decl, right_body))) => {
                        budget.consume()?;
                        if left_decl >= right_decl {
                            Some((left_body, current_right))
                        } else {
                            Some((current_left, right_body))
                        }
                    }
                    (Some((_, left_body)), None)
                        if can_align_with(arena, left_body, current_right) =>
                    {
                        budget.consume()?;
                        Some((left_body, current_right))
                    }
                    (None, Some((_, right_body)))
                        if can_align_with(arena, right_body, current_left) =>
                    {
                        budget.consume()?;
                        Some((current_left, right_body))
                    }
                    _ => None,
                }) else {
                    return Ok(false);
                };
                pair = Some(next_pair);
            }
        }
    }
    Ok(true)
}

/// Collects the matching application spine `c a_1 ... a_k` vs `c b_1 ... b_k`
/// when `c` is an identical unfoldable constant on both sides, returning
/// `(c, [(a_k, b_k), ..., (a_1, b_1)])` so popping walks arguments left-to-right.
fn shared_unfoldable_spine(
    arena: &TermArena,
    signature: &Signature,
    left: TermHandle,
    right: TermHandle,
    retained: Retention,
    caller_retained: &impl Fn(u32) -> bool,
) -> Option<(TermHandle, Vec<Terms>)> {
    // First walk heads without allocating; only build `Vec<Terms>` when both
    // spines share the same unfoldable constant head with equal levels.
    let mut current_left = left;
    let mut current_right = right;
    let mut depth = 0usize;
    loop {
        match (arena.node(current_left), arena.node(current_right)) {
            (
                KernelTerm::Apply {
                    function: left_function,
                    ..
                },
                KernelTerm::Apply {
                    function: right_function,
                    ..
                },
            ) => {
                depth += 1;
                current_left = left_function.handle();
                current_right = right_function.handle();
            }
            (
                KernelTerm::Constant {
                    declaration: left_declaration,
                    levels_start: left_start,
                    levels_len: left_len,
                },
                KernelTerm::Constant {
                    declaration: right_declaration,
                    levels_start: right_start,
                    levels_len: right_len,
                },
            ) if depth > 0
                && left_declaration == right_declaration
                && !retained.retains(left_declaration, caller_retained) =>
            {
                let left_levels = arena.constant_levels(left_start, left_len);
                let right_levels = arena.constant_levels(right_start, right_len);
                if !(signature
                    .get(left_declaration)
                    .is_some_and(|decl| decl.body.is_some())
                    && left_levels.len() == right_levels.len()
                    && left_levels
                        .iter()
                        .zip(right_levels)
                        .all(|(left_level, right_level)| levels_equal(left_level, right_level)))
                {
                    return None;
                }
                let head_term = current_left;
                let mut arguments = Vec::with_capacity(depth);
                let (mut walk_left, mut walk_right) = (left, right);
                for _ in 0..depth {
                    let (
                        KernelTerm::Apply {
                            function: left_function,
                            argument: left_argument,
                        },
                        KernelTerm::Apply {
                            function: right_function,
                            argument: right_argument,
                        },
                    ) = (arena.node(walk_left), arena.node(walk_right))
                    else {
                        unreachable!()
                    };
                    arguments.push(terms(left_argument.handle(), right_argument.handle()));
                    walk_left = left_function.handle();
                    walk_right = right_function.handle();
                }
                return Some((head_term, arguments));
            }
            _ => return None,
        }
    }
}

/// Steps speculative spine arguments left-to-right from the shared head's type.
/// Because every preceding pair `(a_i, b_i)` is already proved equal before
/// checking `(a_{i+1}, b_{i+1})`, dependent domains are guaranteed to match.
fn advance_speculative_spine(
    arena: &mut TermArena,
    context: &mut Context,
    fallback: Query,
    mut head_type: TermHandle,
    mut remaining: Vec<Terms>,
    budget: &mut Budget,
    caller_retained: &impl Fn(u32) -> bool,
) -> Result<Step, CoreError> {
    while let Some(arg) = remaining.pop() {
        let pi_type = head(
            arena,
            context,
            head_type,
            budget,
            fallback.retained,
            caller_retained,
        )?;
        let KernelTerm::Pi { domain, codomain } = arena.node(pi_type) else {
            return normalize_and_enter(arena, context, fallback, budget, caller_retained);
        };
        if arg.left == arg.right || arena.structurally_equal_dag(arg.left, arg.right) {
            head_type = substitute(arena, codomain.handle(), arg.left);
            continue;
        }
        return Ok(compare(
            arg.at(domain.handle(), fallback.retained),
            Some(Work::SpeculativeSpineArg(SpeculativeSpineArgWork {
                fallback,
                codomain: codomain.handle(),
                substitution: arg.left,
                remaining,
            })),
        ));
    }
    Ok(Step::Complete(true))
}

fn normalize_and_enter(
    arena: &mut TermArena,
    context: &mut Context,
    query: Query,
    budget: &mut Budget,
    caller_retained: &impl Fn(u32) -> bool,
) -> Result<Step, CoreError> {
    let left = head(
        arena,
        context,
        query.terms.left,
        budget,
        query.retained,
        caller_retained,
    )?;
    let right = head(
        arena,
        context,
        query.terms.right,
        budget,
        query.retained,
        caller_retained,
    )?;
    if arena.structurally_equal_dag(left, right) {
        Ok(Step::Complete(true))
    } else {
        enter_heads(
            arena,
            context,
            Query {
                terms: Terms { left, right },
                ..query
            },
            budget,
            caller_retained,
        )
    }
}

fn type_comparison(types: Terms, tail: TypeTail, retained: Retention) -> Step {
    infer(
        types.left,
        Work::TypeSort {
            types,
            tail,
            retained,
        },
    )
}

fn motives(motives: Terms, tail: Elimination, retained: Retention) -> Step {
    infer(
        motives.left,
        Work::MotiveType(MotiveTypeWork {
            motives,
            tail,
            retained,
        }),
    )
}

fn enter_heads(
    arena: &mut TermArena,
    context: &mut Context,
    query: Query,
    budget: &mut Budget,
    caller_retained: &impl Fn(u32) -> bool,
) -> Result<Step, CoreError> {
    let Query {
        terms: Terms { left, right },
        shared_type,
        retained,
    } = query;
    if left == right {
        return Ok(Step::Complete(true));
    }
    Ok(match (arena.node(left), arena.node(right)) {
        (KernelTerm::Sort(left), KernelTerm::Sort(right)) => {
            let columns = arena.columns();
            Step::Complete(
                left.is_strict() == right.is_strict()
                    && columns.with_level(left, |left| {
                        columns.with_level(right, |right| levels_equal(left, right))
                    }),
            )
        }
        (KernelTerm::Two, KernelTerm::Two)
        | (KernelTerm::TwoZero, KernelTerm::TwoZero)
        | (KernelTerm::TwoOne, KernelTerm::TwoOne)
        | (KernelTerm::Empty, KernelTerm::Empty) => Step::Complete(true),
        (KernelTerm::Variable(left), KernelTerm::Variable(right)) => Step::Complete(left == right),
        (
            KernelTerm::Constant {
                declaration: left,
                levels_start: left_start,
                levels_len: left_len,
            },
            KernelTerm::Constant {
                declaration: right,
                levels_start: right_start,
                levels_len: right_len,
            },
        ) => Step::Complete(
            left == right
                && left_len == right_len
                && arena
                    .constant_levels(left_start, left_len)
                    .iter()
                    .zip(arena.constant_levels(right_start, right_len))
                    .all(|(left, right)| levels_equal(left, right)),
        ),
        (
            KernelTerm::Pi {
                domain: ld,
                codomain: lc,
            },
            KernelTerm::Pi {
                domain: rd,
                codomain: rc,
            },
        )
        | (
            KernelTerm::Sigma {
                domain: ld,
                codomain: lc,
            },
            KernelTerm::Sigma {
                domain: rd,
                codomain: rc,
            },
        ) => type_comparison(
            terms(ld.handle(), rd.handle()),
            TypeTail::Binders {
                domain: ld.handle(),
                codomains: terms(lc.handle(), rc.handle()),
            },
            retained,
        ),
        (KernelTerm::Lambda { body: lb, .. }, KernelTerm::Lambda { body: rb, .. }) => {
            let ty = head(
                arena,
                context,
                shared_type,
                budget,
                retained,
                caller_retained,
            )?;
            if let KernelTerm::Pi { domain, codomain } = arena.node(ty) {
                context.bindings.push(domain.handle());
                compare(
                    terms(lb.handle(), rb.handle()).at(codomain.handle(), retained),
                    None,
                )
            } else {
                Step::Complete(false)
            }
        }
        (
            KernelTerm::Pair {
                first: lf,
                second: ls,
            },
            KernelTerm::Pair {
                first: rf,
                second: rs,
            },
        ) => {
            let ty = head(
                arena,
                context,
                shared_type,
                budget,
                retained,
                caller_retained,
            )?;
            if let KernelTerm::Sigma { domain, codomain } = arena.node(ty) {
                compare(
                    terms(lf.handle(), rf.handle()).at(domain.handle(), retained),
                    Some(Work::PairFirst(PairFirstWork {
                        left: Second::Stored(ls.handle()),
                        right: Second::Stored(rs.handle()),
                        codomain: codomain.handle(),
                        substitution: lf.handle(),
                        retained,
                    })),
                )
            } else {
                Step::Complete(false)
            }
        }
        (
            KernelTerm::Apply {
                function: lf,
                argument: la,
            },
            KernelTerm::Apply {
                function: rf,
                argument: ra,
            },
        ) => infer(
            lf.handle(),
            Work::FunctionType {
                functions: terms(lf.handle(), rf.handle()),
                arguments: terms(la.handle(), ra.handle()),
                retained,
            },
        ),
        (KernelTerm::Fst { pair: left }, KernelTerm::Fst { pair: right })
        | (KernelTerm::Snd { pair: left }, KernelTerm::Snd { pair: right }) => infer(
            left.handle(),
            Work::ProjectionType {
                pairs: Terms {
                    left: left.handle(),
                    right: right.handle(),
                },
                retained,
            },
        ),
        (
            KernelTerm::CaseTwo {
                motive: left_motive,
                zero_branch: left_zero,
                one_branch: left_one,
                scrutinee: left_scrutinee,
            },
            KernelTerm::CaseTwo {
                motive: right_motive,
                zero_branch: right_zero,
                one_branch: right_one,
                scrutinee: right_scrutinee,
            },
        ) => motives(
            terms(left_motive.handle(), right_motive.handle()),
            Elimination::Two {
                motive: left_motive.handle(),
                zero: terms(left_zero.handle(), right_zero.handle()),
                one: terms(left_one.handle(), right_one.handle()),
                scrutinees: terms(left_scrutinee.handle(), right_scrutinee.handle()),
            },
            retained,
        ),
        (
            KernelTerm::Id {
                ty: lt,
                left: ll,
                right: lr,
            },
            KernelTerm::Id {
                ty: rt,
                left: rl,
                right: rr,
            },
        ) => type_comparison(
            terms(lt.handle(), rt.handle()),
            TypeTail::Identity {
                carrier: lt.handle(),
                left: terms(ll.handle(), rl.handle()),
                right: terms(lr.handle(), rr.handle()),
            },
            retained,
        ),
        (KernelTerm::Refl { value: lv, .. }, KernelTerm::Refl { value: rv, .. }) => {
            let ty = head(
                arena,
                context,
                shared_type,
                budget,
                retained,
                caller_retained,
            )?;
            if let KernelTerm::Id { ty, .. } = arena.node(ty) {
                compare(
                    terms(lv.handle(), rv.handle()).at(ty.handle(), retained),
                    None,
                )
            } else {
                Step::Complete(false)
            }
        }
        (
            KernelTerm::IdEliminate {
                motive: lm,
                refl_case: lb,
                target: le,
                proof: lp,
            },
            KernelTerm::IdEliminate {
                motive: rm,
                refl_case: rb,
                target: re,
                proof: rp,
            },
        ) => infer(
            lp.handle(),
            Work::IdentityLeftProofType(IdentityLeftProofTypeWork {
                motives: terms(lm.handle(), rm.handle()),
                bases: terms(lb.handle(), rb.handle()),
                endpoints: terms(le.handle(), re.handle()),
                proofs: terms(lp.handle(), rp.handle()),
                retained,
            }),
        ),
        (KernelTerm::Squash { ty: left }, KernelTerm::Squash { ty: right })
        | (KernelTerm::Box { ty: left }, KernelTerm::Box { ty: right }) => type_comparison(
            Terms {
                left: left.handle(),
                right: right.handle(),
            },
            TypeTail::Return,
            retained,
        ),
        (KernelTerm::SquashIntro { value: lv, .. }, KernelTerm::SquashIntro { value: rv, .. }) => {
            let ty = head(
                arena,
                context,
                shared_type,
                budget,
                retained,
                caller_retained,
            )?;
            if let KernelTerm::Squash { ty } = arena.node(ty) {
                compare(
                    terms(lv.handle(), rv.handle()).at(ty.handle(), retained),
                    None,
                )
            } else {
                Step::Complete(false)
            }
        }
        (KernelTerm::BoxIntro { value: lv, .. }, KernelTerm::BoxIntro { value: rv, .. }) => {
            let ty = head(
                arena,
                context,
                shared_type,
                budget,
                retained,
                caller_retained,
            )?;
            if let KernelTerm::Box { ty } = arena.node(ty) {
                compare(
                    terms(lv.handle(), rv.handle()).at(ty.handle(), retained),
                    None,
                )
            } else {
                Step::Complete(false)
            }
        }
        (
            KernelTerm::EmptyEliminate {
                motive: lt,
                proof: ls,
            },
            KernelTerm::EmptyEliminate {
                motive: rt,
                proof: rs,
            },
        ) => type_comparison(
            terms(lt.handle(), rt.handle()),
            TypeTail::Empty {
                scrutinees: terms(ls.handle(), rs.handle()),
            },
            retained,
        ),
        (
            KernelTerm::SquashEliminate {
                motive: lp,
                value_case: lf,
                proof: ls,
            },
            KernelTerm::SquashEliminate {
                motive: rp,
                value_case: rf,
                proof: rs,
            },
        ) => type_comparison(
            terms(lp.handle(), rp.handle()),
            TypeTail::Squash {
                proposition: lp.handle(),
                functions: terms(lf.handle(), rf.handle()),
                scrutinees: terms(ls.handle(), rs.handle()),
            },
            retained,
        ),
        (
            KernelTerm::BoxEliminate {
                motive: lm,
                value_case: lb,
                proof: ls,
            },
            KernelTerm::BoxEliminate {
                motive: rm,
                value_case: rb,
                proof: rs,
            },
        ) => infer(
            ls.handle(),
            Work::BoxLeftScrutineeType(BoxLeftScrutineeTypeWork {
                motives: terms(lm.handle(), rm.handle()),
                bodies: terms(lb.handle(), rb.handle()),
                scrutinees: terms(ls.handle(), rs.handle()),
                retained,
            }),
        ),
        (KernelTerm::Pair { first, second }, _) => {
            let ty = head(
                arena,
                context,
                shared_type,
                budget,
                retained,
                caller_retained,
            )?;
            if let KernelTerm::Sigma { domain, codomain } = arena.node(ty) {
                let other_first = arena.insert(Term::Fst { pair: right });
                compare(
                    terms(first.handle(), other_first).at(domain.handle(), retained),
                    Some(Work::PairFirst(PairFirstWork {
                        left: Second::Stored(second.handle()),
                        right: Second::Project(right),
                        codomain: codomain.handle(),
                        substitution: other_first,
                        retained,
                    })),
                )
            } else {
                Step::Complete(false)
            }
        }
        (_, KernelTerm::Pair { first, second }) => {
            let ty = head(
                arena,
                context,
                shared_type,
                budget,
                retained,
                caller_retained,
            )?;
            if let KernelTerm::Sigma { domain, codomain } = arena.node(ty) {
                let other_first = arena.insert(Term::Fst { pair: left });
                compare(
                    terms(other_first, first.handle()).at(domain.handle(), retained),
                    Some(Work::PairFirst(PairFirstWork {
                        left: Second::Project(left),
                        right: Second::Stored(second.handle()),
                        codomain: codomain.handle(),
                        substitution: other_first,
                        retained,
                    })),
                )
            } else {
                Step::Complete(false)
            }
        }
        (KernelTerm::Lambda { body, .. }, _) => {
            let ty = head(
                arena,
                context,
                shared_type,
                budget,
                retained,
                caller_retained,
            )?;
            if let KernelTerm::Pi { domain, codomain } = arena.node(ty) {
                context.bindings.push(domain.handle());
                let lifted = shift(arena, right, 0, 1);
                let fresh = arena.insert(Term::Variable(0));
                let applied = arena.insert(Term::Apply {
                    function: lifted,
                    argument: fresh,
                });
                compare(
                    terms(body.handle(), applied).at(codomain.handle(), retained),
                    None,
                )
            } else {
                Step::Complete(false)
            }
        }
        (_, KernelTerm::Lambda { body, .. }) => {
            let ty = head(
                arena,
                context,
                shared_type,
                budget,
                retained,
                caller_retained,
            )?;
            if let KernelTerm::Pi { domain, codomain } = arena.node(ty) {
                context.bindings.push(domain.handle());
                let lifted = shift(arena, left, 0, 1);
                let fresh = arena.insert(Term::Variable(0));
                let applied = arena.insert(Term::Apply {
                    function: lifted,
                    argument: fresh,
                });
                compare(
                    terms(body.handle(), applied).at(codomain.handle(), retained),
                    None,
                )
            } else {
                Step::Complete(false)
            }
        }
        _ => Step::Complete(false),
    })
}

impl Work {
    pub(super) fn start_non_strict(
        arena: &mut TermArena,
        context: &mut Context,
        query: Query,
        budget: &mut Budget,
        caller_retained: &impl Fn(u32) -> bool,
    ) -> Result<Step, CoreError> {
        if arena.structurally_equal_dag(query.terms.left, query.terms.right) {
            return Ok(Step::Complete(true));
        }
        // First reduce head beta/iota/projection redexes without
        // unfolding definitions. That closes congruence redexes
        // such as `(λx. int_mul a x) b == int_mul a b` in one step
        // and avoids paying those reductions twice if full WHNF is
        // needed later.
        let left = weak_head_normalize_retaining(
            arena,
            context.signature(),
            query.terms.left,
            budget,
            &retain_all,
        )?;
        let right = weak_head_normalize_retaining(
            arena,
            context.signature(),
            query.terms.right,
            budget,
            &retain_all,
        )?;
        let reduced = Query {
            terms: Terms { left, right },
            ..query
        };
        if arena.structurally_equal_dag(left, right)
            || try_delta_congruent(
                arena,
                context.signature(),
                left,
                right,
                budget,
                query.retained,
                caller_retained,
            )?
        {
            Ok(Step::Complete(true))
        } else if let Some((spine_head, remaining)) = shared_unfoldable_spine(
            arena,
            context.signature(),
            left,
            right,
            query.retained,
            caller_retained,
        ) {
            Ok(infer(
                spine_head,
                Self::SpeculativeSpineType(SpeculativeSpineTypeWork {
                    fallback: reduced,
                    remaining,
                }),
            ))
        } else {
            normalize_and_enter(arena, context, reduced, budget, caller_retained)
        }
    }

    pub(super) fn resume(
        self,
        arena: &mut TermArena,
        context: &mut Context,
        value: JudgmentValue,
        budget: &mut Budget,
        caller_retained: &impl Fn(u32) -> bool,
    ) -> Result<Step, CoreError> {
        Ok(match self {
            Self::SharedSort(query) => {
                let inferred = value.require_inferred();
                if inferred_sort_is_strict(arena, context, query.shared_type, inferred, budget)? {
                    Step::Complete(true)
                } else {
                    return Self::start_non_strict(arena, context, query, budget, caller_retained);
                }
            }
            Self::SpeculativeSpineType(work) => {
                let SpeculativeSpineTypeWork {
                    fallback,
                    remaining,
                } = work;
                return advance_speculative_spine(
                    arena,
                    context,
                    fallback,
                    value.require_inferred(),
                    remaining,
                    budget,
                    caller_retained,
                );
            }
            Self::SpeculativeSpineArg(work) => {
                let SpeculativeSpineArgWork {
                    fallback,
                    codomain,
                    substitution,
                    remaining,
                } = work;
                if !value.require_converted() {
                    return normalize_and_enter(arena, context, fallback, budget, caller_retained);
                }
                if remaining.is_empty() {
                    Step::Complete(true)
                } else {
                    let next_type = substitute(arena, codomain, substitution);
                    return advance_speculative_spine(
                        arena,
                        context,
                        fallback,
                        next_type,
                        remaining,
                        budget,
                        caller_retained,
                    );
                }
            }
            Self::TypeSort {
                types,
                tail,
                retained,
            } => {
                let shared = inferred_sort_handle(
                    arena,
                    context,
                    types.left,
                    value.require_inferred(),
                    budget,
                )?;
                let next = if matches!(tail, TypeTail::Return) {
                    None
                } else {
                    Some(Self::TypesCompared { tail, retained })
                };
                compare(types.at(shared, retained), next)
            }
            Self::TypesCompared { tail, retained } => {
                if !value.require_converted() {
                    return Ok(Step::Complete(false));
                }
                match tail {
                    TypeTail::Return => Step::Complete(true),
                    TypeTail::Binders { domain, codomains } => {
                        context.bindings.push(domain);
                        infer(
                            codomains.left,
                            Self::BinderCodomainSort {
                                codomains,
                                retained,
                            },
                        )
                    }
                    TypeTail::Identity {
                        carrier,
                        left,
                        right,
                    } => compare(
                        left.at(carrier, retained),
                        Some(Self::ThenCompare(right.at(carrier, retained))),
                    ),
                    TypeTail::Empty { scrutinees } => {
                        let empty = arena.insert(Term::Empty);
                        compare(scrutinees.at(empty, retained), None)
                    }
                    TypeTail::Squash {
                        proposition,
                        functions,
                        scrutinees,
                    } => infer(
                        scrutinees.left,
                        Self::SquashType(SquashTypeWork {
                            proposition,
                            functions,
                            scrutinees,
                            retained,
                        }),
                    ),
                    TypeTail::IdentityElim {
                        motives,
                        bases,
                        endpoints,
                        proofs,
                        ty,
                        fixed,
                        proof_type,
                    } => compare(
                        fixed.at(ty, retained),
                        Some(Self::IdentityFixed(IdentityFixedWork {
                            motives,
                            bases,
                            endpoints,
                            proofs,
                            ty,
                            fixed: fixed.left,
                            proof_type,
                            retained,
                        })),
                    ),
                    TypeTail::BoxEliminate {
                        motives,
                        bodies,
                        scrutinees,
                        payload,
                        box_type,
                    } => compare(
                        scrutinees.at(box_type, retained),
                        Some(Self::BoxScrutinees(BoxScrutineesWork {
                            motives,
                            bodies,
                            payload,
                            retained,
                        })),
                    ),
                }
            }
            Self::BinderCodomainSort {
                codomains,
                retained,
            } => {
                let shared = inferred_sort_handle(
                    arena,
                    context,
                    codomains.left,
                    value.require_inferred(),
                    budget,
                )?;
                compare(codomains.at(shared, retained), None)
            }
            Self::ThenCompare(query) => {
                if value.require_converted() {
                    compare(query, None)
                } else {
                    Step::Complete(false)
                }
            }
            Self::PairFirst(work) => {
                let PairFirstWork {
                    left,
                    right,
                    codomain,
                    substitution,
                    retained,
                } = work;
                if !value.require_converted() {
                    return Ok(Step::Complete(false));
                }
                let left = left.resolve(arena);
                let right = right.resolve(arena);
                let second_type = substitute(arena, codomain, substitution);
                compare(Terms { left, right }.at(second_type, retained), None)
            }
            Self::FunctionType {
                functions,
                arguments,
                retained,
            } => {
                let function_type = value.require_inferred();
                let type_head = head(
                    arena,
                    context,
                    function_type,
                    budget,
                    retained,
                    caller_retained,
                )?;
                if let KernelTerm::Pi { domain, .. } = arena.node(type_head) {
                    if arguments.left == arguments.right {
                        compare(functions.at(function_type, retained), None)
                    } else if functions.left == functions.right {
                        compare(arguments.at(domain.handle(), retained), None)
                    } else {
                        // Compare functions first so arguments are compared at `domain`
                        // only after both function heads agree on their function type.
                        compare(
                            functions.at(function_type, retained),
                            Some(Self::ThenCompare(arguments.at(domain.handle(), retained))),
                        )
                    }
                } else {
                    Step::Complete(false)
                }
            }
            Self::ProjectionType { pairs, retained } => {
                let inferred = head(
                    arena,
                    context,
                    value.require_inferred(),
                    budget,
                    retained,
                    caller_retained,
                )?;
                if matches!(arena.node(inferred), KernelTerm::Sigma { .. }) {
                    compare(pairs.at(inferred, retained), None)
                } else {
                    Step::Complete(false)
                }
            }
            Self::MotiveType(work) => {
                let MotiveTypeWork {
                    motives,
                    tail,
                    retained,
                } = work;
                compare(
                    motives.at(value.require_inferred(), retained),
                    Some(Self::MotivesCompared(MotivesComparedWork {
                        tail,
                        retained,
                    })),
                )
            }
            Self::MotivesCompared(work) => {
                let MotivesComparedWork { tail, retained } = work;
                if !value.require_converted() {
                    return Ok(Step::Complete(false));
                }
                match tail {
                    Elimination::Two {
                        motive,
                        zero,
                        one,
                        scrutinees,
                    } => {
                        let two = arena.insert(Term::Two);
                        compare(
                            scrutinees.at(two, retained),
                            Some(Self::CaseScrutinees(CaseScrutineesWork {
                                motive,
                                zero,
                                one,
                                retained,
                            })),
                        )
                    }
                    Elimination::IdentityBases {
                        motive,
                        bases,
                        ty,
                        fixed,
                    } => {
                        let refl = arena.insert(Term::Refl { ty, value: fixed });
                        let fixed = arena.insert(Term::Apply {
                            function: motive,
                            argument: fixed,
                        });
                        let shared = arena.insert(Term::Apply {
                            function: fixed,
                            argument: refl,
                        });
                        compare(bases.at(shared, retained), None)
                    }
                    Elimination::BoxBodies {
                        motive,
                        bodies,
                        payload,
                    } => {
                        let shared = box_body_type(arena, payload, motive);
                        compare(bodies.at(shared, retained), None)
                    }
                }
            }
            Self::CaseScrutinees(work) => {
                let CaseScrutineesWork {
                    motive,
                    zero,
                    one,
                    retained,
                } = work;
                if !value.require_converted() {
                    return Ok(Step::Complete(false));
                }
                let constructor = arena.insert(Term::TwoZero);
                let shared = arena.insert(Term::Apply {
                    function: motive,
                    argument: constructor,
                });
                compare(
                    zero.at(shared, retained),
                    Some(Self::CaseZero(CaseZeroWork {
                        motive,
                        one,
                        retained,
                    })),
                )
            }
            Self::CaseZero(work) => {
                let CaseZeroWork {
                    motive,
                    one,
                    retained,
                } = work;
                if !value.require_converted() {
                    return Ok(Step::Complete(false));
                }
                let constructor = arena.insert(Term::TwoOne);
                let shared = arena.insert(Term::Apply {
                    function: motive,
                    argument: constructor,
                });
                compare(one.at(shared, retained), None)
            }
            Self::IdentityLeftProofType(work) => {
                let IdentityLeftProofTypeWork {
                    motives,
                    bases,
                    endpoints,
                    proofs,
                    retained,
                } = work;
                let proof_type = head(
                    arena,
                    context,
                    value.require_inferred(),
                    budget,
                    retained,
                    caller_retained,
                )?;
                if let KernelTerm::Id {
                    ty: left_ty,
                    left: left_fixed,
                    ..
                } = arena.node(proof_type)
                {
                    infer(
                        proofs.right,
                        Self::IdentityRightProofType(IdentityRightProofTypeWork {
                            motives,
                            bases,
                            endpoints,
                            proofs,
                            left_ty: left_ty.handle(),
                            left_fixed: left_fixed.handle(),
                            proof_type,
                            retained,
                        }),
                    )
                } else {
                    Step::Complete(false)
                }
            }
            Self::IdentityRightProofType(work) => {
                let IdentityRightProofTypeWork {
                    motives,
                    bases,
                    endpoints,
                    proofs,
                    left_ty,
                    left_fixed,
                    proof_type,
                    retained,
                } = work;
                let right_proof_type = head(
                    arena,
                    context,
                    value.require_inferred(),
                    budget,
                    retained,
                    caller_retained,
                )?;
                if let KernelTerm::Id {
                    ty: right_ty,
                    left: right_fixed,
                    ..
                } = arena.node(right_proof_type)
                {
                    type_comparison(
                        terms(left_ty, right_ty.handle()),
                        TypeTail::IdentityElim {
                            motives,
                            bases,
                            endpoints,
                            proofs,
                            ty: left_ty,
                            fixed: terms(left_fixed, right_fixed.handle()),
                            proof_type,
                        },
                        retained,
                    )
                } else {
                    Step::Complete(false)
                }
            }
            Self::IdentityFixed(work) => {
                let IdentityFixedWork {
                    motives,
                    bases,
                    endpoints,
                    proofs,
                    ty,
                    fixed,
                    proof_type,
                    retained,
                } = work;
                if !value.require_converted() {
                    return Ok(Step::Complete(false));
                }
                compare(
                    endpoints.at(ty, retained),
                    Some(Self::IdentityEndpoints(IdentityEndpointsWork {
                        motives,
                        bases,
                        proofs,
                        ty,
                        fixed,
                        proof_type,
                        retained,
                    })),
                )
            }
            Self::IdentityEndpoints(work) => {
                let IdentityEndpointsWork {
                    motives,
                    bases,
                    proofs,
                    ty,
                    fixed,
                    proof_type,
                    retained,
                } = work;
                if !value.require_converted() {
                    return Ok(Step::Complete(false));
                }
                compare(
                    proofs.at(proof_type, retained),
                    Some(Self::IdentityProofs(IdentityProofsWork {
                        motives,
                        bases,
                        ty,
                        fixed,
                        retained,
                    })),
                )
            }
            Self::IdentityProofs(work) => {
                let IdentityProofsWork {
                    motives: motive_terms,
                    bases,
                    ty,
                    fixed,
                    retained,
                } = work;
                if !value.require_converted() {
                    return Ok(Step::Complete(false));
                }
                motives(
                    motive_terms,
                    Elimination::IdentityBases {
                        motive: motive_terms.left,
                        bases,
                        ty,
                        fixed,
                    },
                    retained,
                )
            }
            Self::SquashType(work) => {
                let SquashTypeWork {
                    proposition,
                    functions,
                    scrutinees,
                    retained,
                } = work;
                let inferred = head(
                    arena,
                    context,
                    value.require_inferred(),
                    budget,
                    retained,
                    caller_retained,
                )?;
                if let KernelTerm::Squash { ty: carrier } = arena.node(inferred) {
                    compare(
                        scrutinees.at(inferred, retained),
                        Some(Self::SquashScrutinees(SquashScrutineesWork {
                            proposition,
                            functions,
                            carrier: carrier.handle(),
                            retained,
                        })),
                    )
                } else {
                    Step::Complete(false)
                }
            }
            Self::SquashScrutinees(work) => {
                let SquashScrutineesWork {
                    proposition,
                    functions,
                    carrier,
                    retained,
                } = work;
                if !value.require_converted() {
                    return Ok(Step::Complete(false));
                }
                let codomain = shift(arena, proposition, 0, 1);
                let shared = arena.insert(Term::Pi {
                    domain: carrier,
                    codomain,
                });
                compare(functions.at(shared, retained), None)
            }
            Self::BoxLeftScrutineeType(work) => {
                let BoxLeftScrutineeTypeWork {
                    motives,
                    bodies,
                    scrutinees,
                    retained,
                } = work;
                let box_type = head(
                    arena,
                    context,
                    value.require_inferred(),
                    budget,
                    retained,
                    caller_retained,
                )?;
                if let KernelTerm::Box { ty: left_payload } = arena.node(box_type) {
                    infer(
                        scrutinees.right,
                        Self::BoxRightScrutineeType(BoxRightScrutineeTypeWork {
                            motives,
                            bodies,
                            scrutinees,
                            left_payload: left_payload.handle(),
                            box_type,
                            retained,
                        }),
                    )
                } else {
                    Step::Complete(false)
                }
            }
            Self::BoxRightScrutineeType(work) => {
                let BoxRightScrutineeTypeWork {
                    motives,
                    bodies,
                    scrutinees,
                    left_payload,
                    box_type,
                    retained,
                } = work;
                let right_box_type = head(
                    arena,
                    context,
                    value.require_inferred(),
                    budget,
                    retained,
                    caller_retained,
                )?;
                if let KernelTerm::Box { ty: right_payload } = arena.node(right_box_type) {
                    type_comparison(
                        terms(left_payload, right_payload.handle()),
                        TypeTail::BoxEliminate {
                            motives,
                            bodies,
                            scrutinees,
                            payload: left_payload,
                            box_type,
                        },
                        retained,
                    )
                } else {
                    Step::Complete(false)
                }
            }
            Self::BoxScrutinees(work) => {
                let BoxScrutineesWork {
                    motives: motive_terms,
                    bodies,
                    payload,
                    retained,
                } = work;
                if !value.require_converted() {
                    return Ok(Step::Complete(false));
                }
                motives(
                    motive_terms,
                    Elimination::BoxBodies {
                        motive: motive_terms.left,
                        bodies,
                        payload,
                    },
                    retained,
                )
            }
        })
    }
}

#[test]
fn pure_spine_requires_the_actual_body_and_both_steps() {
    use crate::Declaration;
    let mut arena = TermArena::new();
    let mut signature = Signature::new();
    let domain = arena.insert_two();
    let function_type = arena.insert_pi(domain, domain);
    signature.push(Declaration::assumption(0, function_type));
    signature.push(Declaration::assumption(0, function_type));
    let head = arena.insert_constant(0);
    let forged_head = arena.insert_constant(1);
    let variable = arena.insert_variable(0);
    let inner = arena.insert_apply(head, variable);
    let body = arena.insert_lambda(domain, inner);
    signature.push(Declaration::definition(0, function_type, body));
    let combinator = arena.insert_constant(2);
    let argument = arena.insert_two_zero();
    let application = arena.insert_apply(combinator, argument);
    let expected = arena.insert_apply(head, argument);
    let forged = arena.insert_apply(forged_head, argument);
    let mut compare_spines = |left, right, budget: &mut Budget, retain: bool| {
        try_delta_congruent(
            &mut arena,
            &signature,
            left,
            right,
            budget,
            Retention::Caller,
            &|index| retain && index == 2,
        )
    };
    assert_eq!(
        compare_spines(application, expected, &mut Budget::new(1), false),
        Err(CoreError::StepCeiling)
    );
    let mut budget = Budget::new(2);
    assert_eq!(
        compare_spines(expected, application, &mut budget, false),
        Ok(true)
    );
    assert_eq!(budget.remaining(), 0);
    assert_eq!(
        compare_spines(application, forged, &mut Budget::new(2), false),
        Ok(false)
    );
    assert_eq!(
        compare_spines(application, expected, &mut Budget::new(0), true),
        Ok(false)
    );
}
