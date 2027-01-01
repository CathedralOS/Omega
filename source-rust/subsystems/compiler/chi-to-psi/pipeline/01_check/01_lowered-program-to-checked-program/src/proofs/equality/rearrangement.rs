// Canonicalizes terms and matches sub-chains under licensed associativity,
// commutativity, and distributivity laws while recording every rewrite as
// kernel `IdEliminate` evidence.

use super::*;

/// Binary operation with proved associativity/commutativity laws used for automatic
/// operand rearrangement. Using a law records it in the proof evidence.
#[derive(Clone, Copy)]
pub(crate) struct License {
    pub operation: TermHandle,
    pub carrier: TermHandle,
    /// `op(op(x, y), z) = op(x, op(y, z))`, or reversed when the flag is false.
    pub associates: Option<(TermHandle, bool)>,
    /// `op(x, y) = op(y, x)`.
    pub commutes: Option<TermHandle>,
}

/// Proved distributivity law between two binary operations. Using it records it in the proof.
#[derive(Clone, Copy)]
pub(crate) struct Distribution {
    /// Outer operation to expand (e.g., multiplication in a semiring).
    pub outer: TermHandle,
    /// Inner operation distributed over (e.g., addition in a semiring).
    pub inner: TermHandle,
    pub carrier: TermHandle,
    pub law: TermHandle,
    /// `outer(x, inner(y, z)) = inner(outer(x, y), outer(x, z))` if true; right-hand form if false.
    pub from_left: bool,
    /// True when the law puts the product on the left side.
    pub product_first: bool,
}

/// Associativity, commutativity, and distributivity laws a proof can apply automatically.
#[derive(Clone, Copy)]
pub(crate) struct Licenses<'l> {
    pub operations: &'l [License],
    pub distributions: &'l [Distribution],
    pub index_expansion_terms: usize,
}

impl Default for Licenses<'_> {
    fn default() -> Self {
        Self {
            operations: &[],
            distributions: &[],
            index_expansion_terms: MAX_SUMMANDS,
        }
    }
}

/// Maximum summands a single product expansion may produce (`wiki/spec/proofs/contracts.md`,
/// "Proved index compatibility"). Exceeding this stops with [`SearchError::Budget`].
pub(crate) const MAX_SUMMANDS: usize = 64;

/// One rewrite rule applied at the subterm located by `slots`.
pub(super) struct Step {
    pub(super) slots: Vec<usize>,
    pub(super) rule: Equality,
}

/// Splits a binary application into `(operation, first, second)`.
pub(super) fn binary(
    arena: &TermArena,
    term: TermHandle,
) -> Option<(TermHandle, TermHandle, TermHandle)> {
    let Term::Apply {
        function,
        argument: second,
    } = arena.get(term)
    else {
        return None;
    };
    let Term::Apply {
        function: operation,
        argument: first,
    } = arena.get(function)
    else {
        return None;
    };
    Some((operation, first, second))
}

/// Returns `(first, second)` if `term` applies `operation`.
pub(super) fn operands_of(
    arena: &TermArena,
    operation: TermHandle,
    term: TermHandle,
) -> Option<(TermHandle, TermHandle)> {
    binary(arena, term)
        .filter(|&(head, ..)| arena.structurally_equal(head, operation))
        .map(|(_, first, second)| (first, second))
}

/// Which operands of a product licensed laws can expand.
#[derive(Clone, Copy)]
pub(super) enum Expands {
    /// Right operand only (left distributivity).
    Right,
    /// Left operand only (right distributivity).
    Left,
    /// Both operands (both laws, or one law plus commutativity).
    Both,
}

/// Counts how many summands `term` expands to under `law` without building the expansion.
pub(super) fn summands(
    arena: &TermArena,
    law: &Distribution,
    expands: Expands,
    term: TermHandle,
) -> Option<usize> {
    let count = |term| summands(arena, law, expands, term);
    if let Some((first, second)) = operands_of(arena, law.inner, term) {
        return count(first)?.checked_add(count(second)?);
    }
    if let Some((first, second)) = operands_of(arena, law.outer, term) {
        return match expands {
            Expands::Right => count(second),
            Expands::Left => count(first),
            Expands::Both => count(first)?.checked_mul(count(second)?),
        };
    }
    Some(1)
}

/// Returns true if `operation` appears anywhere in `term`.
pub(super) fn mentions(arena: &TermArena, operation: TermHandle, term: TermHandle) -> bool {
    arena.structurally_equal(term, operation)
        || arena
            .get(term)
            .children()
            .any(|child| mentions(arena, operation, child))
}

/// Instantiates `law` at `(first, second, third)`, oriented from product to sum.
pub(super) fn distributivity(
    arena: &mut TermArena,
    law: &Distribution,
    first: TermHandle,
    second: TermHandle,
    third: TermHandle,
) -> Equality {
    let (product, sum) = if law.from_left {
        let inner = arena.apply_binary(law.inner, second, third);
        let left = arena.apply_binary(law.outer, first, second);
        let right = arena.apply_binary(law.outer, first, third);
        (
            arena.apply_binary(law.outer, first, inner),
            arena.apply_binary(law.inner, left, right),
        )
    } else {
        let inner = arena.apply_binary(law.inner, first, second);
        let left = arena.apply_binary(law.outer, first, third);
        let right = arena.apply_binary(law.outer, second, third);
        (
            arena.apply_binary(law.outer, inner, third),
            arena.apply_binary(law.inner, left, right),
        )
    };
    let proof = arena.apply_arguments(law.law, &[first, second, third]);
    if law.product_first {
        Equality {
            carrier: law.carrier,
            from: product,
            to: sum,
            proof,
        }
    } else {
        Equality {
            carrier: law.carrier,
            from: sum,
            to: product,
            proof,
        }
        .reversed(arena)
    }
}

/// Returns rewrite steps to expand one product at `term` using a distributivity law
/// (commuting first if needed), checking the expansion budget before building terms.
pub(super) fn next_expansion(
    arena: &mut TermArena,
    licenses: &[License],
    distributions: &[Distribution],
    index_expansion_terms: usize,
    term: TermHandle,
    slots: &[usize],
) -> Result<Option<Vec<Step>>, SearchError> {
    let Some((operation, first, second)) = binary(arena, term) else {
        return Ok(None);
    };
    for law in distributions {
        if !arena.structurally_equal(law.outer, operation) {
            continue;
        }
        let (stated, other) = if law.from_left {
            (second, first)
        } else {
            (first, second)
        };
        let commutes = licenses
            .iter()
            .find(|license| arena.structurally_equal(license.operation, operation))
            .and_then(|license| license.commutes.map(|_| *license));
        let swap = if operands_of(arena, law.inner, stated).is_some() {
            None
        } else if operands_of(arena, law.inner, other).is_some()
            && let Some(license) = &commutes
            && let Some(swap) = commutativity(arena, license, first, second)
        {
            Some(swap)
        } else {
            continue;
        };
        let mirrored = distributions.iter().any(|other| {
            other.from_left != law.from_left
                && arena.structurally_equal(other.outer, law.outer)
                && arena.structurally_equal(other.inner, law.inner)
        });
        let expands = match (commutes.is_some() || mirrored, law.from_left) {
            (true, _) => Expands::Both,
            (false, true) => Expands::Right,
            (false, false) => Expands::Left,
        };
        let count = summands(arena, law, expands, term);
        if !count.is_some_and(|count| count <= index_expansion_terms) {
            return Err(SearchError::Budget(BudgetLimit::IndexExpansionTerms {
                limit: index_expansion_terms,
                summands: count,
            }));
        }
        let (first, second) = if swap.is_some() {
            (second, first)
        } else {
            (first, second)
        };
        let rule = if law.from_left {
            let (inner_left, inner_right) =
                operands_of(arena, law.inner, second).ok_or(SearchError::NoProof)?;
            distributivity(arena, law, first, inner_left, inner_right)
        } else {
            let (inner_left, inner_right) =
                operands_of(arena, law.inner, first).ok_or(SearchError::NoProof)?;
            distributivity(arena, law, inner_left, inner_right, second)
        };
        let mut steps = Vec::with_capacity(2);
        if let Some(rule) = swap {
            steps.push(Step {
                slots: slots.to_vec(),
                rule,
            });
        }
        steps.push(Step {
            slots: slots.to_vec(),
            rule,
        });
        return Ok(Some(steps));
    }
    Ok(None)
}

pub(super) fn licensed<'l>(
    arena: &TermArena,
    licenses: &'l [License],
    term: TermHandle,
) -> Option<(&'l License, TermHandle, TermHandle)> {
    let (operation, first, second) = binary(arena, term)?;
    licenses
        .iter()
        .find(|license| arena.structurally_equal(license.operation, operation))
        .map(|license| (license, first, second))
}

/// Structural total order on terms, independent of arena indices.
pub(super) fn order(arena: &TermArena, left: TermHandle, right: TermHandle) -> std::cmp::Ordering {
    use std::cmp::Ordering;
    if left == right {
        return Ordering::Equal;
    }
    let rank = |term: &Term| match term {
        Term::Variable(_) => 0u8,
        Term::Constant { .. } => 1,
        Term::Apply { .. } => 2,
        Term::Lambda { .. } => 4,
        Term::Pi { .. } => 5,
        Term::Pair { .. } => 7,
        Term::Fst { .. } => 8,
        Term::Snd { .. } => 9,
        Term::Sigma { .. } => 10,
        Term::Id { .. } => 11,
        Term::Refl { .. } => 12,
        Term::IdEliminate { .. } => 13,
        Term::Two => 15,
        Term::TwoZero => 16,
        Term::TwoOne => 17,
        Term::CaseTwo { .. } => 18,
        Term::Sort(_) => 19,
        Term::Dummy
        | Term::Empty
        | Term::EmptyEliminate { .. }
        | Term::Squash { .. }
        | Term::SquashIntro { .. }
        | Term::SquashEliminate { .. }
        | Term::Box { .. }
        | Term::BoxIntro { .. }
        | Term::BoxEliminate { .. } => 20,
    };
    let (left_term, right_term) = (arena.get(left), arena.get(right));
    let by_shape =
        rank(&left_term)
            .cmp(&rank(&right_term))
            .then_with(|| match (&left_term, &right_term) {
                (Term::Variable(left_index), Term::Variable(right_index)) => {
                    left_index.cmp(right_index)
                }
                (
                    Term::Constant {
                        declaration: left_decl,
                        ..
                    },
                    Term::Constant {
                        declaration: right_decl,
                        ..
                    },
                ) => left_decl.cmp(right_decl),
                _ => Ordering::Equal,
            });
    if by_shape != Ordering::Equal {
        return by_shape;
    }
    let mut pairs = left_term.children().zip(right_term.children());
    let by_children = pairs
        .by_ref()
        .map(|(left_child, right_child)| order(arena, left_child, right_child))
        .find(|ordering| *ordering != Ordering::Equal)
        .unwrap_or(Ordering::Equal);
    by_children.then_with(|| {
        left_term
            .children()
            .count()
            .cmp(&right_term.children().count())
    })
}

pub(super) fn associativity(
    arena: &mut TermArena,
    license: &License,
    first: TermHandle,
    second: TermHandle,
    third: TermHandle,
) -> Option<Equality> {
    let (law, left_nested_first) = license.associates?;
    let inner = arena.apply_binary(license.operation, first, second);
    let left_nested = arena.apply_binary(license.operation, inner, third);
    let inner = arena.apply_binary(license.operation, second, third);
    let right_nested = arena.apply_binary(license.operation, first, inner);
    let proof = arena.apply_arguments(law, &[first, second, third]);
    let stated = Equality {
        carrier: license.carrier,
        from: if left_nested_first {
            left_nested
        } else {
            right_nested
        },
        to: if left_nested_first {
            right_nested
        } else {
            left_nested
        },
        proof,
    };
    Some(if left_nested_first {
        stated
    } else {
        stated.reversed(arena)
    })
}

pub(super) fn commutativity(
    arena: &mut TermArena,
    license: &License,
    first: TermHandle,
    second: TermHandle,
) -> Option<Equality> {
    let law = license.commutes?;
    Some(Equality {
        carrier: license.carrier,
        from: arena.apply_binary(license.operation, first, second),
        to: arena.apply_binary(license.operation, second, first),
        proof: arena.apply_arguments(law, &[first, second]),
    })
}

/// Finds the next rewrite toward canonical form: expand products via `distributions`,
/// right-associate chains, and sort commutative operands by `order`. Returns `None`
/// when canonical.
pub(super) fn next_rearrangement(
    arena: &mut TermArena,
    licenses: &[License],
    distributions: &[Distribution],
    index_expansion_terms: usize,
    term: TermHandle,
    slots: &mut Vec<usize>,
) -> Result<Option<Vec<Step>>, SearchError> {
    use std::cmp::Ordering::Greater;
    if let Some(steps) = next_expansion(
        arena,
        licenses,
        distributions,
        index_expansion_terms,
        term,
        slots,
    )? {
        return Ok(Some(steps));
    }
    if let Some((license, first, second)) = licensed(arena, licenses, term) {
        let license = *license;
        // Regroup op(op(x, y), z) -> op(x, op(y, z)).
        if let Some((inner, inner_left, inner_right)) = licensed(arena, licenses, first)
            && arena.structurally_equal(inner.operation, license.operation)
            && let Some(rule) = associativity(arena, &license, inner_left, inner_right, second)
        {
            return Ok(Some(vec![Step {
                slots: slots.clone(),
                rule,
            }]));
        }
        if license.commutes.is_some() {
            let tail = licensed(arena, licenses, second)
                .filter(|(inner, ..)| arena.structurally_equal(inner.operation, license.operation))
                .map(|(_, next, rest)| (next, rest));
            match tail {
                // For op(x, op(y, rest)) with x > y: left-associate, swap (x, y), right-associate.
                Some((next, rest)) => {
                    if order(arena, first, next) == Greater
                        && let Some(regroup) = associativity(arena, &license, first, next, rest)
                        && let Some(swap) = commutativity(arena, &license, first, next)
                        && let Some(back) = associativity(arena, &license, next, first, rest)
                    {
                        let mut pair = slots.clone();
                        pair.extend([0, 1]);
                        return Ok(Some(vec![
                            Step {
                                slots: slots.clone(),
                                rule: regroup.reversed(arena),
                            },
                            Step {
                                slots: pair,
                                rule: swap,
                            },
                            Step {
                                slots: slots.clone(),
                                rule: back,
                            },
                        ]));
                    }
                }
                None => {
                    if order(arena, first, second) == Greater
                        && let Some(rule) = commutativity(arena, &license, first, second)
                    {
                        return Ok(Some(vec![Step {
                            slots: slots.clone(),
                            rule,
                        }]));
                    }
                }
            }
        }
    }
    // Recurse through non-binding term formers only; laws are stated outside binders.
    let node = arena.get(term);
    if matches!(
        node,
        Term::Apply { .. } | Term::Pair { .. } | Term::Fst { .. } | Term::Snd { .. }
    ) {
        for (slot, child) in node.children().enumerate() {
            slots.push(slot);
            let found = next_rearrangement(
                arena,
                licenses,
                distributions,
                index_expansion_terms,
                child,
                slots,
            );
            slots.pop();
            if !matches!(found, Ok(None)) {
                return found;
            }
        }
    }
    Ok(None)
}

/// Builds the context path of surrounding terms for `slots`.
pub(super) fn path_to(
    arena: &TermArena,
    term: TermHandle,
    slots: &[usize],
) -> Option<Vec<Surrounding>> {
    let mut path = Vec::with_capacity(slots.len());
    let mut focus = term;
    for &slot in slots {
        path.push(Surrounding {
            parent: focus,
            slot,
            depth: 0,
        });
        focus = arena.get(focus).children().nth(slot)?;
    }
    Some(path)
}

/// Rewrites `term` into canonical form under `licenses` and `distributions`, charging
/// each step to `search_steps` (stopping with [`SearchError::Budget`] if exhausted).
pub(super) fn rearrange(
    arena: &mut TermArena,
    licenses: &[License],
    distributions: &[Distribution],
    index_expansion_terms: usize,
    term: TermHandle,
    search_steps: &mut usize,
) -> Result<(TermHandle, Vec<Step>), SearchError> {
    rearrange_bounded(
        arena,
        licenses,
        distributions,
        index_expansion_terms,
        term,
        search_steps,
        None,
    )
}

/// Like [`rearrange`], stopping with [`SearchError::NoProof`] as soon as
/// `arena.len()` exceeds `ceiling` so completion does not spend steps building
/// rearrangements that [`settled`] immediately discards.
pub(super) fn rearrange_bounded(
    arena: &mut TermArena,
    licenses: &[License],
    distributions: &[Distribution],
    index_expansion_terms: usize,
    mut term: TermHandle,
    search_steps: &mut usize,
    ceiling: Option<usize>,
) -> Result<(TermHandle, Vec<Step>), SearchError> {
    let mut taken = Vec::new();
    if licenses.is_empty() && distributions.is_empty() {
        return Ok((term, taken));
    }
    while let Some(steps) = next_rearrangement(
        arena,
        licenses,
        distributions,
        index_expansion_terms,
        term,
        &mut Vec::new(),
    )? {
        for step in steps {
            charge(search_steps)?;
            if ceiling.is_some_and(|limit| arena.len() > limit) {
                return Err(SearchError::NoProof);
            }
            let path = path_to(arena, term, &step.slots).ok_or(SearchError::NoProof)?;
            term = plug(arena, &path, step.rule.to, 0);
            taken.push(step);
        }
    }
    Ok((term, taken))
}

/// Extends a proof of `left = term` by applying one rewrite to `term`.
pub(super) fn rewrite(
    arena: &mut TermArena,
    ty: TermHandle,
    left: TermHandle,
    term: TermHandle,
    base: TermHandle,
    slots: &[usize],
    rule: Equality,
) -> Result<(TermHandle, TermHandle), SearchError> {
    let path = path_to(arena, term, slots).ok_or(SearchError::NoProof)?;
    let rewritten = plug(arena, &path, rule.to, 0);
    let destination = arena.insert(Term::Variable(1));
    let under_binders = plug(arena, &path, destination, 2);
    let carrier = shift(arena, ty, 0, 2);
    let start = shift(arena, left, 0, 2);
    let conclusion = arena.insert(Term::Id {
        ty: carrier,
        left: start,
        right: under_binders,
    });
    Ok((rewritten, rule.eliminate(arena, conclusion, base)))
}

/// Flattens a nested chain of `operation` into its operands, left to right.
pub(super) fn chain(
    arena: &TermArena,
    operation: TermHandle,
    term: TermHandle,
    out: &mut Vec<TermHandle>,
) {
    match operands_of(arena, operation, term) {
        Some((first, second)) => {
            chain(arena, operation, first, out);
            chain(arena, operation, second, out);
        }
        None => out.push(term),
    }
}

/// Right-associates `operands` with `operation`, or returns `None` if empty.
pub(super) fn joined(
    arena: &mut TermArena,
    operation: TermHandle,
    operands: &[TermHandle],
) -> Option<TermHandle> {
    let (&last, before) = operands.split_last()?;
    Some(before.iter().rev().fold(last, |rest, &operand| {
        arena.apply_binary(operation, operand, rest)
    }))
}

/// Removes one occurrence of each term in `taken` from `operands`, or returns `None`.
pub(super) fn without_into(
    arena: &TermArena,
    operands: &[TermHandle],
    taken: &[TermHandle],
    out: &mut Vec<TermHandle>,
) -> bool {
    out.clear();
    out.extend_from_slice(operands);
    for &term in taken {
        let Some(at) = out
            .iter()
            .position(|&operand| arena.structurally_equal(operand, term))
        else {
            return false;
        };
        out.remove(at);
    }
    true
}

pub(super) fn without(
    arena: &TermArena,
    operands: &[TermHandle],
    taken: &[TermHandle],
) -> Option<Vec<TermHandle>> {
    let mut rest = Vec::with_capacity(operands.len());
    without_into(arena, operands, taken, &mut rest).then_some(rest)
}

/// Maximal chain of a commutative, associative operation with its path and operands.
pub(super) struct Chain {
    pub(super) slots: Vec<usize>,
    pub(super) license: License,
    pub(super) operands: Vec<TermHandle>,
}

/// Collects maximal commutative-associative chains outside binders.
pub(super) fn chains(
    arena: &TermArena,
    licenses: &[License],
    term: TermHandle,
    slots: &mut Vec<usize>,
    within: Option<TermHandle>,
    out: &mut Vec<Chain>,
) {
    if let Some((license, first, second)) = licensed(arena, licenses, term)
        && license.commutes.is_some()
        && license.associates.is_some()
    {
        let operation = license.operation;
        if !within.is_some_and(|outer| arena.structurally_equal(outer, operation)) {
            let mut operands = Vec::new();
            chain(arena, operation, term, &mut operands);
            out.push(Chain {
                slots: slots.clone(),
                license: *license,
                operands,
            });
        }
        let depth = slots.len();
        slots.extend([0, 1]);
        chains(arena, licenses, first, slots, Some(operation), out);
        slots.truncate(depth);
        slots.push(1);
        chains(arena, licenses, second, slots, Some(operation), out);
        slots.pop();
        return;
    }
    let node = arena.get(term);
    if matches!(
        node,
        Term::Apply { .. } | Term::Pair { .. } | Term::Fst { .. } | Term::Snd { .. }
    ) {
        for (slot, child) in node.children().enumerate() {
            slots.push(slot);
            chains(arena, licenses, child, slots, None, out);
            slots.pop();
        }
    }
}

/// Lists ways to regroup `found` so `stated` (canonical operands `parts`) appears as one
/// operand: either directly as `(x + y) + rest`, or factored under a distributive product
/// as `(x + y) * c + rest`. Callers prove equality to each arrangement before applying rules.
pub(super) fn arrangements(
    arena: &mut TermArena,
    licenses: &[License],
    distributions: &[Distribution],
    found: &Chain,
    parts: &[TermHandle],
    stated: TermHandle,
) -> Vec<(TermHandle, Vec<usize>)> {
    let operation = found.license.operation;
    let mut arrangements = Vec::new();
    if let Some(rest) = without(arena, &found.operands, parts) {
        arrangements.push(match joined(arena, operation, &rest) {
            Some(rest) => (arena.apply_binary(operation, stated, rest), vec![0, 1]),
            None => (stated, Vec::new()),
        });
    }
    let mut products: Vec<License> = Vec::new();
    let mut first: Vec<TermHandle> = Vec::new();
    let mut op_factors: Vec<TermHandle> = Vec::new();
    let mut scale_buf: Vec<TermHandle> = Vec::new();
    let mut scale_offsets: Vec<u32> = Vec::new();
    let mut scale_values: Vec<TermHandle> = Vec::new();
    let mut rest: Vec<TermHandle> = Vec::new();
    let mut wanted: Vec<TermHandle> = Vec::new();
    let mut have_factors: Vec<TermHandle> = Vec::new();
    let mut left_scratch: Vec<TermHandle> = Vec::new();
    for law in distributions {
        if !arena.structurally_equal(law.inner, operation) {
            continue;
        }
        let Some(product) = licenses.iter().find(|license| {
            arena.structurally_equal(license.operation, law.outer)
                && license.commutes.is_some()
                && license.associates.is_some()
        }) else {
            continue;
        };
        // Skip duplicate product when both left and right distributivity laws exist.
        if products
            .iter()
            .any(|known| arena.structurally_equal(known.operation, product.operation))
        {
            continue;
        }
        products.push(*product);
        first.clear();
        chain(arena, product.operation, parts[0], &mut first);
        scale_offsets.clear();
        scale_offsets.push(0u32);
        scale_values.clear();
        for &operand in &found.operands {
            // Extra factors in this operand beyond `parts[0]`'s factors.
            op_factors.clear();
            chain(arena, product.operation, operand, &mut op_factors);
            if !without_into(arena, &op_factors, &first, &mut scale_buf) {
                continue;
            }
            scale_buf
                .sort_by(|&left_factor, &right_factor| order(arena, left_factor, right_factor));
            let already_known = scale_offsets.windows(2).any(|span| {
                let known = &scale_values[span[0] as usize..span[1] as usize];
                known.len() == scale_buf.len()
                    && known
                        .iter()
                        .zip(&scale_buf)
                        .all(|(&known_factor, &scale_factor)| {
                            arena.structurally_equal(known_factor, scale_factor)
                        })
            });
            if scale_buf.is_empty() || already_known {
                continue;
            }
            // Require every part multiplied by `scale_buf` to appear as its own operand.
            rest.clear();
            rest.extend_from_slice(&found.operands);
            let complete = parts.iter().all(|&part| {
                wanted.clear();
                chain(arena, product.operation, part, &mut wanted);
                wanted.extend_from_slice(&scale_buf);
                let at = rest.iter().position(|&candidate| {
                    have_factors.clear();
                    chain(arena, product.operation, candidate, &mut have_factors);
                    have_factors.len() == wanted.len()
                        && without_into(arena, &have_factors, &wanted, &mut left_scratch)
                        && left_scratch.is_empty()
                });
                at.map(|at| rest.remove(at)).is_some()
            });
            if complete && let Some(factor) = joined(arena, product.operation, &scale_buf) {
                let scaled = arena.apply_binary(product.operation, stated, factor);
                arrangements.push(match joined(arena, operation, &rest) {
                    Some(rest) => (
                        arena.apply_binary(operation, scaled, rest),
                        vec![0, 1, 0, 1],
                    ),
                    None => (scaled, vec![0, 1]),
                });
            }
            scale_values.extend_from_slice(&scale_buf);
            scale_offsets.push(u32::try_from(scale_values.len()).expect("scales fit in u32"));
        }
    }
    arrangements
}

/// Current rewritten form of one goal side and the proof that `origin` equals it.
#[derive(Clone, Copy)]
pub(super) struct Rewriting {
    pub(super) ty: TermHandle,
    pub(super) origin: TermHandle,
    pub(super) term: TermHandle,
    pub(super) proof: TermHandle,
}

impl Rewriting {
    pub(super) fn step(
        &mut self,
        arena: &mut TermArena,
        slots: &[usize],
        rule: Equality,
    ) -> Result<(), SearchError> {
        (self.term, self.proof) = rewrite(
            arena,
            self.ty,
            self.origin,
            self.term,
            self.proof,
            slots,
            rule,
        )?;
        Ok(())
    }
}

/// Applies rules to sub-chains of licensed operations (e.g., `x + y = z` rewrites
/// `x + w + y` to `z + w`, or `x * c + w + y * c` to `z * c + w` under distributivity).
///
/// Canonicalizes `current`, regroups matching chains via [`arrangements`], applies the
/// rule, normalizes, and re-canonicalizes, recording every step in the proof.
pub(super) fn exchange(
    arena: &mut TermArena,
    context: &Context,
    definitions: &Definitions,
    licenses: &[License],
    distributions: &[Distribution],
    index_expansion_terms: usize,
    current: Rewriting,
    rules: &[(Equality, TermHandle)],
    search_steps: &mut usize,
    conversion: &mut Budget,
) -> Result<Vec<(TermHandle, TermHandle)>, SearchError> {
    let (canonical, forward) = rearrange(
        arena,
        licenses,
        distributions,
        index_expansion_terms,
        current.term,
        search_steps,
    )?;
    let mut found = Vec::new();
    chains(
        arena,
        licenses,
        canonical,
        &mut Vec::new(),
        None,
        &mut found,
    );
    let mut reached = Vec::new();
    for &(rule, stated) in rules {
        for chain_found in &found {
            let mut parts = Vec::new();
            chain(arena, chain_found.license.operation, stated, &mut parts);
            // Single-operand rules already match whole subterms directly.
            if parts.len() < 2 {
                continue;
            }
            for (arrangement, at) in arrangements(
                arena,
                licenses,
                distributions,
                chain_found,
                &parts,
                rule.from,
            ) {
                charge(search_steps)?;
                let path =
                    path_to(arena, canonical, &chain_found.slots).ok_or(SearchError::NoProof)?;
                let arranged = plug(arena, &path, arrangement, 0);
                let (same, backward) = rearrange(
                    arena,
                    licenses,
                    distributions,
                    index_expansion_terms,
                    arranged,
                    search_steps,
                )?;
                if !arena.structurally_equal(same, canonical) {
                    continue;
                }
                let mut rewriting = current;
                for step in &forward {
                    rewriting.step(arena, &step.slots, step.rule)?;
                }
                for step in backward.iter().rev() {
                    let back = step.rule.reversed(arena);
                    rewriting.step(arena, &step.slots, back)?;
                }
                let mut place = chain_found.slots.clone();
                place.extend(at);
                rewriting.step(arena, &place, rule)?;
                // Normalize after rewriting so the kernel can convert computed forms.
                rewriting.term = normal(arena, context, definitions, rewriting.term, conversion)?;
                let (_, settle) = rearrange(
                    arena,
                    licenses,
                    distributions,
                    index_expansion_terms,
                    rewriting.term,
                    search_steps,
                )?;
                for step in &settle {
                    rewriting.step(arena, &step.slots, step.rule)?;
                }
                reached.push((rewriting.term, rewriting.proof));
            }
        }
    }
    Ok(reached)
}

/// Projects an equality between pairs into equalities of their first and second components.
pub(super) fn paired(
    arena: &mut TermArena,
    context: &Context,
    equality: Equality,
    conversion: &mut Budget,
) -> Vec<Equality> {
    let (
        Term::Pair {
            first: left_first,
            second: left_second,
        },
        Term::Pair {
            first: right_first,
            second: right_second,
        },
    ) = (arena.get(equality.from), arena.get(equality.to))
    else {
        return Vec::new();
    };
    let mut derived = Vec::with_capacity(2);
    for (first, from, to) in [
        (true, left_first, right_first),
        (false, left_second, right_second),
    ] {
        let project = |arena: &mut TermArena, pair| {
            arena.insert(if first {
                Term::Fst { pair }
            } else {
                Term::Snd { pair }
            })
        };
        let projected = project(arena, equality.from);
        let Ok(ty) = infer_type(arena, context, projected, conversion) else {
            continue;
        };
        let lifted = shift(arena, ty, 0, 2);
        let source = shift(arena, equality.from, 0, 2);
        let left = project(arena, source);
        let destination = arena.insert(Term::Variable(1));
        let right = project(arena, destination);
        let conclusion = arena.insert(Term::Id {
            ty: lifted,
            left,
            right,
        });
        let base = arena.insert(Term::Refl {
            ty,
            value: projected,
        });
        derived.push(Equality {
            carrier: ty,
            from,
            to,
            proof: equality.eliminate(arena, conclusion, base),
        });
    }
    derived
}
