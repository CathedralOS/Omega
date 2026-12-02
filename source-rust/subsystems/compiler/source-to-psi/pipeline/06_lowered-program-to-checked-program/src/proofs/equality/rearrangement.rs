use super::*;

/// A proved directional identity law for a binary operation: `op(unit, x) = x`
/// or `op(x, unit) = x` (or its mirror when `applied_first` is false).
#[derive(Clone, Copy)]
pub(crate) struct UnitLaw {
    pub unit: TermHandle,
    pub law: TermHandle,
    pub applied_first: bool,
}

/// A proved closed constant equality `from = to` (such as `zero() = 0`).
#[derive(Clone, Copy)]
pub(crate) struct ConstantAlias {
    pub carrier: TermHandle,
    pub from: TermHandle,
    pub to: TermHandle,
    pub law: TermHandle,
    pub dummy_formals: u32,
}

/// A binary operation with the proved laws that let the search regroup and
/// reorder its operands. Each law is a closed term of the signature; using
/// it puts it in the proof, so the certificate names what it relied on.
#[derive(Clone, Copy)]
pub(crate) struct License {
    pub operation: TermHandle,
    pub carrier: TermHandle,
    /// `op(op(x, y), z) = op(x, op(y, z))` for all operands, or its mirror
    /// when the flag is false.
    pub associates: Option<(TermHandle, bool)>,
    /// `op(x, y) = op(y, x)` for all operands.
    pub commutes: Option<TermHandle>,
    /// `op(unit, x) = x` for all operands.
    pub left_identity: Option<UnitLaw>,
    /// `op(x, unit) = x` for all operands.
    pub right_identity: Option<UnitLaw>,
}

/// A proved law that one binary operation distributes over another. Using
/// it puts it in the proof, like a [`License`]'s laws.
#[derive(Clone, Copy)]
pub(crate) struct Distribution {
    /// The operation that is expanded: multiplication in a semiring.
    pub outer: TermHandle,
    /// The operation it distributes over: addition in a semiring.
    pub inner: TermHandle,
    pub carrier: TermHandle,
    pub law: TermHandle,
    /// `outer(x, inner(y, z)) = inner(outer(x, y), outer(x, z))` when true;
    /// `outer(inner(x, y), z) = inner(outer(x, z), outer(y, z))` when false.
    pub from_left: bool,
    /// Whether the law's statement has the product on its left side.
    pub product_first: bool,
}

/// The laws a proof may rearrange under without citing them: each licensed
/// operation's associativity, commutativity, directional neutral elements,
/// closed constant connections, and distributivity of one licensed operation
/// over another.
#[derive(Clone, Copy)]
pub(crate) struct Licenses<'l> {
    pub operations: &'l [License],
    pub distributions: &'l [Distribution],
    pub aliases: &'l [ConstantAlias],
    pub index_expansion_terms: usize,
}

impl Default for Licenses<'_> {
    fn default() -> Self {
        Self {
            operations: &[],
            distributions: &[],
            aliases: &[],
            index_expansion_terms: MAX_SUMMANDS,
        }
    }
}

/// The most summands one product may expand to, counted before the
/// expansion is built: the default of the automatic expansion strategy
/// (`wiki/spec/proofs/contracts.md`, "Proved index compatibility").
/// A product that would expand further stops the proof with
/// [`SearchError::Budget`], which says nothing about whether the goal holds.
pub(crate) const MAX_SUMMANDS: usize = 64;

/// One rewrite of the term at the subterm reached by taking these child
/// slots in turn.
pub(super) struct Step {
    pub(super) slots: Vec<usize>,
    pub(super) rule: Equality,
}

/// The operation and the two operands of a binary application.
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

/// The two operands of `term` when it applies `operation`.
pub(super) fn operands_of(
    arena: &TermArena,
    operation: TermHandle,
    term: TermHandle,
) -> Option<(TermHandle, TermHandle)> {
    binary(arena, term)
        .filter(|&(head, ..)| arena.structurally_equal(head, operation))
        .map(|(_, first, second)| (first, second))
}

/// Which operands of a product the licensed laws expand.
#[derive(Clone, Copy)]
pub(super) enum Expands {
    /// Only a sum on the right, as a left distributivity law states it.
    Right,
    /// Only a sum on the left.
    Left,
    /// A sum on either side: both laws, or one law and commutativity.
    Both,
}

/// How many summands of `law.inner` the term expands to under `law` and
/// `expands`, or `None` past `usize`. The count walks the term once and
/// builds nothing.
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

/// Whether the term applies `operation` anywhere, beneath any term former.
pub(super) fn mentions(arena: &TermArena, operation: TermHandle, term: TermHandle) -> bool {
    arena.structurally_equal(term, operation)
        || arena
            .get(term)
            .children()
            .any(|child| mentions(arena, operation, child))
}

/// The law at `x`, `y`, `z`, oriented from the product to its expansion.
pub(super) fn distributivity(
    arena: &mut TermArena,
    law: &Distribution,
    x: TermHandle,
    y: TermHandle,
    z: TermHandle,
) -> Equality {
    let (product, sum) = if law.from_left {
        let inner = arena.apply_binary(law.inner, y, z);
        let left = arena.apply_binary(law.outer, x, y);
        let right = arena.apply_binary(law.outer, x, z);
        (
            arena.apply_binary(law.outer, x, inner),
            arena.apply_binary(law.inner, left, right),
        )
    } else {
        let inner = arena.apply_binary(law.inner, x, y);
        let left = arena.apply_binary(law.outer, x, z);
        let right = arena.apply_binary(law.outer, y, z);
        (
            arena.apply_binary(law.outer, inner, z),
            arena.apply_binary(law.inner, left, right),
        )
    };
    let proof = arena.apply_arguments(law.law, &[x, y, z]);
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

/// The rewrites that expand the product at `term` by one licensed
/// distributivity law: the law itself where the sum is on the side the law
/// states, or a commutation first where the product's operation commutes and
/// the sum is on the other side. The product's full expansion is counted
/// before anything is built.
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
        if count.is_none_or(|count| count > index_expansion_terms) {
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
            let (y, z) = operands_of(arena, law.inner, second).ok_or(SearchError::NoProof)?;
            distributivity(arena, law, first, y, z)
        } else {
            let (x, y) = operands_of(arena, law.inner, first).ok_or(SearchError::NoProof)?;
            distributivity(arena, law, x, y, second)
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

/// A total order on terms that depends only on their structure, never on
/// where the arena happens to store them.
pub(super) fn order(arena: &TermArena, left: TermHandle, right: TermHandle) -> std::cmp::Ordering {
    use std::cmp::Ordering;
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
        Term::IdElim { .. } => 13,
        Term::Two => 15,
        Term::TwoZero => 16,
        Term::TwoOne => 17,
        Term::CaseTwo { .. } => 18,
        Term::Sort(_) => 19,
        _ => 20,
    };
    let (a, b) = (arena.get(left), arena.get(right));
    let by_shape = rank(&a).cmp(&rank(&b)).then_with(|| match (&a, &b) {
        (Term::Variable(a), Term::Variable(b)) => a.cmp(b),
        (Term::Constant { declaration: a, .. }, Term::Constant { declaration: b, .. }) => a.cmp(b),
        _ => Ordering::Equal,
    });
    if by_shape != Ordering::Equal {
        return by_shape;
    }
    let mut pairs = a.children().zip(b.children());
    let by_children = pairs
        .by_ref()
        .map(|(a, b)| order(arena, a, b))
        .find(|ordering| *ordering != Ordering::Equal)
        .unwrap_or(Ordering::Equal);
    by_children.then_with(|| a.children().count().cmp(&b.children().count()))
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

pub(super) fn alias_equality(arena: &mut TermArena, alias: &ConstantAlias) -> Equality {
    let proof = if alias.dummy_formals == 0 {
        alias.law
    } else {
        let dummies = vec![alias.from; alias.dummy_formals as usize];
        arena.apply_arguments(alias.law, &dummies)
    };
    Equality {
        carrier: alias.carrier,
        from: alias.from,
        to: alias.to,
        proof,
    }
}

/// Match `operand` against a neutral element `unit`, either structurally or
/// via one proved `ConstantAlias` connecting `operand` to `unit`.
pub(super) fn match_unit(
    arena: &mut TermArena,
    aliases: &[ConstantAlias],
    operand: TermHandle,
    unit: TermHandle,
) -> Option<Option<Equality>> {
    if arena.structurally_equal(operand, unit) {
        return Some(None);
    }
    for alias in aliases {
        if arena.structurally_equal(alias.from, operand)
            && arena.structurally_equal(alias.to, unit)
        {
            return Some(Some(alias_equality(arena, alias)));
        }
        if arena.structurally_equal(alias.to, operand)
            && arena.structurally_equal(alias.from, unit)
        {
            return Some(Some(alias_equality(arena, alias).reversed(arena)));
        }
    }
    None
}

pub(super) fn unit_elimination(
    arena: &mut TermArena,
    license: &License,
    unit_law: UnitLaw,
    from_left: bool,
    subject: TermHandle,
) -> Equality {
    let applied = if from_left {
        arena.apply_binary(license.operation, unit_law.unit, subject)
    } else {
        arena.apply_binary(license.operation, subject, unit_law.unit)
    };
    let proof = arena.apply_arguments(unit_law.law, &[subject]);
    let stated = Equality {
        carrier: license.carrier,
        from: if unit_law.applied_first {
            applied
        } else {
            subject
        },
        to: if unit_law.applied_first {
            subject
        } else {
            applied
        },
        proof,
    };
    if unit_law.applied_first {
        stated
    } else {
        stated.reversed(arena)
    }
}

/// The next rewrites toward the canonical form of a licensed operation's
/// chains: directional neutral-element removal, products expanded under the
/// distributivity laws in `distributions`, then each chain nested to the right
/// and, where the operation also commutes, with operands in `order`, plus
/// canonical orientation of closed constant aliases. `None` means the term is
/// canonical.
#[allow(clippy::too_many_arguments)]
pub(super) fn next_rearrangement(
    arena: &mut TermArena,
    licenses: &[License],
    distributions: &[Distribution],
    aliases: &[ConstantAlias],
    index_expansion_terms: usize,
    term: TermHandle,
    slots: &mut Vec<usize>,
) -> Result<Option<Vec<Step>>, SearchError> {
    use std::cmp::Ordering::Greater;
    if let Some((license, first, second)) = licensed(arena, licenses, term) {
        let license = *license;
        if let Some(unit_law) = license.left_identity
            && let Some(alias_step) = match_unit(arena, aliases, first, unit_law.unit)
        {
            let mut steps = Vec::with_capacity(2);
            if let Some(rule) = alias_step {
                let mut left_slots = slots.clone();
                left_slots.extend([0, 1]);
                steps.push(Step {
                    slots: left_slots,
                    rule,
                });
            }
            steps.push(Step {
                slots: slots.clone(),
                rule: unit_elimination(arena, &license, unit_law, true, second),
            });
            return Ok(Some(steps));
        }
        if let Some(unit_law) = license.right_identity
            && let Some(alias_step) = match_unit(arena, aliases, second, unit_law.unit)
        {
            let mut steps = Vec::with_capacity(2);
            if let Some(rule) = alias_step {
                let mut right_slots = slots.clone();
                right_slots.push(1);
                steps.push(Step {
                    slots: right_slots,
                    rule,
                });
            }
            steps.push(Step {
                slots: slots.clone(),
                rule: unit_elimination(arena, &license, unit_law, false, first),
            });
            return Ok(Some(steps));
        }
        if license.commutes.is_some() {
            if license.left_identity.is_none()
                && let Some(unit_law) = license.right_identity
                && let Some(alias_step) = match_unit(arena, aliases, first, unit_law.unit)
                && let Some(swap) = commutativity(arena, &license, first, second)
            {
                let mut steps = Vec::with_capacity(3);
                steps.push(Step {
                    slots: slots.clone(),
                    rule: swap,
                });
                if let Some(rule) = alias_step {
                    let mut right_slots = slots.clone();
                    right_slots.push(1);
                    steps.push(Step {
                        slots: right_slots,
                        rule,
                    });
                }
                steps.push(Step {
                    slots: slots.clone(),
                    rule: unit_elimination(arena, &license, unit_law, false, second),
                });
                return Ok(Some(steps));
            }
            if license.right_identity.is_none()
                && let Some(unit_law) = license.left_identity
                && let Some(alias_step) = match_unit(arena, aliases, second, unit_law.unit)
                && let Some(swap) = commutativity(arena, &license, first, second)
            {
                let mut steps = Vec::with_capacity(3);
                steps.push(Step {
                    slots: slots.clone(),
                    rule: swap,
                });
                if let Some(rule) = alias_step {
                    let mut left_slots = slots.clone();
                    left_slots.extend([0, 1]);
                    steps.push(Step {
                        slots: left_slots,
                        rule,
                    });
                }
                steps.push(Step {
                    slots: slots.clone(),
                    rule: unit_elimination(arena, &license, unit_law, true, first),
                });
                return Ok(Some(steps));
            }
        }
        // In a right-nested associative chain with a right-only identity,
        // `op(first, op(unit, rest))` regroups left so `op(first, unit)` reduces.
        if let Some(unit_law) = license.right_identity
            && let Some((inner, mid, rest)) = licensed(arena, licenses, second)
            && arena.structurally_equal(inner.operation, license.operation)
            && let Some(alias_step) = match_unit(arena, aliases, mid, unit_law.unit)
            && let Some(regroup) = associativity(arena, &license, first, mid, rest)
        {
            let mut steps = Vec::with_capacity(3);
            steps.push(Step {
                slots: slots.clone(),
                rule: regroup.reversed(arena),
            });
            if let Some(rule) = alias_step {
                let mut mid_slots = slots.clone();
                mid_slots.extend([0, 1, 1]);
                steps.push(Step {
                    slots: mid_slots,
                    rule,
                });
            }
            let mut left_slots = slots.clone();
            left_slots.extend([0, 1]);
            steps.push(Step {
                slots: left_slots,
                rule: unit_elimination(arena, &license, unit_law, false, first),
            });
            return Ok(Some(steps));
        }
    }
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
        // op(op(x, y), z) regroups to op(x, op(y, z)).
        if let Some((inner, x, y)) = licensed(arena, licenses, first)
            && arena.structurally_equal(inner.operation, license.operation)
            && let Some(rule) = associativity(arena, &license, x, y, second)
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
                // op(x, op(y, rest)) with x after y: regroup to the left,
                // commute the pair, regroup back.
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
    // Operands are rearranged wherever they sit beneath a term former that
    // binds nothing: an application, a pair or a projection. A binder is not
    // entered: a law is stated outside it.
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
                aliases,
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
    for alias in aliases {
        if arena.structurally_equal(term, alias.from) && order(arena, alias.from, alias.to) == Greater
        {
            return Ok(Some(vec![Step {
                slots: slots.clone(),
                rule: alias_equality(arena, alias),
            }]));
        }
        if arena.structurally_equal(term, alias.to) && order(arena, alias.to, alias.from) == Greater
        {
            return Ok(Some(vec![Step {
                slots: slots.clone(),
                rule: alias_equality(arena, alias).reversed(arena),
            }]));
        }
    }
    Ok(None)
}

/// The path of surrounding terms for a list of child slots.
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

/// The canonical form of the term under the licenses, and the rewrites that
/// reach it in order. Every rewrite is charged to `search_steps`, so a
/// rearrangement that does not finish within it stops with
/// [`SearchError::Budget`].
pub(super) fn rearrange(
    arena: &mut TermArena,
    licenses: &[License],
    distributions: &[Distribution],
    aliases: &[ConstantAlias],
    index_expansion_terms: usize,
    mut term: TermHandle,
    search_steps: &mut usize,
) -> Result<(TermHandle, Vec<Step>), SearchError> {
    let mut taken = Vec::new();
    if licenses.is_empty() && distributions.is_empty() && aliases.is_empty() {
        return Ok((term, taken));
    }
    while let Some(steps) = next_rearrangement(
        arena,
        licenses,
        distributions,
        aliases,
        index_expansion_terms,
        term,
        &mut Vec::new(),
    )? {
        for step in steps {
            charge(search_steps)?;
            let path = path_to(arena, term, &step.slots).ok_or(SearchError::NoProof)?;
            term = plug(arena, &path, step.rule.to, 0);
            taken.push(step);
        }
    }
    Ok((term, taken))
}

/// Extend a proof that `left` equals `term` by one rewrite of `term`.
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

/// The operands of a chain of `operation`, left to right, however it nests.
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

/// The operands joined by `operation`, nested to the right, or `None` for no
/// operand.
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

/// `operands` with one occurrence of each of `taken` removed, or `None` when
/// some term of `taken` has no occurrence left.
pub(super) fn without(
    arena: &TermArena,
    operands: &[TermHandle],
    taken: &[TermHandle],
) -> Option<Vec<TermHandle>> {
    let mut rest = operands.to_vec();
    for &term in taken {
        let at = rest
            .iter()
            .position(|&operand| arena.structurally_equal(operand, term))?;
        rest.remove(at);
    }
    Some(rest)
}

/// A chain of an operation that both commutes and associates: where it sits
/// in its term, the operation's license and the chain's operands.
pub(super) struct Chain {
    pub(super) slots: Vec<usize>,
    pub(super) license: License,
    pub(super) operands: Vec<TermHandle>,
}

/// Every such chain in the term outside a binder, the longest at each place:
/// a chain's operands are searched for chains of other operations only.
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

/// The ways to write a chain so that it contains `stated`, the left side of
/// a rule, as one operand: each is the rewritten chain and the slots of
/// `stated` in it. `parts` are the operands of `stated` in canonical form.
///
/// The chain may hold the parts as they are: `(x + y) + rest` for a rule
/// about `x + y`. Or, where another licensed operation distributes over the
/// chain's, it may hold every part times one common factor:
/// `(x + y) * c + rest` for operands `x * c` and `y * c`. The caller proves
/// the chain equal to what is returned before it uses the rule there.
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
        // Two laws, one from each side, distribute the same product.
        if products
            .iter()
            .any(|known| arena.structurally_equal(known.operation, product.operation))
        {
            continue;
        }
        products.push(*product);
        let factors = |arena: &TermArena, term| {
            let mut factors = Vec::new();
            chain(arena, product.operation, term, &mut factors);
            factors
        };
        let first = factors(arena, parts[0]);
        let mut scales: Vec<Vec<TermHandle>> = Vec::new();
        for &operand in &found.operands {
            // The factors an operand has beyond the first part's.
            let Some(mut scale) = without(arena, &factors(arena, operand), &first) else {
                continue;
            };
            scale.sort_by(|&a, &b| order(arena, a, b));
            let known = |known: &Vec<TermHandle>| {
                known.len() == scale.len()
                    && known
                        .iter()
                        .zip(&scale)
                        .all(|(&a, &b)| arena.structurally_equal(a, b))
            };
            if scale.is_empty() || scales.iter().any(known) {
                continue;
            }
            // Every part times those factors must be an operand of its own.
            let mut rest = found.operands.clone();
            let complete = parts.iter().all(|&part| {
                let mut wanted = factors(arena, part);
                wanted.extend(&scale);
                let at = rest.iter().position(|&candidate| {
                    let have = factors(arena, candidate);
                    have.len() == wanted.len()
                        && without(arena, &have, &wanted).is_some_and(|left| left.is_empty())
                });
                at.map(|at| rest.remove(at)).is_some()
            });
            if complete && let Some(factor) = joined(arena, product.operation, &scale) {
                let scaled = arena.apply_binary(product.operation, stated, factor);
                arrangements.push(match joined(arena, operation, &rest) {
                    Some(rest) => (
                        arena.apply_binary(operation, scaled, rest),
                        vec![0, 1, 0, 1],
                    ),
                    None => (scaled, vec![0, 1]),
                });
            }
            scales.push(scale);
        }
    }
    arrangements
}

/// A term a side of the goal has been rewritten to, and the proof that the
/// side (`origin`) equals it.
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

/// Each rule used on part of a chain of a licensed operation: a hypothesis
/// `x + y = z` rewrites `x + w + y` to `z + w`, and under distributivity
/// `x * c + w + y * c` to `z * c + w`. Matching a rule against a whole
/// subterm never finds these.
///
/// The term is put in canonical form, where a chain's operands are the
/// summands the licensed laws give it. For each chain that contains a rule's
/// operands ([`arrangements`]), the chain is rewritten to hold the rule's
/// left side as one operand, the rule is used there, and the result is put
/// in canonical form again, so the same sum reached two ways is one term.
/// Every step is a licensed law or the rule, added to the proof.
#[allow(clippy::too_many_arguments)]
pub(super) fn exchange(
    arena: &mut TermArena,
    context: &Context,
    definitions: &Definitions,
    licenses: &[License],
    distributions: &[Distribution],
    aliases: &[ConstantAlias],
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
        aliases,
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
            // A rule about one operand already matches it as a whole subterm.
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
                    aliases,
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
                // As after any rewrite, the kernel converts the computed form.
                rewriting.term = normal(arena, context, definitions, rewriting.term, conversion)?;
                let (_, settle) = rearrange(
                    arena,
                    licenses,
                    distributions,
                    aliases,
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

/// What an equality of two pairs gives: the equality of their first
/// components and of their second ones, as a record's identity gives the
/// identity of each field. Each proof applies a projection to both sides;
/// the kernel computes it to the component where the result is used.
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
