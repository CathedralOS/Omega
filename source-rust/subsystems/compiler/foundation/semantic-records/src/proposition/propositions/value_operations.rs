// Implements stack-safe `Drop`, `Clone`, `PartialEq`, `Eq`, `PartialOrd`,
// `Ord`, and `Hash` for `Proposition` using 32-frame bounded recursion with
// iterative fallbacks.

use super::Proposition;
use std::cell::RefCell;

const INLINE_PROP_DEPTH: u8 = 32;

// Thread-local scratch stack lets deep iterative drops reuse one allocation;
// we fall back to a local `Vec` on re-entrancy or TLS teardown and shrink
// oversized buffers back to 256 so one huge tree does not pin memory.
thread_local! {
    static PROPOSITION_DROP_STACK: RefCell<Vec<Proposition>> = const { RefCell::new(Vec::new()) };
}

#[inline]
const fn is_atomic_proposition(proposition: &Proposition) -> bool {
    !matches!(
        proposition,
        Proposition::Conjunction(_)
            | Proposition::Disjunction(_)
            | Proposition::Implication { .. }
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
    )
}

#[inline]
fn is_trivial_drop_proposition(proposition: &Proposition) -> bool {
    match proposition {
        Proposition::Conjunction(items) | Proposition::Disjunction(items) => items.is_empty(),
        Proposition::Implication { .. }
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::Universal { .. } => false,
        crate::proposition_atomic_pattern!() => true,
    }
}

fn drop_proposition_bounded(node: &mut Proposition, depth: u8) {
    if depth == 0 {
        drop_proposition_iterative(node);
        return;
    }
    match node {
        Proposition::Conjunction(items) | Proposition::Disjunction(items) => {
            for item in items.iter_mut() {
                if !is_trivial_drop_proposition(item) {
                    drop_proposition_bounded(item, depth - 1);
                }
            }
            items.clear();
        }
        Proposition::Implication {
            premise,
            conclusion,
        } => {
            if !is_trivial_drop_proposition(premise) {
                drop_proposition_bounded(premise, depth - 1);
                if !is_trivial_drop_proposition(premise) {
                    *premise.as_mut() = Proposition::Truth;
                }
            }
            if !is_trivial_drop_proposition(conclusion) {
                drop_proposition_bounded(conclusion, depth - 1);
                if !is_trivial_drop_proposition(conclusion) {
                    *conclusion.as_mut() = Proposition::Truth;
                }
            }
        }
        Proposition::IsMere(inner)
        | Proposition::Squash(inner)
        | Proposition::Boxed(inner)
        | Proposition::Universal { body: inner, .. } => {
            if !is_trivial_drop_proposition(inner) {
                drop_proposition_bounded(inner, depth - 1);
                if !is_trivial_drop_proposition(inner) {
                    *inner.as_mut() = Proposition::Truth;
                }
            }
        }
        crate::proposition_atomic_pattern!() => {}
    }
}

#[cold]
fn drop_proposition_iterative(root: &mut Proposition) {
    fn take_children(node: &mut Proposition, pending: &mut Vec<Proposition>) {
        match node {
            Proposition::Conjunction(items) | Proposition::Disjunction(items) => {
                for item in std::mem::take(items) {
                    if !is_atomic_proposition(&item) {
                        pending.push(item);
                    }
                }
            }
            Proposition::Implication {
                premise,
                conclusion,
            } => {
                if !is_atomic_proposition(premise) {
                    pending.push(std::mem::replace(premise.as_mut(), Proposition::Truth));
                }
                if !is_atomic_proposition(conclusion) {
                    pending.push(std::mem::replace(conclusion.as_mut(), Proposition::Truth));
                }
            }
            Proposition::IsMere(inner)
            | Proposition::Squash(inner)
            | Proposition::Boxed(inner)
            | Proposition::Universal { body: inner, .. } => {
                if !is_atomic_proposition(inner) {
                    pending.push(std::mem::replace(inner.as_mut(), Proposition::Truth));
                }
            }
            crate::proposition_atomic_pattern!() => {}
        }
    }

    let mut drain = |pending: &mut Vec<Proposition>| {
        take_children(root, pending);
        while let Some(mut node) = pending.pop() {
            take_children(&mut node, pending);
        }
        if pending.capacity() > 1024 {
            pending.shrink_to(256);
        }
    };
    let used_tls = PROPOSITION_DROP_STACK
        .try_with(|cell| {
            if let Ok(mut stack) = cell.try_borrow_mut() {
                drain(&mut stack);
                true
            } else {
                false
            }
        })
        .unwrap_or(false);
    if !used_tls {
        let mut pending = Vec::new();
        drain(&mut pending);
    }
}

impl Drop for Proposition {
    #[inline]
    fn drop(&mut self) {
        match self {
            Proposition::Conjunction(items) | Proposition::Disjunction(items) => {
                if items.iter().any(|item| !is_trivial_drop_proposition(item)) {
                    drop_proposition_bounded(self, INLINE_PROP_DEPTH);
                }
            }
            Proposition::Implication {
                premise,
                conclusion,
            } => {
                if !is_trivial_drop_proposition(premise) || !is_trivial_drop_proposition(conclusion)
                {
                    drop_proposition_bounded(self, INLINE_PROP_DEPTH);
                }
            }
            Proposition::IsMere(inner)
            | Proposition::Squash(inner)
            | Proposition::Boxed(inner)
            | Proposition::Universal { body: inner, .. } => {
                if !is_trivial_drop_proposition(inner) {
                    drop_proposition_bounded(self, INLINE_PROP_DEPTH);
                }
            }
            crate::proposition_atomic_pattern!() => {}
        }
    }
}

enum CloneWork<'source> {
    Enter(&'source Proposition),
    Conjunction(usize),
    Disjunction(usize),
    Implication,
    IsMere,
    Squash,
    Boxed,
    Universal(crate::StructuralTypeId, crate::PlaceId),
}

fn clone_atomic(proposition: &Proposition) -> Proposition {
    use Proposition::*;
    match proposition {
        Truth => Truth,
        Falsehood => Falsehood,
        CpuSupports(feature) => CpuSupports(*feature),
        Atom(identity) => Atom(*identity),
        Equal(left, right) => Equal(left.clone(), right.clone()),
        LessThan(left, right) => LessThan(left.clone(), right.clone()),
        LessOrEqual(left, right) => LessOrEqual(left.clone(), right.clone()),
        IntegerMathEqual(left, right) => IntegerMathEqual(left.clone(), right.clone()),
        IntegerMathLessThan(left, right) => IntegerMathLessThan(left.clone(), right.clone()),
        IntegerMathLessOrEqual(left, right) => IntegerMathLessOrEqual(left.clone(), right.clone()),
        IeeeFloatComparison {
            kind,
            format,
            left,
            right,
        } => IeeeFloatComparison {
            kind: *kind,
            format: *format,
            left: left.clone(),
            right: right.clone(),
        },
        ScalarIeeeFloatComparison {
            kind,
            format,
            left,
            right,
        } => ScalarIeeeFloatComparison {
            kind: *kind,
            format: *format,
            left: left.clone(),
            right: right.clone(),
        },
        StructuralCaseMembership { subject, case } => StructuralCaseMembership {
            subject: subject.clone(),
            case: *case,
        },
        ContentConservation(conservation) => ContentConservation(conservation.clone()),
        DeclarationIdentity(clause) => DeclarationIdentity(clause.clone()),
        FloatIntegerConversion(clause) => FloatIntegerConversion(clause.clone()),
        IeeeFloatIntegerExact { source, target } => IeeeFloatIntegerExact {
            source: source.clone(),
            target: *target,
        },
        IntegerIeeeFloatExact { source, target } => IntegerIeeeFloatExact {
            source: source.clone(),
            target: *target,
        },
        PortWritten { port, byte } => PortWritten {
            port: port.clone(),
            byte: byte.clone(),
        },
        ModelSpecificWritten { index, value } => ModelSpecificWritten {
            index: index.clone(),
            value: value.clone(),
        },
        Conjunction(_)
        | Disjunction(_)
        | Implication { .. }
        | IsMere(_)
        | Squash(_)
        | Boxed(_)
        | Universal { .. } => {
            unreachable!("the logical clone continuation owns these children")
        }
    }
}

fn clone_proposition_bounded(proposition: &Proposition, depth: u8) -> Proposition {
    use Proposition::*;
    if depth == 0 {
        return clone_proposition_iterative(proposition);
    }
    match proposition {
        Conjunction(children) => Conjunction(
            children
                .iter()
                .map(|child| clone_proposition_bounded(child, depth - 1))
                .collect(),
        ),
        Disjunction(children) => Disjunction(
            children
                .iter()
                .map(|child| clone_proposition_bounded(child, depth - 1))
                .collect(),
        ),
        Implication {
            premise,
            conclusion,
        } => Implication {
            premise: Box::new(clone_proposition_bounded(premise, depth - 1)),
            conclusion: Box::new(clone_proposition_bounded(conclusion, depth - 1)),
        },
        IsMere(inner) => IsMere(Box::new(clone_proposition_bounded(inner, depth - 1))),
        Squash(inner) => Squash(Box::new(clone_proposition_bounded(inner, depth - 1))),
        Boxed(inner) => Boxed(Box::new(clone_proposition_bounded(inner, depth - 1))),
        Universal {
            carrier,
            binder,
            body,
        } => Universal {
            carrier: *carrier,
            binder: *binder,
            body: Box::new(clone_proposition_bounded(body, depth - 1)),
        },
        crate::proposition_atomic_pattern!() => clone_atomic(proposition),
    }
}

#[cold]
fn clone_proposition_iterative(root: &Proposition) -> Proposition {
    use Proposition::*;
    let mut pending = vec![CloneWork::Enter(root)];
    let mut values = Vec::new();
    while let Some(work) = pending.pop() {
        let value = match work {
            CloneWork::Enter(proposition) => match proposition {
                Conjunction(children) => {
                    pending.push(CloneWork::Conjunction(children.len()));
                    pending.extend(children.iter().rev().map(CloneWork::Enter));
                    continue;
                }
                Disjunction(children) => {
                    pending.push(CloneWork::Disjunction(children.len()));
                    pending.extend(children.iter().rev().map(CloneWork::Enter));
                    continue;
                }
                Implication {
                    premise,
                    conclusion,
                } => {
                    pending.push(CloneWork::Implication);
                    pending.push(CloneWork::Enter(conclusion));
                    pending.push(CloneWork::Enter(premise));
                    continue;
                }
                IsMere(inner) => {
                    pending.push(CloneWork::IsMere);
                    pending.push(CloneWork::Enter(inner));
                    continue;
                }
                Squash(inner) => {
                    pending.push(CloneWork::Squash);
                    pending.push(CloneWork::Enter(inner));
                    continue;
                }
                Boxed(inner) => {
                    pending.push(CloneWork::Boxed);
                    pending.push(CloneWork::Enter(inner));
                    continue;
                }
                Universal {
                    carrier,
                    binder,
                    body,
                } => {
                    pending.push(CloneWork::Universal(*carrier, *binder));
                    pending.push(CloneWork::Enter(body));
                    continue;
                }
                crate::proposition_atomic_pattern!() => clone_atomic(proposition),
            },
            CloneWork::Conjunction(count) => {
                let children = values.split_off(values.len() - count);
                Conjunction(children)
            }
            CloneWork::Disjunction(count) => {
                let children = values.split_off(values.len() - count);
                Disjunction(children)
            }
            CloneWork::Implication => {
                let conclusion = values.pop().expect("one cloned conclusion");
                let premise = values.pop().expect("one cloned premise");
                Implication {
                    premise: Box::new(premise),
                    conclusion: Box::new(conclusion),
                }
            }
            CloneWork::IsMere => {
                let inner = values.pop().expect("one cloned mere proposition");
                IsMere(Box::new(inner))
            }
            CloneWork::Squash => {
                let inner = values.pop().expect("one cloned squashed proposition");
                Squash(Box::new(inner))
            }
            CloneWork::Boxed => {
                let inner = values.pop().expect("one cloned boxed proposition");
                Boxed(Box::new(inner))
            }
            CloneWork::Universal(carrier, binder) => {
                let body = values.pop().expect("one cloned quantified body");
                Universal {
                    carrier,
                    binder,
                    body: Box::new(body),
                }
            }
        };
        values.push(value);
    }
    assert_eq!(values.len(), 1, "one complete owned proposition");
    values.pop().expect("one complete owned proposition")
}

impl Clone for Proposition {
    #[inline]
    fn clone(&self) -> Self {
        clone_proposition_bounded(self, INLINE_PROP_DEPTH)
    }
}

fn eq_proposition_bounded(left: &Proposition, right: &Proposition, depth: u8) -> bool {
    use Proposition::*;
    if std::ptr::eq(left, right) {
        return true;
    }
    if std::mem::discriminant(left) != std::mem::discriminant(right) {
        return false;
    }
    if depth == 0 {
        return eq_proposition_iterative(left, right);
    }
    match (left, right) {
        (Truth, Truth) | (Falsehood, Falsehood) => true,
        (CpuSupports(a), CpuSupports(b)) => a == b,
        (Atom(a), Atom(b)) => a == b,
        (Equal(a, b), Equal(c, d))
        | (LessThan(a, b), LessThan(c, d))
        | (LessOrEqual(a, b), LessOrEqual(c, d)) => a == c && b == d,
        (IntegerMathEqual(a, b), IntegerMathEqual(c, d))
        | (IntegerMathLessThan(a, b), IntegerMathLessThan(c, d))
        | (IntegerMathLessOrEqual(a, b), IntegerMathLessOrEqual(c, d)) => a == c && b == d,
        (
            IeeeFloatComparison {
                kind,
                format,
                left: a,
                right: b,
            },
            IeeeFloatComparison {
                kind: other_kind,
                format: other_format,
                left: c,
                right: d,
            },
        ) => kind == other_kind && format == other_format && a == c && b == d,
        (
            ScalarIeeeFloatComparison {
                kind,
                format,
                left: a,
                right: b,
            },
            ScalarIeeeFloatComparison {
                kind: other_kind,
                format: other_format,
                left: c,
                right: d,
            },
        ) => kind == other_kind && format == other_format && a == c && b == d,
        (
            StructuralCaseMembership { subject, case },
            StructuralCaseMembership {
                subject: other_subject,
                case: other_case,
            },
        ) => subject == other_subject && case == other_case,
        (Conjunction(a), Conjunction(b)) | (Disjunction(a), Disjunction(b)) => {
            a.len() == b.len()
                && a.iter()
                    .zip(b)
                    .all(|(x, y)| eq_proposition_bounded(x, y, depth - 1))
        }
        (
            Implication {
                premise: a,
                conclusion: b,
            },
            Implication {
                premise: c,
                conclusion: d,
            },
        ) => eq_proposition_bounded(a, c, depth - 1) && eq_proposition_bounded(b, d, depth - 1),
        (ContentConservation(a), ContentConservation(b)) => a == b,
        (DeclarationIdentity(a), DeclarationIdentity(b)) => a == b,
        (IsMere(a), IsMere(b)) | (Squash(a), Squash(b)) | (Boxed(a), Boxed(b)) => {
            eq_proposition_bounded(a, b, depth - 1)
        }
        (
            Universal {
                carrier,
                binder,
                body: a,
            },
            Universal {
                carrier: other_carrier,
                binder: other_binder,
                body: b,
            },
        ) => {
            carrier == other_carrier
                && binder == other_binder
                && eq_proposition_bounded(a, b, depth - 1)
        }
        (FloatIntegerConversion(a), FloatIntegerConversion(b)) => a == b,
        (
            IeeeFloatIntegerExact {
                source: a,
                target: at,
            },
            IeeeFloatIntegerExact {
                source: b,
                target: bt,
            },
        ) => a == b && at == bt,
        (
            IntegerIeeeFloatExact {
                source: a,
                target: at,
            },
            IntegerIeeeFloatExact {
                source: b,
                target: bt,
            },
        ) => a == b && at == bt,
        (PortWritten { port: a, byte: b }, PortWritten { port: c, byte: d }) => a == c && b == d,
        (
            ModelSpecificWritten { index: a, value: b },
            ModelSpecificWritten { index: c, value: d },
        ) => a == c && b == d,
        _ => false,
    }
}

impl PartialEq for Proposition {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        if std::ptr::eq(self, other) {
            return true;
        }
        if std::mem::discriminant(self) != std::mem::discriminant(other) {
            return false;
        }
        eq_proposition_bounded(self, other, INLINE_PROP_DEPTH)
    }
}

#[cold]
fn eq_proposition_iterative(left: &Proposition, right: &Proposition) -> bool {
    use Proposition::*;
    let mut pending = Vec::new();
    let mut current = (left, right);
    loop {
        let (left, right) = current;
        let equal = match left {
            Truth => matches!(right, Truth),
            Falsehood => matches!(right, Falsehood),
            CpuSupports(a) => matches!(right, CpuSupports(b) if a == b),
            Atom(a) => matches!(right, Atom(b) if a == b),
            Equal(a, b) => matches!(right, Equal(c, d) if a == c && b == d),
            LessThan(a, b) => matches!(right, LessThan(c, d) if a == c && b == d),
            LessOrEqual(a, b) => matches!(right, LessOrEqual(c, d) if a == c && b == d),
            IntegerMathEqual(a, b) => {
                matches!(right, IntegerMathEqual(c, d) if a == c && b == d)
            }
            IntegerMathLessThan(a, b) => {
                matches!(right, IntegerMathLessThan(c, d) if a == c && b == d)
            }
            IntegerMathLessOrEqual(a, b) => {
                matches!(right, IntegerMathLessOrEqual(c, d) if a == c && b == d)
            }
            IeeeFloatComparison {
                kind,
                format,
                left: a,
                right: b,
            } => matches!(right,
                    IeeeFloatComparison { kind: other_kind, format: other_format, left: c, right: d }
                        if kind == other_kind && format == other_format && a == c && b == d),
            ScalarIeeeFloatComparison {
                kind,
                format,
                left: a,
                right: b,
            } => matches!(right,
                    ScalarIeeeFloatComparison { kind: other_kind, format: other_format, left: c, right: d }
                        if kind == other_kind && format == other_format && a == c && b == d),
            StructuralCaseMembership { subject, case } => matches!(right,
                    StructuralCaseMembership { subject: other_subject, case: other_case }
                        if subject == other_subject && case == other_case),
            Conjunction(a) => {
                let Conjunction(b) = right else {
                    return false;
                };
                if a.len() != b.len() {
                    return false;
                }
                pending.extend(a.iter().zip(b).rev());
                true
            }
            Disjunction(a) => {
                let Disjunction(b) = right else {
                    return false;
                };
                if a.len() != b.len() {
                    return false;
                }
                pending.extend(a.iter().zip(b).rev());
                true
            }
            Implication {
                premise: a,
                conclusion: b,
            } => {
                let Implication {
                    premise: c,
                    conclusion: d,
                } = right
                else {
                    return false;
                };
                pending.push((b, d));
                pending.push((a, c));
                true
            }
            ContentConservation(a) => matches!(right, ContentConservation(b) if a == b),
            DeclarationIdentity(a) => matches!(right, DeclarationIdentity(b) if a == b),
            IsMere(a) => {
                let IsMere(b) = right else {
                    return false;
                };
                pending.push((a, b));
                true
            }
            Squash(a) => {
                let Squash(b) = right else {
                    return false;
                };
                pending.push((a, b));
                true
            }
            Boxed(a) => {
                let Boxed(b) = right else {
                    return false;
                };
                pending.push((a, b));
                true
            }
            Universal {
                carrier,
                binder,
                body: a,
            } => {
                let Universal {
                    carrier: other_carrier,
                    binder: other_binder,
                    body: b,
                } = right
                else {
                    return false;
                };
                if carrier != other_carrier || binder != other_binder {
                    return false;
                }
                pending.push((a, b));
                true
            }
            FloatIntegerConversion(a) => {
                matches!(right, FloatIntegerConversion(b) if a == b)
            }
            IeeeFloatIntegerExact {
                source: a,
                target: at,
            } => {
                matches!(right, IeeeFloatIntegerExact { source: b, target: bt } if a == b && at == bt)
            }
            IntegerIeeeFloatExact {
                source: a,
                target: at,
            } => {
                matches!(right, IntegerIeeeFloatExact { source: b, target: bt } if a == b && at == bt)
            }
            PortWritten { port: a, byte: b } => {
                matches!(right, PortWritten { port: c, byte: d } if a == c && b == d)
            }
            ModelSpecificWritten { index: a, value: b } => {
                matches!(right, ModelSpecificWritten { index: c, value: d } if a == c && b == d)
            }
        };
        if !equal {
            return false;
        }
        match pending.pop() {
            Some(pair) => current = pair,
            None => return true,
        }
    }
}

impl Eq for Proposition {}

enum PropCmpStep<'a> {
    Prop(&'a Proposition, &'a Proposition),
    Order(std::cmp::Ordering),
}

// @Volatile: variant ranks define `Ord` for `Proposition` (used in canonical
// sorting and deduplication); new variants append at the end (`CpuSupports = 26`).
const fn proposition_rank(proposition: &Proposition) -> u8 {
    use Proposition::*;
    match proposition {
        Truth => 0,
        Falsehood => 1,
        CpuSupports(_) => 26,
        Atom(_) => 2,
        Equal(_, _) => 3,
        LessThan(_, _) => 4,
        LessOrEqual(_, _) => 5,
        IntegerMathEqual(_, _) => 6,
        IntegerMathLessThan(_, _) => 7,
        IntegerMathLessOrEqual(_, _) => 8,
        IeeeFloatComparison { .. } => 9,
        ScalarIeeeFloatComparison { .. } => 10,
        StructuralCaseMembership { .. } => 11,
        Conjunction(_) => 12,
        Disjunction(_) => 13,
        Implication { .. } => 14,
        ContentConservation(_) => 15,
        FloatIntegerConversion(_) => 16,
        IeeeFloatIntegerExact { .. } => 17,
        IntegerIeeeFloatExact { .. } => 18,
        DeclarationIdentity(_) => 19,
        IsMere(_) => 20,
        Squash(_) => 21,
        Boxed(_) => 22,
        Universal { .. } => 23,
        PortWritten { .. } => 24,
        ModelSpecificWritten { .. } => 25,
    }
}

fn cmp_atomic(left: &Proposition, right: &Proposition) -> std::cmp::Ordering {
    use Proposition::*;
    use std::cmp::Ordering;
    match (left, right) {
        (Truth, Truth) | (Falsehood, Falsehood) => Ordering::Equal,
        (CpuSupports(a), CpuSupports(b)) => a.cmp(b),
        (Atom(a), Atom(b)) => a.cmp(b),
        (Equal(a1, b1), Equal(a2, b2))
        | (LessThan(a1, b1), LessThan(a2, b2))
        | (LessOrEqual(a1, b1), LessOrEqual(a2, b2)) => a1.cmp(a2).then_with(|| b1.cmp(b2)),
        (IntegerMathEqual(a1, b1), IntegerMathEqual(a2, b2))
        | (IntegerMathLessThan(a1, b1), IntegerMathLessThan(a2, b2))
        | (IntegerMathLessOrEqual(a1, b1), IntegerMathLessOrEqual(a2, b2)) => {
            a1.cmp(a2).then_with(|| b1.cmp(b2))
        }
        (
            IeeeFloatComparison {
                kind: k1,
                format: f1,
                left: l1,
                right: r1,
            },
            IeeeFloatComparison {
                kind: k2,
                format: f2,
                left: l2,
                right: r2,
            },
        ) => k1
            .cmp(k2)
            .then_with(|| f1.cmp(f2))
            .then_with(|| l1.cmp(l2))
            .then_with(|| r1.cmp(r2)),
        (
            ScalarIeeeFloatComparison {
                kind: k1,
                format: f1,
                left: l1,
                right: r1,
            },
            ScalarIeeeFloatComparison {
                kind: k2,
                format: f2,
                left: l2,
                right: r2,
            },
        ) => k1
            .cmp(k2)
            .then_with(|| f1.cmp(f2))
            .then_with(|| l1.cmp(l2))
            .then_with(|| r1.cmp(r2)),
        (
            StructuralCaseMembership {
                subject: s1,
                case: c1,
            },
            StructuralCaseMembership {
                subject: s2,
                case: c2,
            },
        ) => s1.cmp(s2).then_with(|| c1.cmp(c2)),
        (ContentConservation(a), ContentConservation(b)) => a.cmp(b),
        (FloatIntegerConversion(a), FloatIntegerConversion(b)) => a.cmp(b),
        (
            IeeeFloatIntegerExact {
                source: s1,
                target: t1,
            },
            IeeeFloatIntegerExact {
                source: s2,
                target: t2,
            },
        ) => s1.cmp(s2).then_with(|| t1.cmp(t2)),
        (
            IntegerIeeeFloatExact {
                source: s1,
                target: t1,
            },
            IntegerIeeeFloatExact {
                source: s2,
                target: t2,
            },
        ) => s1.cmp(s2).then_with(|| t1.cmp(t2)),
        (DeclarationIdentity(a), DeclarationIdentity(b)) => a.cmp(b),
        (PortWritten { port: p1, byte: b1 }, PortWritten { port: p2, byte: b2 }) => {
            p1.cmp(p2).then_with(|| b1.cmp(b2))
        }
        (
            ModelSpecificWritten {
                index: i1,
                value: v1,
            },
            ModelSpecificWritten {
                index: i2,
                value: v2,
            },
        ) => i1.cmp(i2).then_with(|| v1.cmp(v2)),
        _ => unreachable!("matching ranks have identical variants"),
    }
}

fn cmp_proposition_bounded(
    left: &Proposition,
    right: &Proposition,
    depth: u8,
) -> std::cmp::Ordering {
    use Proposition::*;
    use std::cmp::Ordering;
    if std::ptr::eq(left, right) {
        return Ordering::Equal;
    }
    if depth == 0 {
        return cmp_proposition_iterative(left, right);
    }
    let rank = proposition_rank(left).cmp(&proposition_rank(right));
    if rank != Ordering::Equal {
        return rank;
    }
    match (left, right) {
        (Conjunction(a), Conjunction(b)) | (Disjunction(a), Disjunction(b)) => {
            for (left_child, right_child) in a.iter().zip(b) {
                let order = cmp_proposition_bounded(left_child, right_child, depth - 1);
                if order != Ordering::Equal {
                    return order;
                }
            }
            a.len().cmp(&b.len())
        }
        (
            Implication {
                premise: p1,
                conclusion: c1,
            },
            Implication {
                premise: p2,
                conclusion: c2,
            },
        ) => {
            let order = cmp_proposition_bounded(p1.as_ref(), p2.as_ref(), depth - 1);
            if order != Ordering::Equal {
                return order;
            }
            cmp_proposition_bounded(c1.as_ref(), c2.as_ref(), depth - 1)
        }
        (IsMere(a), IsMere(b)) | (Squash(a), Squash(b)) | (Boxed(a), Boxed(b)) => {
            cmp_proposition_bounded(a.as_ref(), b.as_ref(), depth - 1)
        }
        (
            Universal {
                carrier: c1,
                binder: b1,
                body: body1,
            },
            Universal {
                carrier: c2,
                binder: b2,
                body: body2,
            },
        ) => c1
            .cmp(c2)
            .then_with(|| b1.cmp(b2))
            .then_with(|| cmp_proposition_bounded(body1.as_ref(), body2.as_ref(), depth - 1)),
        _ => cmp_atomic(left, right),
    }
}

#[cold]
fn cmp_proposition_iterative(left: &Proposition, right: &Proposition) -> std::cmp::Ordering {
    use Proposition::*;
    use std::cmp::Ordering;
    let mut pending = Vec::new();
    let mut current = PropCmpStep::Prop(left, right);
    loop {
        let (left, right) = match current {
            PropCmpStep::Order(Ordering::Equal) => match pending.pop() {
                Some(next) => {
                    current = next;
                    continue;
                }
                None => return Ordering::Equal,
            },
            PropCmpStep::Order(order) => return order,
            PropCmpStep::Prop(left, right) => (left, right),
        };
        if std::ptr::eq(left, right) {
            match pending.pop() {
                Some(next) => {
                    current = next;
                    continue;
                }
                None => return Ordering::Equal,
            }
        }
        let rank = proposition_rank(left).cmp(&proposition_rank(right));
        if rank != Ordering::Equal {
            return rank;
        }
        let order = match (left, right) {
            (Conjunction(a), Conjunction(b)) | (Disjunction(a), Disjunction(b)) => {
                pending.push(PropCmpStep::Order(a.len().cmp(&b.len())));
                pending.extend(a.iter().zip(b).rev().map(|(x, y)| PropCmpStep::Prop(x, y)));
                Ordering::Equal
            }
            (
                Implication {
                    premise: p1,
                    conclusion: c1,
                },
                Implication {
                    premise: p2,
                    conclusion: c2,
                },
            ) => {
                pending.push(PropCmpStep::Prop(c1.as_ref(), c2.as_ref()));
                current = PropCmpStep::Prop(p1.as_ref(), p2.as_ref());
                continue;
            }
            (IsMere(a), IsMere(b)) | (Squash(a), Squash(b)) | (Boxed(a), Boxed(b)) => {
                current = PropCmpStep::Prop(a.as_ref(), b.as_ref());
                continue;
            }
            (
                Universal {
                    carrier: c1,
                    binder: b1,
                    body: body1,
                },
                Universal {
                    carrier: c2,
                    binder: b2,
                    body: body2,
                },
            ) => {
                let head = c1.cmp(c2).then_with(|| b1.cmp(b2));
                if head != Ordering::Equal {
                    head
                } else {
                    current = PropCmpStep::Prop(body1.as_ref(), body2.as_ref());
                    continue;
                }
            }
            _ => cmp_atomic(left, right),
        };
        if order != Ordering::Equal {
            return order;
        }
        match pending.pop() {
            Some(next) => current = next,
            None => return Ordering::Equal,
        }
    }
}

impl PartialOrd for Proposition {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Proposition {
    #[inline]
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        cmp_proposition_bounded(self, other, INLINE_PROP_DEPTH)
    }
}

fn hash_atomic<H: std::hash::Hasher>(proposition: &Proposition, state: &mut H) {
    use Proposition::*;
    use std::hash::Hash;
    match proposition {
        Truth | Falsehood => {}
        CpuSupports(feature) => feature.hash(state),
        Atom(identity) => identity.hash(state),
        DeclarationIdentity(clause) => clause.hash(state),
        FloatIntegerConversion(clause) => clause.hash(state),
        IeeeFloatIntegerExact { source, target } => {
            source.hash(state);
            target.hash(state);
        }
        IntegerIeeeFloatExact { source, target } => {
            source.hash(state);
            target.hash(state);
        }
        Equal(left, right) | LessThan(left, right) | LessOrEqual(left, right) => {
            left.hash(state);
            right.hash(state);
        }
        IntegerMathEqual(left, right)
        | IntegerMathLessThan(left, right)
        | IntegerMathLessOrEqual(left, right) => {
            left.hash(state);
            right.hash(state);
        }
        IeeeFloatComparison {
            kind,
            format,
            left,
            right,
        } => {
            kind.hash(state);
            format.hash(state);
            left.hash(state);
            right.hash(state);
        }
        ScalarIeeeFloatComparison {
            kind,
            format,
            left,
            right,
        } => {
            kind.hash(state);
            format.hash(state);
            left.hash(state);
            right.hash(state);
        }
        StructuralCaseMembership { subject, case } => {
            subject.hash(state);
            case.hash(state);
        }
        ContentConservation(conservation) => conservation.hash(state),
        PortWritten { port, byte } => {
            port.hash(state);
            byte.hash(state);
        }
        ModelSpecificWritten { index, value } => {
            index.hash(state);
            value.hash(state);
        }
        Conjunction(_)
        | Disjunction(_)
        | Implication { .. }
        | IsMere(_)
        | Squash(_)
        | Boxed(_)
        | Universal { .. } => unreachable!("recursive variants handled by caller"),
    }
}

fn hash_proposition_bounded<H: std::hash::Hasher>(
    proposition: &Proposition,
    depth: u8,
    state: &mut H,
) {
    use Proposition::*;
    use std::hash::Hash;
    if depth == 0 {
        hash_proposition_iterative(proposition, state);
        return;
    }
    std::mem::discriminant(proposition).hash(state);
    match proposition {
        IsMere(inner) | Squash(inner) | Boxed(inner) => {
            hash_proposition_bounded(inner.as_ref(), depth - 1, state);
        }
        Universal {
            carrier,
            binder,
            body,
        } => {
            carrier.hash(state);
            binder.hash(state);
            hash_proposition_bounded(body.as_ref(), depth - 1, state);
        }
        Conjunction(children) | Disjunction(children) => {
            hash_member_count(children.len(), state);
            for child in children {
                hash_proposition_bounded(child, depth - 1, state);
            }
        }
        Implication {
            premise,
            conclusion,
        } => {
            hash_proposition_bounded(premise.as_ref(), depth - 1, state);
            hash_proposition_bounded(conclusion.as_ref(), depth - 1, state);
        }
        crate::proposition_atomic_pattern!() => hash_atomic(proposition, state),
    }
}

#[cold]
fn hash_proposition_iterative<H: std::hash::Hasher>(root: &Proposition, state: &mut H) {
    use Proposition::*;
    use std::hash::Hash;
    let mut pending = Vec::new();
    let mut current = root;
    loop {
        std::mem::discriminant(current).hash(state);
        match current {
            IsMere(inner) | Squash(inner) | Boxed(inner) => {
                current = inner.as_ref();
                continue;
            }
            Universal {
                carrier,
                binder,
                body,
            } => {
                carrier.hash(state);
                binder.hash(state);
                current = body.as_ref();
                continue;
            }
            Conjunction(children) | Disjunction(children) => {
                hash_member_count(children.len(), state);
                pending.extend(children.iter().rev());
            }
            Implication {
                premise,
                conclusion,
            } => {
                pending.push(conclusion.as_ref());
                current = premise.as_ref();
                continue;
            }
            crate::proposition_atomic_pattern!() => hash_atomic(current, state),
        }
        match pending.pop() {
            Some(next) => current = next,
            None => return,
        }
    }
}

impl std::hash::Hash for Proposition {
    #[inline]
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        hash_proposition_bounded(self, INLINE_PROP_DEPTH, state);
    }
}

// Match derived `Vec<T>` length-prefix hashing without constructing children.
fn hash_member_count<H: std::hash::Hasher>(count: usize, state: &mut H) {
    use std::hash::Hash;
    vec![(); count].hash(state);
}
