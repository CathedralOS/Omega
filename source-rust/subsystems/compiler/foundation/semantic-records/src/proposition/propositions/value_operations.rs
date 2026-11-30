use super::Proposition;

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

impl Clone for Proposition {
    fn clone(&self) -> Self {
        use Proposition::*;
        if !matches!(
            self,
            Conjunction(_)
                | Disjunction(_)
                | Implication { .. }
                | IsMere(_)
                | Squash(_)
                | Boxed(_)
                | Universal { .. }
        ) {
            return clone_atomic(self);
        }
        let mut pending = vec![CloneWork::Enter(self)];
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
                    _ => clone_atomic(proposition),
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
}

impl PartialEq for Proposition {
    fn eq(&self, other: &Self) -> bool {
        use Proposition::*;
        let mut pending = Vec::new();
        let mut current = (self, other);
        loop {
            let (left, right) = current;
            let equal = match left {
                Truth => matches!(right, Truth),
                Falsehood => matches!(right, Falsehood),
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
}

impl Eq for Proposition {}

impl std::hash::Hash for Proposition {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        use Proposition::*;
        let mut pending = Vec::new();
        let mut current = self;
        loop {
            std::mem::discriminant(current).hash(state);
            match current {
                Truth | Falsehood => {}
                Atom(identity) => identity.hash(state),
                DeclarationIdentity(clause) => clause.hash(state),
                IsMere(inner) | Squash(inner) | Boxed(inner) => pending.push(inner.as_ref()),
                Universal {
                    carrier,
                    binder,
                    body,
                } => {
                    carrier.hash(state);
                    binder.hash(state);
                    pending.push(body.as_ref());
                }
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
                Conjunction(children) | Disjunction(children) => {
                    hash_member_count(children.len(), state);
                    pending.extend(children.iter().rev());
                }
                Implication {
                    premise,
                    conclusion,
                } => {
                    pending.push(conclusion.as_ref());
                    pending.push(premise.as_ref());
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
            }
            match pending.pop() {
                Some(next) => current = next,
                None => return,
            }
        }
    }
}

fn hash_member_count<H: std::hash::Hasher>(count: usize, state: &mut H) {
    use std::hash::Hash;
    vec![(); count].hash(state);
}
