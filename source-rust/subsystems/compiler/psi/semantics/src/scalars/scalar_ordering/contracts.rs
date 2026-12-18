// Extracts `u64` ordering relations (`=`, `<`, `<=`) from entry/call contract propositions for `scalar_ordering`.

use super::{Relation, Term};
use semantic_vocabulary::{
    IntegerSign, IntegerType, IntegerValue, Proposition, ScalarTerm, ScalarType,
};

fn index(term: &ScalarTerm) -> Option<Term> {
    let integer = IntegerType::new(IntegerSign::Unsigned, 64).ok()?;
    match term {
        ScalarTerm::Value { id, scalar_type } if *scalar_type == ScalarType::Integer(integer) => {
            Some(Term::Value(*id))
        }
        ScalarTerm::Integer {
            scalar_type,
            value: IntegerValue::Unsigned(value),
        } if *scalar_type == integer => u64::try_from(*value).ok().map(Term::Unsigned),
        _ => None,
    }
}

pub(crate) fn relations(propositions: &[Proposition]) -> Vec<Relation> {
    let mut pending = propositions.iter().collect::<Vec<_>>();
    let mut result = Vec::new();
    while let Some(proposition) = pending.pop() {
        let (left, right, strict, equality) = match proposition {
            Proposition::Conjunction(children) => {
                pending.extend(children);
                continue;
            }
            Proposition::Equal(left, right) => (left, right, false, true),
            Proposition::LessThan(left, right) => (left, right, true, false),
            Proposition::LessOrEqual(left, right) => (left, right, false, false),
            _ => continue,
        };
        let (Some(left), Some(right)) = (index(left), index(right)) else {
            continue;
        };
        result.push(Relation {
            left,
            right,
            strict,
        });
        if equality {
            result.push(Relation {
                left: right,
                right: left,
                strict: false,
            });
        }
    }
    result
}
