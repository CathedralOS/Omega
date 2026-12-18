// Compares exact-arithmetic obligation tokens and their ordered normalized operands
// between incoming and retained rows, reporting erased obligations separately from survivors.
use super::{
    Check, ExactCarrier,
    Failure::{Invalid, Unsupported},
    Value,
};

#[derive(PartialEq)]
pub(super) struct Fact {
    evidence: String, // Obligation ID plus 32-byte `AcceptedObligationFactIdentity` digest.
    operation: &'static str, // Canonical binary name (`Add(_,_)`, `Sub(_,_)`, or `Mul(_,_)`).
    arguments: Vec<Value>, // Always length 2 (immediates are appended as `Value::literal`).
}

pub(super) fn decode(name: &str, mut arguments: Vec<Value>) -> Check<Fact> {
    let (kind, fields) = name.split_once('{').ok_or(Unsupported)?;
    let (parameters, evidence) = fields
        .split_once("obligation:ObligationId(")
        .ok_or(Unsupported)?;
    let (obligation, digest) = evidence
        .strip_suffix("])}")
        .and_then(|text| text.split_once("),accepted_fact:AcceptedObligationFactIdentity(["))
        .ok_or(Unsupported)?;
    if obligation.parse::<u32>().is_err()
        || digest.split(',').count() != 32
        || digest.split(',').any(|byte| byte.parse::<u8>().is_err())
    {
        return Err(Invalid("malformed proof"));
    }
    let base = if let Some(base) = kind.strip_suffix("Immediate") {
        let immediate = parameters
            .strip_prefix("immediate:")
            .and_then(|text| text.strip_suffix(','))
            .ok_or(Unsupported)?;
        let bits = if base == "ExactMultiplyI64" {
            i64::from(immediate.parse::<i32>().map_err(|_| Unsupported)?) as u64
        } else if let Some(bits) = immediate
            .strip_prefix("Unsigned(")
            .and_then(|text| text.strip_suffix(')'))
        {
            bits.parse().map_err(|_| Unsupported)?
        } else {
            immediate
                .strip_prefix("Signed(")
                .and_then(|text| text.strip_suffix(')'))
                .and_then(|text| text.parse::<i64>().ok())
                .ok_or(Unsupported)? as u64
        };
        arguments.push(Value::literal(bits));
        base
    } else if parameters.is_empty() {
        kind
    } else {
        return Err(Unsupported);
    };
    if arguments.len() != 2 {
        return Err(Invalid("wrong exact arity"));
    }
    let operation = match base {
        "ExactSubtractI64" => "Sub(_,_)",
        "ExactAddI64" => "Add(_,_)",
        "ExactMultiplyI64" => "Mul(_,_)",
        _ => return Err(Unsupported),
    };
    Ok(Fact {
        evidence: evidence.into(),
        operation,
        arguments,
    })
}

impl Fact {
    // The witness does not identify the source carrier. These identities
    // cannot overflow for either interpretation at any integer width.
    // Equality here is equality of both inputs, never just the result.
    fn unconditional(&self) -> bool {
        let [left, right] = self.arguments.as_slice() else {
            return false;
        };
        match self.operation {
            "Add(_,_)" => left.constant() == Some(0) || right.constant() == Some(0),
            "Sub(_,_)" => right.constant() == Some(0) || left == right,
            "Mul(_,_)" => {
                matches!(left.constant(), Some(0 | 1)) || matches!(right.constant(), Some(0 | 1))
            }
            _ => false,
        }
    }

    // Every admitted fixed carrier includes 0..=127, even a signed byte.
    // Check operand intervals before combining them. Bounding only the
    // normalized low word could hide overflow in the original operation.
    fn bounded(&self, algebra: &super::Algebra) -> bool {
        let [left, right] = self.arguments.as_slice() else {
            return false;
        };
        let (Some((low, high)), Some((minimum, maximum))) =
            (algebra.masked_bounds(left), algebra.masked_bounds(right))
        else {
            return false;
        };
        let limit = i128::from(i8::MAX);
        if low < 0 || minimum < 0 || high > limit || maximum > limit {
            return false;
        }
        match self.operation {
            "Add(_,_)" => high + maximum <= limit,
            "Sub(_,_)" => low >= maximum,
            "Mul(_,_)" => high * maximum <= limit,
            _ => false,
        }
    }

    pub(super) fn evaluate(&self, algebra: &mut super::Algebra) -> Check<Value> {
        algebra.apply(self.operation, &self.arguments)
    }
}

pub(super) fn compare(mut incoming: Vec<Fact>, retained: Vec<Fact>) -> Check<[usize; 4]> {
    let count = incoming.len();
    let mut commuted = 0;
    for mut observed in retained {
        let index = if let Some(index) = incoming.iter().position(|expected| *expected == observed)
        {
            index
        } else {
            // Swapping the arguments preserves the mathematical result and
            // overflow predicate of addition and multiplication only.
            if !matches!(observed.operation, "Add(_,_)" | "Mul(_,_)") {
                return Err(Invalid("proof token or subjects differ"));
            }
            observed.arguments.reverse();
            commuted += 1;
            incoming
                .iter()
                .position(|expected| *expected == observed)
                .ok_or(Invalid("proof token or subjects differ"))?
        };
        incoming.swap_remove(index);
    }
    let discharged = incoming.iter().filter(|fact| fact.unconditional()).count();
    Ok([count, count - incoming.len(), commuted, discharged])
}

// A producer-supplied index selects one occurrence, never a set of
// interchangeable facts. Verify the complete subject before consuming it.
pub(super) fn compare_indexed(
    incoming: Vec<Fact>,
    retained: Vec<Fact>,
    origins: &[usize],
    algebra: &super::Algebra,
    carriers: &[ExactCarrier],
) -> Check<[usize; 4]> {
    if origins.len() != retained.len() {
        return Err(Invalid("wrong proof origin count"));
    }
    let count = incoming.len();
    if !carriers.is_empty() && carriers.len() != count {
        return Err(Invalid("wrong exact carrier count"));
    }
    let mut slots: Vec<_> = incoming.into_iter().map(Some).collect();
    let mut commuted = 0;
    for (&origin, mut observed) in origins.iter().zip(retained) {
        let expected = slots
            .get_mut(origin)
            .and_then(Option::take)
            .ok_or(Invalid("unknown or reused proof origin"))?;
        if observed != expected {
            if matches!(observed.operation, "Add(_,_)" | "Mul(_,_)") {
                observed.arguments.reverse();
            }
            if observed != expected {
                return Err(Invalid("proof origin or subjects differ"));
            }
            commuted += 1;
        }
    }
    let discharged = slots
        .iter()
        .enumerate()
        .filter_map(|(index, slot)| slot.as_ref().map(|fact| (index, fact)))
        .filter(|&(index, fact)| {
            fact.unconditional()
                || match carriers.get(index) {
                    None | Some(ExactCarrier::Unknown) => false,
                    Some(ExactCarrier::Fixed) => fact.bounded(algebra),
                    Some(ExactCarrier::UnsignedSum { left, right }) => {
                        fact.bounded(algebra)
                            || (fact.operation == "Add(_,_)" && left.checked_add(*right).is_some())
                    }
                    Some(ExactCarrier::UnsignedIncrement { headroom }) => {
                        fact.bounded(algebra)
                            || (fact.operation == "Add(_,_)"
                                && fact.arguments[1]
                                    .constant()
                                    .is_some_and(|amount| amount <= *headroom))
                    }
                    Some(ExactCarrier::UnsignedWord { floor }) => {
                        fact.bounded(algebra)
                            || (fact.operation == "Sub(_,_)"
                                && fact.arguments[1]
                                    .constant()
                                    .is_some_and(|amount| amount <= *floor))
                    }
                }
        })
        .count();
    Ok([count, origins.len(), commuted, discharged])
}
