// Support module for `numerics`: evaluates postfix exact-integer interval recipes
// (`IntegerBoundStep`) over `BigInt` bounds and caller-supplied observations.

use bignum::BigInt;

#[derive(Debug, Clone, PartialEq, Eq, Default, record_storage::Record)]
pub enum IntegerBoundStep<Observation> {
    #[default]
    Missing,
    Bounds {
        low: BigInt,
        high: BigInt,
    },
    Observation(Observation),
    Add,
    Subtract,
    Multiply,
    Union,
    Interval,
    Intersect,
    /// The possible integer indicators (zero or one) of a comparison.
    Equal,
    LessThan,
}

const INLINE_BOUND_STACK: usize = 8;

struct InlineBoundStack {
    inline: [Option<(BigInt, BigInt)>; INLINE_BOUND_STACK], // Stack-allocated fast path avoiding heap allocation for recipes of depth <= 8.
    inline_len: usize, // Active count in `inline`; always <= `INLINE_BOUND_STACK`.
    overflow: Vec<(BigInt, BigInt)>, // Spilled elements above depth 8; popped before `inline`.
}

impl InlineBoundStack {
    fn new() -> Self {
        Self {
            inline: [const { None }; INLINE_BOUND_STACK],
            inline_len: 0,
            overflow: Vec::new(),
        }
    }

    fn len(&self) -> usize {
        self.inline_len + self.overflow.len()
    }

    fn push(&mut self, value: (BigInt, BigInt)) {
        if self.inline_len < INLINE_BOUND_STACK && self.overflow.is_empty() {
            self.inline[self.inline_len] = Some(value);
            self.inline_len += 1;
        } else {
            self.overflow.push(value);
        }
    }

    fn pop(&mut self) -> Option<(BigInt, BigInt)> {
        if let Some(value) = self.overflow.pop() {
            return Some(value);
        }
        if self.inline_len == 0 {
            return None;
        }
        self.inline_len -= 1;
        self.inline[self.inline_len].take()
    }
}

pub fn evaluate<Observation>(
    steps: &[IntegerBoundStep<Observation>],
    observe: &mut impl FnMut(&Observation) -> Result<BigInt, String>,
) -> Result<(BigInt, BigInt), String> {
    if steps.is_empty() {
        return Err("integer range recipe does not produce one value".to_owned());
    }
    if let [single] = steps {
        return match single {
            IntegerBoundStep::Missing => Err("missing integer bound step".to_owned()),
            IntegerBoundStep::Bounds { low, high } => {
                if low > high {
                    return Err("inverted captured integer bounds".to_owned());
                }
                Ok((low.clone(), high.clone()))
            }
            IntegerBoundStep::Observation(observation) => {
                let value = observe(observation)?;
                Ok((value.clone(), value))
            }
            IntegerBoundStep::Add
            | IntegerBoundStep::Subtract
            | IntegerBoundStep::Multiply
            | IntegerBoundStep::Union
            | IntegerBoundStep::Interval
            | IntegerBoundStep::Intersect
            | IntegerBoundStep::Equal
            | IntegerBoundStep::LessThan => Err("missing right integer bounds".to_owned()),
        };
    }
    let mut values = InlineBoundStack::new();
    for step in steps {
        match step {
            IntegerBoundStep::Missing => return Err("missing integer bound step".to_owned()),
            IntegerBoundStep::Bounds { low, high } => {
                if low > high {
                    return Err("inverted captured integer bounds".to_owned());
                }
                values.push((low.clone(), high.clone()));
            }
            IntegerBoundStep::Observation(observation) => {
                let value = observe(observation)?;
                values.push((value.clone(), value));
            }
            operation @ (IntegerBoundStep::Add
            | IntegerBoundStep::Subtract
            | IntegerBoundStep::Multiply
            | IntegerBoundStep::Union
            | IntegerBoundStep::Interval
            | IntegerBoundStep::Intersect
            | IntegerBoundStep::Equal
            | IntegerBoundStep::LessThan) => {
                let (right_low, right_high) = values
                    .pop()
                    .ok_or_else(|| "missing right integer bounds".to_owned())?;
                let (left_low, left_high) = values
                    .pop()
                    .ok_or_else(|| "missing left integer bounds".to_owned())?;
                values.push(match operation {
                    IntegerBoundStep::Equal | IntegerBoundStep::LessThan => {
                        let (always, possible) = if matches!(operation, IntegerBoundStep::Equal) {
                            (
                                left_low == left_high
                                    && left_low == right_low
                                    && right_low == right_high,
                                left_low <= right_high && right_low <= left_high,
                            )
                        } else {
                            (left_high < right_low, left_low < right_high)
                        };
                        (
                            BigInt::from_u64(u64::from(always)),
                            BigInt::from_u64(u64::from(possible)),
                        )
                    }
                    IntegerBoundStep::Add => (left_low.add(&right_low), left_high.add(&right_high)),
                    IntegerBoundStep::Subtract => {
                        (left_low.sub(&right_high), left_high.sub(&right_low))
                    }
                    IntegerBoundStep::Interval => {
                        if left_low > right_high {
                            return Err("inverted contract bounds".to_owned());
                        }
                        (left_low, right_high)
                    }
                    IntegerBoundStep::Intersect => {
                        let low = left_low.max(right_low);
                        let high = left_high.min(right_high);
                        if low > high {
                            return Err("inconsistent captured contract bounds".to_owned());
                        }
                        (low, high)
                    }
                    IntegerBoundStep::Multiply => {
                        // Point-operand fast paths avoid computing all 4 interval corners
                        // (4 BigInt multiplies) when at least one operand is a known constant.
                        let left_is_point = left_low == left_high;
                        let right_is_point = right_low == right_high;
                        if left_is_point && right_is_point {
                            let product = left_low.mul(&right_low);
                            (product.clone(), product)
                        } else if left_is_point {
                            let lower_endpoint_product = left_low.mul(&right_low);
                            let upper_endpoint_product = left_low.mul(&right_high);
                            if lower_endpoint_product <= upper_endpoint_product {
                                (lower_endpoint_product, upper_endpoint_product)
                            } else {
                                (upper_endpoint_product, lower_endpoint_product)
                            }
                        } else if right_is_point {
                            let lower_endpoint_product = left_low.mul(&right_low);
                            let upper_endpoint_product = left_high.mul(&right_low);
                            if lower_endpoint_product <= upper_endpoint_product {
                                (lower_endpoint_product, upper_endpoint_product)
                            } else {
                                (upper_endpoint_product, lower_endpoint_product)
                            }
                        } else {
                            let [c0, c1, c2, c3] = [
                                left_low.mul(&right_low),
                                left_low.mul(&right_high),
                                left_high.mul(&right_low),
                                left_high.mul(&right_high),
                            ];
                            let (min_a, max_a) = if c0 <= c1 { (c0, c1) } else { (c1, c0) };
                            let (min_b, max_b) = if c2 <= c3 { (c2, c3) } else { (c3, c2) };
                            let low = if min_a <= min_b { min_a } else { min_b };
                            let high = if max_a >= max_b { max_a } else { max_b };
                            (low, high)
                        }
                    }
                    IntegerBoundStep::Union => (left_low.min(right_low), left_high.max(right_high)),
                    IntegerBoundStep::Missing
                    | IntegerBoundStep::Bounds { .. }
                    | IntegerBoundStep::Observation(_) => {
                        return Err("invalid integer range operation".to_owned());
                    }
                });
            }
        }
    }
    if values.len() != 1 {
        return Err("integer range recipe does not produce one value".to_owned());
    }
    values
        .pop()
        .ok_or_else(|| "integer range recipe has no result".to_owned())
}

#[cfg(test)]
mod tests;
