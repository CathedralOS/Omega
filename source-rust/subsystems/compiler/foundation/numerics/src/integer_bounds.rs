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

impl<Observation> IntegerBoundStep<Observation> {
    pub fn map_observation<Mapped, Error>(
        &self,
        observe: &mut impl FnMut(&Observation) -> Result<Mapped, Error>,
    ) -> Result<IntegerBoundStep<Mapped>, Error> {
        Ok(match self {
            Self::Missing => IntegerBoundStep::Missing,
            Self::Bounds { low, high } => IntegerBoundStep::Bounds {
                low: low.clone(),
                high: high.clone(),
            },
            Self::Observation(observation) => IntegerBoundStep::Observation(observe(observation)?),
            Self::Add => IntegerBoundStep::Add,
            Self::Subtract => IntegerBoundStep::Subtract,
            Self::Multiply => IntegerBoundStep::Multiply,
            Self::Union => IntegerBoundStep::Union,
            Self::Interval => IntegerBoundStep::Interval,
            Self::Intersect => IntegerBoundStep::Intersect,
            Self::Equal => IntegerBoundStep::Equal,
            Self::LessThan => IntegerBoundStep::LessThan,
        })
    }
}

pub fn evaluate<Observation>(
    steps: &[IntegerBoundStep<Observation>],
    observe: &mut impl FnMut(&Observation) -> Result<BigInt, String>,
) -> Result<(BigInt, BigInt), String> {
    let mut values: Vec<(BigInt, BigInt)> = Vec::new();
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
            operation => {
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
                        let corners = [
                            left_low.mul(&right_low),
                            left_low.mul(&right_high),
                            left_high.mul(&right_low),
                            left_high.mul(&right_high),
                        ];
                        let low = corners
                            .iter()
                            .min()
                            .cloned()
                            .ok_or_else(|| "missing product corners".to_owned())?;
                        let high = corners
                            .iter()
                            .max()
                            .cloned()
                            .ok_or_else(|| "missing product corners".to_owned())?;
                        (low, high)
                    }
                    IntegerBoundStep::Union => (left_low.min(right_low), left_high.max(right_high)),
                    _ => return Err("invalid integer range operation".to_owned()),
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
