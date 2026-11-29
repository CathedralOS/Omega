//! Project the owned occurrences on either side of a conservation law.
use super::{Bounds, Checked, Flow, Record, Term, checked};
use crate::content_transformations::partition::{Failure, intervals::Interval};
use semantic_vocabulary::{ContentProjectionExpression, ContentProjectionScalar, IntegerValue};
use std::cmp::Ordering;
use terminal_psi::TerminalModule;

pub(super) enum Measurements<'a> {
    Intervals {
        endpoints: &'a (ContentProjectionScalar, ContentProjectionScalar),
        values: Vec<Interval>,
    },
    Quantities {
        magnitude: &'a ContentProjectionScalar,
        values: Vec<Term>,
    },
}

impl<'a> Measurements<'a> {
    pub(super) fn new(projection: &'a ContentProjectionExpression) -> Checked<Self> {
        match projection {
            ContentProjectionExpression::IntervalSet(intervals) => {
                let [endpoints] = intervals.as_slice() else {
                    return Err("partition requires a single interval per projected owner");
                };
                Ok(Self::Intervals {
                    endpoints,
                    values: Vec::new(),
                })
            }
            ContentProjectionExpression::CountedQuantity(magnitude) => Ok(Self::Quantities {
                magnitude,
                values: Vec::new(),
            }),
        }
    }

    pub(super) fn observe(
        &mut self,
        flow: &mut Flow,
        module: &TerminalModule,
        record: &Record,
    ) -> Checked<()> {
        match self {
            Self::Intervals { endpoints, values } => values.push((
                flow.coordinate(module, record, &endpoints.0, 0)?,
                flow.coordinate(module, record, &endpoints.1, 0)?,
            )),
            Self::Quantities { magnitude, values } => {
                values.push(flow.coordinate(module, record, magnitude, 0)?)
            }
        }
        Ok(())
    }

    pub(super) fn conserve(&self, returned: &Self, bounds: &Bounds) -> Result<(), Failure> {
        match (self, returned) {
            (
                Self::Intervals { values: inputs, .. },
                Self::Intervals {
                    values: outputs, ..
                },
            ) => bounds.conserve(inputs, outputs),
            (
                Self::Quantities { values: inputs, .. },
                Self::Quantities {
                    values: outputs, ..
                },
            ) => {
                let sum = |values: &[Term]| {
                    let zero = Term::literal(IntegerValue::Unsigned(0));
                    values.iter().try_fold(zero.clone(), |total, magnitude| {
                        if !natural(bounds, magnitude, &zero)? {
                            return Err(Failure::Unproved(
                                "counted content requires a proof-natural magnitude for each occurrence",
                            ));
                        }
                        checked(Term::Add(Box::new(total), Box::new(magnitude.clone())))
                            .map_err(Failure::from)
                    })
                };
                if bounds.compare(&sum(inputs)?, &sum(outputs)?)? != Some(Ordering::Equal) {
                    return Err(Failure::Unproved(
                        "counted content does not preserve the total magnitude in its unit",
                    ));
                }
                Ok(())
            }
            _ => Err(Failure::Invalid(
                "partition changes content algebra across the return",
            )),
        }
    }
}

fn natural(bounds: &Bounds, value: &Term, zero: &Term) -> Checked<bool> {
    // Projection arithmetic is mathematical. Products and sums of two
    // naturals remain natural even when neither field has a known value.
    match value {
        Term::Add(left, right) | Term::Multiply(left, right)
            if natural(bounds, left, zero)? && natural(bounds, right, zero)? =>
        {
            Ok(true)
        }
        Term::Subtract(left, right) => bounds.ordered(right, left),
        _ => bounds.ordered(zero, value),
    }
}
