//! Project the owned occurrences on either side of a conservation law.
use super::{Bounds, Checked, Flow, Record, Term, checked};
use crate::content_transformations::partition::{Failure, intervals::Interval};
use semantic_vocabulary::{ContentProjectionExpression, ContentProjectionScalar, IntegerValue};
use std::cmp::Ordering;
use terminal_psi::TerminalModule;

pub(super) enum Measurements<'a> {
    Intervals {
        members: &'a [(ContentProjectionScalar, ContentProjectionScalar)],
        values: Vec<Interval>,
    },
    Quantities {
        magnitude: &'a ContentProjectionScalar,
        values: Vec<Term>,
    },
}

impl<'a> Measurements<'a> {
    pub(super) fn new(projection: &'a ContentProjectionExpression) -> Self {
        match projection {
            ContentProjectionExpression::IntervalSet(members) => Self::Intervals {
                members,
                values: Vec::new(),
            },
            ContentProjectionExpression::CountedQuantity(magnitude) => Self::Quantities {
                magnitude,
                values: Vec::new(),
            },
        }
    }

    pub(super) fn observe(
        &mut self,
        flow: &mut Flow,
        module: &TerminalModule,
        record: &Record,
        remaining: &mut usize,
    ) -> Checked<()> {
        match self {
            Self::Intervals { members, values } => {
                // A projection can contribute several members per owner. Bound
                // that expansion by the return check's existing work budget.
                *remaining = remaining
                    .checked_sub(members.len())
                    .ok_or("content partition exceeds its receiving work budget")?;
                for (start, end) in *members {
                    values.push((
                        flow.coordinate(module, record, start, 0)?,
                        flow.coordinate(module, record, end, 0)?,
                    ));
                }
            }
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

#[cfg(test)]
mod tests {
    use super::super::Fields;
    use super::*;
    use semantic_vocabulary::{PlaceId, StructuralTypeId};

    #[test]
    fn a_projection_contributes_every_member_in_the_owners_set() {
        let interval = |a: u8, b: u8| {
            (
                ContentProjectionScalar::Natural(a.to_string()),
                ContentProjectionScalar::Natural(b.to_string()),
            )
        };
        let empty = ContentProjectionExpression::IntervalSet(Vec::new());
        let projection =
            ContentProjectionExpression::IntervalSet(vec![interval(1, 2), interval(6, 9)]);
        let missing = ContentProjectionExpression::IntervalSet(vec![interval(1, 2)]);
        let overlapping =
            ContentProjectionExpression::IntervalSet(vec![interval(0, 6), interval(2, 8)]);
        let module = TerminalModule::declarations();
        let record = Record {
            ty: StructuralTypeId::new(1).unwrap(),
            fields: Fields::Stored(PlaceId::new(1).unwrap(), Vec::new()),
        };
        let mut flow = Flow::default();
        let mut remaining = 5;
        let mut none = Measurements::new(&empty);
        none.observe(&mut flow, &module, &record, &mut remaining)
            .unwrap();
        assert_eq!(remaining, 5);
        assert!(none.conserve(&none, &flow.bounds).is_ok());

        let mut original = Measurements::new(&projection);
        original
            .observe(&mut flow, &module, &record, &mut remaining)
            .unwrap();
        let mut returned = Measurements::new(&missing);
        returned
            .observe(&mut flow, &module, &record, &mut remaining)
            .unwrap();
        assert_eq!(remaining, 2);
        assert!(original.conserve(&original, &flow.bounds).is_ok());
        assert!(matches!(
            original.conserve(&returned, &flow.bounds),
            Err(Failure::Unproved(_))
        ));
        assert!(matches!(
            none.conserve(&returned, &flow.bounds),
            Err(Failure::Unproved(_))
        ));

        let mut bad = Measurements::new(&overlapping);
        bad.observe(&mut flow, &module, &record, &mut remaining)
            .unwrap();
        assert_eq!(remaining, 0);
        assert!(matches!(
            bad.conserve(&bad, &flow.bounds),
            Err(Failure::Unproved(_))
        ));

        assert!(
            returned
                .observe(&mut flow, &module, &record, &mut remaining)
                .is_err()
        );
    }
}
