// Accumulates and compares content projection measurements (interval sets or counted quantities)
// across a partition return.

use super::{Bounds, Checked, Flow, Record, Term, checked};
use crate::content_transformations::partition::{Failure, intervals::Interval};
use semantic_vocabulary::{ContentAlgebraKind, ContentProjectionExpression, IntegerValue};
use std::cmp::Ordering;
use terminal_psi::TerminalModule;

pub(super) enum Measurements {
    Intervals(Vec<Interval>), // Half-open `[start, end)` coordinate pairs for `IntervalSet` algebras.
    Quantities(Vec<Term>), // Nonnegative scalar magnitudes summed for `CountedQuantity` algebras.
}

impl Measurements {
    pub(super) fn new(kind: ContentAlgebraKind) -> Self {
        match kind {
            ContentAlgebraKind::IntervalSet => Self::Intervals(Vec::new()),
            ContentAlgebraKind::CountedQuantity => Self::Quantities(Vec::new()),
        }
    }

    pub(super) fn observe(
        &mut self,
        flow: &mut Flow,
        module: &TerminalModule,
        types: crate::descriptor_lifetimes::locations::IndexedOrSlice<'_>,
        record: &Record,
        projection: &ContentProjectionExpression,
        remaining: &mut usize,
    ) -> Checked<()> {
        match (self, projection) {
            (Self::Intervals(values), ContentProjectionExpression::IntervalSet(members)) => {
                // A projection can contribute several members per owner. Bound
                // that expansion by the return check's existing work budget.
                *remaining = remaining
                    .checked_sub(members.len())
                    .ok_or("content partition exceeds its receiving work budget")?;
                values.reserve(members.len());
                for (start, end) in members {
                    values.push((
                        flow.coordinate(module, types, record, start, 0)?,
                        flow.coordinate(module, types, record, end, 0)?,
                    ));
                }
            }
            (Self::Quantities(values), ContentProjectionExpression::CountedQuantity(magnitude)) => {
                values.push(flow.coordinate(module, types, record, magnitude, 0)?)
            }
            _ => return Err("partition changes content algebra across the return"),
        }
        Ok(())
    }

    pub(super) fn conserve(&self, returned: &Self, bounds: &Bounds) -> Result<(), Failure> {
        match (self, returned) {
            (Self::Intervals(inputs), Self::Intervals(outputs)) => bounds.conserve(inputs, outputs),
            (Self::Quantities(inputs), Self::Quantities(outputs)) => {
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
    use semantic_vocabulary::{ContentProjectionScalar, PlaceId, StructuralTypeId};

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
        let types = crate::descriptor_lifetimes::locations::IndexedOrSlice::Slice(
            &module.types.structural_types,
        );
        let mut remaining = 5;
        let mut none = Measurements::new(ContentAlgebraKind::IntervalSet);
        none.observe(&mut flow, &module, types, &record, &empty, &mut remaining)
            .unwrap();
        assert_eq!(remaining, 5);
        assert!(none.conserve(&none, &flow.bounds).is_ok());

        let mut original = Measurements::new(ContentAlgebraKind::IntervalSet);
        original
            .observe(
                &mut flow,
                &module,
                types,
                &record,
                &projection,
                &mut remaining,
            )
            .unwrap();
        let mut returned = Measurements::new(ContentAlgebraKind::IntervalSet);
        returned
            .observe(&mut flow, &module, types, &record, &missing, &mut remaining)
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

        let mut bad = Measurements::new(ContentAlgebraKind::IntervalSet);
        bad.observe(
            &mut flow,
            &module,
            types,
            &record,
            &overlapping,
            &mut remaining,
        )
        .unwrap();
        assert_eq!(remaining, 0);
        assert!(matches!(
            bad.conserve(&bad, &flow.bounds),
            Err(Failure::Unproved(_))
        ));

        assert!(
            returned
                .observe(&mut flow, &module, types, &record, &missing, &mut remaining)
                .is_err()
        );
    }
}
