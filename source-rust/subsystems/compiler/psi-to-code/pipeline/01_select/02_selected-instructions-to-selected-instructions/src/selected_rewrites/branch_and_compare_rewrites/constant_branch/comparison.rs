//! Use a mathematical order only for machine comparisons that preserve it.
use selected_instructions::value_ranges::{ValueOrder, ValueRange};
use selected_instructions::{
    SelectI64Condition, SelectedBlockId, SelectedFunction, SelectedInstruction, SelectedValueRanges,
};

use super::super::dead_compare::admission::canonical_compare_arity;

#[derive(Clone, Copy)]
pub(crate) struct Comparison {
    signed: Option<ValueOrder>,
    unsigned: Option<ValueOrder>,
}

impl Comparison {
    pub(crate) fn at_block(
        function: &SelectedFunction,
        block: SelectedBlockId,
        compare: &SelectedInstruction,
        ranges: &SelectedValueRanges,
    ) -> Option<Self> {
        if canonical_compare_arity(compare)? != 2 {
            return None;
        }
        let left = compare.operands[0].virtual_register;
        let right = compare.operands[1].virtual_register;
        let order = ranges.order_at_block(left, right, block)?;
        let domain = |register| {
            let carrier =
                ValueRange::from_scalar_type(function.virtual_register(register)?.scalar_type)?;
            let range = ranges.range_at_block(register, block).unwrap_or(carrier);
            (range.intersect(carrier) == Some(range)).then_some(range)
        };
        // The same bits can reverse a signed comparison, or make two distinct
        // integers (e.g. -1 and u64::MAX) equal. Require a common domain.
        let bounds = domain(left)?.union(domain(right)?);
        Some(Self {
            signed: (bounds.max <= i128::from(i64::MAX)).then_some(order),
            unsigned: (bounds.min >= 0).then_some(order),
        })
    }

    pub(crate) fn literal(left: u64, right: u64) -> Self {
        let order = |ordering| match ordering {
            std::cmp::Ordering::Less => ValueOrder::LESS,
            std::cmp::Ordering::Equal => ValueOrder::EQUAL,
            std::cmp::Ordering::Greater => ValueOrder::LESS.reversed(),
        };
        Self {
            signed: Some(order((left as i64).cmp(&(right as i64)))),
            unsigned: Some(order(left.cmp(&right))),
        }
    }

    pub(crate) fn decides(self, condition: SelectI64Condition) -> Option<bool> {
        use SelectI64Condition::*;
        let (order, predicate) = match condition {
            Equal => (self.signed.or(self.unsigned), ValueOrder::EQUAL),
            NotEqual => (self.signed.or(self.unsigned), ValueOrder::EQUAL.negated()),
            U64LessThan => (self.unsigned, ValueOrder::LESS),
            I64LessThan => (self.signed, ValueOrder::LESS),
            U64GreaterOrEqual => (self.unsigned, ValueOrder::LESS.negated()),
            I64GreaterOrEqual => (self.signed, ValueOrder::LESS.negated()),
            U64LessOrEqual => (self.unsigned, ValueOrder::LESS_OR_EQUAL),
            I64LessOrEqual => (self.signed, ValueOrder::LESS_OR_EQUAL),
            U64GreaterThan => (self.unsigned, ValueOrder::LESS_OR_EQUAL.negated()),
            I64GreaterThan => (self.signed, ValueOrder::LESS_OR_EQUAL.negated()),
        };
        order?.decides(predicate)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use SelectI64Condition::*;

    #[test]
    fn partial_orders_decide_only_implied_or_excluded_conditions() {
        let less = ValueOrder::LESS;
        let equal = ValueOrder::EQUAL;
        for (order, predicate) in [
            (less, U64LessThan),
            (less.union(equal), U64LessOrEqual),
            (equal, Equal),
            (equal.negated(), NotEqual),
            (less.reversed().union(equal), U64GreaterOrEqual),
            (less.reversed(), U64GreaterThan),
        ] {
            let comparison = Comparison {
                signed: None,
                unsigned: Some(order),
            };
            assert_eq!(comparison.decides(predicate), Some(true));
            assert_eq!(comparison.decides(predicate.invert()), Some(false));
        }
        let ambiguous = Comparison {
            signed: Some(less.union(equal)),
            unsigned: None,
        };
        assert_eq!(ambiguous.decides(Equal), None);
        assert_eq!(ambiguous.decides(I64LessThan), None);
        assert_eq!(ambiguous.decides(U64LessOrEqual), None);
        let high_bit = Comparison::literal(u64::MAX, 0);
        assert_eq!(high_bit.decides(I64LessThan), Some(true));
        assert_eq!(high_bit.decides(U64LessThan), Some(false));
    }
}
