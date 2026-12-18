// Extractor helpers that match binary integer `ScalarTerm` and `IntegerMathTerm` shapes.

use semantic_vocabulary::{IntegerMathTerm, IntegerType, ScalarTerm};

pub(crate) type TermMatcher = fn(&ScalarTerm) -> Option<(&IntegerType, &ScalarTerm, &ScalarTerm)>;

macro_rules! scalar_term_matcher {
    ($($matcher:ident => $variant:ident),+ $(,)?) => {
        $(
            pub(crate) fn $matcher(
                term: &ScalarTerm,
            ) -> Option<(&IntegerType, &ScalarTerm, &ScalarTerm)> {
                match term {
                    ScalarTerm::$variant { scalar_type, left, right } => {
                        Some((scalar_type, left, right))
                    }
                    _ => None,
                }
            }
        )+
    };
}

scalar_term_matcher! {
    exact_integer_add => ExactIntegerAdd,
    wrapping_integer_add => WrappingIntegerAdd,
    exact_integer_subtract => ExactIntegerSubtract,
    exact_integer_multiply => ExactIntegerMultiply,
    exact_integer_divide => ExactIntegerDivide,
}

pub(crate) fn is_math_add(term: &IntegerMathTerm) -> bool {
    matches!(term, IntegerMathTerm::Add(..))
}

pub(crate) fn is_math_subtract(term: &IntegerMathTerm) -> bool {
    matches!(term, IntegerMathTerm::Subtract(..))
}

pub(crate) fn is_math_multiply(term: &IntegerMathTerm) -> bool {
    matches!(term, IntegerMathTerm::Multiply(..))
}
