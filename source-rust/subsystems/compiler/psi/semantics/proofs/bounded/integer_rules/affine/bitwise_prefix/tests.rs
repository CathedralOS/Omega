// Exhaustive u8 range/literal soundness and side-condition refusal tests for bitwise prefix images.

use super::image;

/// Against computed arithmetic, for every range `L..=U` and every literal of
/// `u8` (which holds every nonnegative `i8`): the image contains the result
/// for every operand in the range, and stays inside the width.
#[test]
fn image_contains_every_result_of_every_u8_range_and_literal() {
    let maximum = i128::from(u8::MAX);
    for and in [true, false] {
        for literal in 0..=maximum {
            for lower in 0..=maximum {
                let mut least = i128::MAX;
                let mut greatest = i128::MIN;
                for upper in lower..=maximum {
                    // Extending the range by `upper` adds one result.
                    let result = if and {
                        upper & literal
                    } else {
                        upper | literal
                    };
                    least = least.min(result);
                    greatest = greatest.max(result);
                    let (low, high) = image(lower, upper, literal, and).unwrap();
                    assert!(
                        low <= least && greatest <= high && 0 <= low && high <= maximum,
                        "{lower}..={upper} {literal} and={and}: results span \
                         {least}..={greatest}, image {low}..={high}"
                    );
                    if !and {
                        assert!(lower <= low, "an OR fell below its operand");
                    }
                }
            }
        }
    }
}

#[test]
fn image_refuses_what_its_side_conditions_exclude() {
    assert_eq!(image(-1, 4, 3, true), None, "a negative lower bound");
    assert_eq!(image(5, 4, 3, true), None, "an empty range");
    assert_eq!(image(1, 4, -3, false), None, "a negative literal");
    assert_eq!(image(112, 127, 63, true), Some((48, 63)));
    assert_eq!(image(16, 31, 32, false), Some((48, 63)));
    assert_eq!(image(113, 113, 0, false), Some((113, 113)));
    assert_eq!(
        image(0, i128::MAX, i128::MAX, false),
        Some((i128::MAX, i128::MAX))
    );
}
