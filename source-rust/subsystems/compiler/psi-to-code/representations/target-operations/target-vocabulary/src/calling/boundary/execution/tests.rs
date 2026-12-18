// Regression tests pinning the append-only ordinal assignments of `IeeeFloatArithmeticOperation`.

use super::{
    IeeeFloatArithmeticOperation as Operation, IeeeFloatIntegerCarrier as Carrier,
    IeeeFloatToIntegerDomain as Domain,
};

#[test]
fn float_operation_extensions_preserve_unique_stable_ordinals() {
    for (ordinal, operation) in Operation::ALL.into_iter().enumerate() {
        assert_eq!(usize::from(operation.ordinal()), ordinal, "{operation:?}");
    }
    assert_eq!(Operation::MultiplyThenAdd.ordinal(), 30);
    assert_eq!(Operation::FusedMultiplyAdd.ordinal(), 44);
    assert_eq!(Operation::IsNan.ordinal(), 31);
    assert_eq!(Operation::IsInfinite.ordinal(), 32);
    assert_eq!(Operation::FromInteger(Carrier::U64).ordinal(), 33);
    for carrier in Carrier::ALL {
        assert_eq!(
            Operation::TruncateToInteger {
                target: carrier,
                domain: Domain::Trapping
            }
            .ordinal(),
            36 + carrier.ordinal()
        );
    }
}
