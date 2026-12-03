//! A constant of an applied generic data type checks against its declared
//! carrier. The canonical value spells the application (`Choice<u64>`).
use super::program;

const SOURCE: &str = "data Choice<T [copy]> [copy] {
    case Some(value: T);
    case Empty;
}
const PICKED: Choice<u64> = Choice::Some { value: 42u64 };
machine inspect(value: Choice<u64>) -> u64 {
    transition value {
        Choice::Some { value as inner } -> (inner),
        Choice::Empty -> (17u64)
    }
}
machine main() crashes? Trap {
    transition inspect(PICKED) == 42u64 {
        true -> done(),
        false -> bad()
    }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
";

#[test]
fn a_generic_case_constant_reads_its_applied_carrier() {
    program::assert_silent_return(SOURCE);
}
