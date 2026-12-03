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

// `Chosen::Some` and `Chosen::Empty` name `Choice`'s cases: a transparent
// alias adds no case owner (generics.md#transparent-type-aliases).
const ALIAS_SOURCE: &str = "data Choice<T [copy]> [copy] {
    case Some(value: T);
    case Empty;
}
data Chosen<T [copy]> = Choice<T>;
const PICKED: Chosen<u64> = Chosen::Some { value: 42u64 };
const EMPTY: Chosen<u64> = Chosen::Empty;
machine inspect(value: Chosen<u64>) -> u64 {
    transition value {
        Chosen::Some { value as inner } -> (inner),
        Chosen::Empty -> (17u64)
    }
}
machine main() crashes? Trap {
    let explicit: Choice<u64> = PICKED;
    transition inspect(explicit) == 42u64 && inspect(EMPTY) == 17u64 {
        true -> done(),
        false -> bad()
    }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
";

#[test]
fn alias_spelled_case_constants_read_the_underlying_carrier() {
    program::assert_silent_return(ALIAS_SOURCE);
}

#[test]
fn a_payloadless_generic_case_constant_reads_its_applied_carrier() {
    program::assert_silent_return(
        &SOURCE
            .replace(
                "const PICKED",
                "const EMPTY: Choice<u64> = Choice::Empty;\nconst PICKED",
            )
            .replace(
                "inspect(PICKED) == 42u64",
                "inspect(PICKED) == 42u64 && inspect(EMPTY) == 17u64",
            ),
    );
}

#[test]
fn a_generic_case_constant_payload_must_carry_the_applied_argument() {
    for source in [
        SOURCE.replace("{ value: 42u64 }", "{ value: true }"),
        ALIAS_SOURCE.replace("{ value: 42u64 }", "{ value: true }"),
    ] {
        let (output, report) = program::invoke(&source, &["--check"]);
        assert!(!output.status.success(), "{report}");
        assert!(
            report.contains("requires `Choice` with `T = u64`, but this value carries `bool`"),
            "{report}"
        );
    }
}
