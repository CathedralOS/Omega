// We verify inherited operation-record fields under diamond inheritance and
// coinciding short names, including origin-qualified initialization and projection.

use crate::program;

#[test]
fn diamond_inheritance_operation_record_constructs_projects_and_executes() {
    let positive = r#"
trait Base {
    machine op() -> u32 reaches none;
}
trait Left: Base {}
trait Right: Base {}
trait Diamond: Left + Right {}

BaseImpl satisfies Base {
    machine op() -> u32 reaches none { 21u32 }
}

machine forward_from_left(left: @Left) -> Diamond reaches none {
    Diamond { Base::op: left.op }
}

machine run_short(ops: @Diamond) -> u32 {
    invoke ops.op()
}

machine run_qualified(ops: @Diamond) -> u32 {
    invoke ops.Base::op()
}

machine main() crashes? Trap {
    let left: Left = Left { op: BaseImpl::op };
    let from_qualified: Diamond = Diamond { Base::op: BaseImpl::op };
    let from_short: Diamond = Diamond { op: BaseImpl::op };
    let forwarded: Diamond = forward_from_left(@left);
    let a: u32 = invoke from_qualified.Base::op();
    let b: u32 = invoke from_short.op();
    let c: u32 = invoke forwarded.Base::op();
    let d: u32 = run_short(@from_qualified);
    let e: u32 = run_qualified(@from_short);
    transition a == 21u32 && b == 21u32 && c == 21u32 && d == 21u32 && e == 21u32 {
        true -> done(),
        false -> wrong(),
    }
    machine done() {}
    machine wrong() crashes? Trap { crash Trap; }
}
"#;
    program::assert_silent_return(positive);

    // Negative twin 1: supplying both qualified and short labels duplicates the
    // single originating diamond field.
    let duplicate = r#"
trait Base { machine op() -> u32 reaches none; }
trait Left: Base {}
trait Right: Base {}
trait Diamond: Left + Right {}
BaseImpl satisfies Base { machine op() -> u32 reaches none { 21u32 } }
machine main() {
    let _d: Diamond = Diamond { Base::op: BaseImpl::op, op: BaseImpl::op };
}
"#;
    let (output, report) = program::invoke(duplicate, &["--check"]);
    assert!(!output.status.success(), "{report}");

    // Negative twin 2: qualifying by an intermediate trait rather than the
    // originating declaring trait rejects.
    let wrong_qualifier = r#"
trait Base { machine op() -> u32 reaches none; }
trait Left: Base {}
trait Right: Base {}
trait Diamond: Left + Right {}
BaseImpl satisfies Base { machine op() -> u32 reaches none { 21u32 } }
machine main() {
    let _d: Diamond = Diamond { Left::op: BaseImpl::op };
}
"#;
    let (output, report) = program::invoke(wrong_qualifier, &["--check"]);
    assert!(!output.status.success(), "{report}");
}

#[test]
fn distinct_inherited_origins_with_same_short_name_disambiguate_by_origin() {
    let positive = r#"
trait Left {
    machine op() -> u32 reaches none;
}
trait Right {
    machine op() -> u32 reaches none;
}
trait Both: Left + Right {}

LeftImpl satisfies Left {
    machine op() -> u32 reaches none { 17u32 }
}
RightImpl satisfies Right {
    machine op() -> u32 reaches none { 25u32 }
}

machine call_left(ops: @Both) -> u32 {
    invoke ops.Left::op()
}

machine call_right(ops: @Both) -> u32 {
    invoke ops.Right::op()
}

machine main() crashes? Trap {
    let both: Both = Both {
        Left::op: LeftImpl::op,
        Right::op: RightImpl::op,
    };
    let direct_sum: u32 = invoke both.Left::op() +% invoke both.Right::op();
    let borrowed_sum: u32 = call_left(@both) +% call_right(@both);
    transition direct_sum == 42u32 && borrowed_sum == 42u32 {
        true -> done(),
        false -> wrong(),
    }
    machine done() {}
    machine wrong() crashes? Trap { crash Trap; }
}
"#;
    program::assert_silent_return(positive);

    // Negative twin 1: short label in literal is ambiguous across Left and Right.
    let ambiguous_literal = r#"
trait Left { machine op() -> u32 reaches none; }
trait Right { machine op() -> u32 reaches none; }
trait Both: Left + Right {}
LeftImpl satisfies Left { machine op() -> u32 reaches none { 17u32 } }
RightImpl satisfies Right { machine op() -> u32 reaches none { 25u32 } }
machine main() {
    let _b: Both = Both { op: LeftImpl::op, Right::op: RightImpl::op };
}
"#;
    let (output, report) = program::invoke(ambiguous_literal, &["--check"]);
    assert!(!output.status.success(), "{report}");

    // Negative twin 2: unqualified projection is ambiguous across Left and Right.
    let ambiguous_projection = r#"
trait Left { machine op() -> u32 reaches none; }
trait Right { machine op() -> u32 reaches none; }
trait Both: Left + Right {}
machine bad(ops: @Both) -> u32 { invoke ops.op() }
machine main() {}
"#;
    let (output, report) = program::invoke(ambiguous_projection, &["--check"]);
    assert!(!output.status.success(), "{report}");

    // Negative twin 3: supplying RightImpl::op to Left::op rejects (wrong route).
    let wrong_route = r#"
trait Left { machine op() -> u32 reaches none; }
trait Right { machine op() -> u32 reaches none; }
trait Both: Left + Right {}
RightImpl satisfies Right { machine op() -> u32 reaches none { 25u32 } }
machine main() {
    let _b: Both = Both { Left::op: RightImpl::op, Right::op: RightImpl::op };
}
"#;
    let (output, report) = program::invoke(wrong_route, &["--check"]);
    assert!(!output.status.success(), "{report}");
}
