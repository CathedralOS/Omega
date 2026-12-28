// We verify inherited operation-record fields under diamond inheritance and
// coinciding short names, including origin-qualified initialization and projection.

use crate::program;

fn assert_check_refused(source: &str) {
    let (output, report) = program::invoke(source, &["--check"]);
    assert!(!output.status.success(), "{report}");
}

#[test]
fn diamond_inheritance_operation_record_constructs_projects_and_executes() {
    let diamond_prelude = "trait Base { machine op() -> u32 reaches none; }\n\
                           trait Left: Base {}\n\
                           trait Right: Base {}\n\
                           trait Diamond: Left + Right {}\n\
                           BaseImpl satisfies Base { machine op() -> u32 reaches none { 21u32 } }\n";
    program::assert_silent_return(&format!(
        "{diamond_prelude}\
         machine forward_from_left(left: @Left) -> Diamond reaches none {{ Diamond {{ Base::op: left.op }} }}\n\
         machine run_short(ops: @Diamond) -> u32 {{ invoke ops.op() }}\n\
         machine run_qualified(ops: @Diamond) -> u32 {{ invoke ops.Base::op() }}\n\
         machine main() crashes? Trap {{\n\
             let left: Left = Left {{ op: BaseImpl::op }};\n\
             let from_qualified: Diamond = Diamond {{ Base::op: BaseImpl::op }};\n\
             let from_short: Diamond = Diamond {{ op: BaseImpl::op }};\n\
             let forwarded: Diamond = forward_from_left(@left);\n\
             let a: u32 = invoke from_qualified.Base::op();\n\
             let b: u32 = invoke from_short.op();\n\
             let c: u32 = invoke forwarded.Base::op();\n\
             let d: u32 = run_short(@from_qualified);\n\
             let e: u32 = run_qualified(@from_short);\n\
             transition a == 21u32 && b == 21u32 && c == 21u32 && d == 21u32 && e == 21u32 {{ true -> done(), false -> wrong() }}\n\
             machine done() {{}}\n\
             machine wrong() crashes? Trap {{ crash Trap; }}\n\
         }}\n"
    ));

    // Negative twin 1: supplying both qualified and short labels duplicates the originating field.
    // Negative twin 2: qualifying by an intermediate trait rather than the declaring trait rejects.
    for invalid_literal in [
        "Diamond { Base::op: BaseImpl::op, op: BaseImpl::op }",
        "Diamond { Left::op: BaseImpl::op }",
    ] {
        assert_check_refused(&format!(
            "{diamond_prelude}machine main() {{ let _d: Diamond = {invalid_literal}; }}\n"
        ));
    }
}

#[test]
fn distinct_inherited_origins_with_same_short_name_disambiguate_by_origin() {
    let both_prelude = "trait Left { machine op() -> u32 reaches none; }\n\
                        trait Right { machine op() -> u32 reaches none; }\n\
                        trait Both: Left + Right {}\n\
                        LeftImpl satisfies Left { machine op() -> u32 reaches none { 17u32 } }\n\
                        RightImpl satisfies Right { machine op() -> u32 reaches none { 25u32 } }\n";
    program::assert_silent_return(&format!(
        "{both_prelude}\
         machine call_left(ops: @Both) -> u32 {{ invoke ops.Left::op() }}\n\
         machine call_right(ops: @Both) -> u32 {{ invoke ops.Right::op() }}\n\
         machine main() crashes? Trap {{\n\
             let both: Both = Both {{ Left::op: LeftImpl::op, Right::op: RightImpl::op }};\n\
             let direct_sum: u32 = invoke both.Left::op() +% invoke both.Right::op();\n\
             let borrowed_sum: u32 = call_left(@both) +% call_right(@both);\n\
             transition direct_sum == 42u32 && borrowed_sum == 42u32 {{ true -> done(), false -> wrong() }}\n\
             machine done() {{}}\n\
             machine wrong() crashes? Trap {{ crash Trap; }}\n\
         }}\n"
    ));

    // Negative twin 1: short label in literal is ambiguous across Left and Right.
    // Negative twin 2: unqualified projection is ambiguous across Left and Right.
    // Negative twin 3: supplying RightImpl::op to Left::op rejects (wrong route).
    for suffix in [
        "machine main() { let _b: Both = Both { op: LeftImpl::op, Right::op: RightImpl::op }; }\n",
        "machine bad(ops: @Both) -> u32 { invoke ops.op() }\nmachine main() {}\n",
        "machine main() { let _b: Both = Both { Left::op: RightImpl::op, Right::op: RightImpl::op }; }\n",
    ] {
        assert_check_refused(&format!("{both_prelude}{suffix}"));
    }
}
