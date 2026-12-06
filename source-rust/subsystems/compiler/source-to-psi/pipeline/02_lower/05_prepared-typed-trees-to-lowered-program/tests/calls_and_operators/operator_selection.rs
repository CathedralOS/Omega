//! Stage 05 must lower each operator to the operation the operand types
//! select: a declared operator by its token or by its name calls the same
//! machine with the operands in the order written, an arithmetic-policy
//! operand on either side selects that policy's operation, and a policy cast
//! keeps the carrier or widens it first. The tests write short machines and
//! read what stage 05 produced; twins move the policy to the other operand or
//! change the policy.
//!
//! The spec rules: an operator applies when its parameter types equal the
//! operands' qualified types (`wiki/spec/language/domains.md`, "Domain
//! composition and operators"); `Wrapping`, `Saturating` and `Trapping`
//! select which suffixed operation `+` means for their operands, and a
//! comparison reads no policy (`wiki/spec/language/numeric_values.md`,
//! "Policy domains"); a domain cast keeps its carrier and a carrier cast is
//! written before the domain it adds (`domains.md`, "Domain casts").

#[path = "../../../../03_check/06_lowered-program-to-checked-program/tests/support/source_handoff.rs"]
mod program;

use program::{Program, returned, scalar};
use terminal_psi::{OperationKind, TerminalMachine, Terminator};

fn formals(machine: &TerminalMachine) -> Vec<semantic_vocabulary::ValueId> {
    machine
        .contract
        .parameters
        .iter()
        .map(|parameter| parameter.id)
        .collect()
}

/// `b + a` selects `pick`, the `+` declared over `Km`, and `pick(b, a)`
/// names it: both lower to one call of `pick` with `b` first, whose result
/// is returned. The `+` declared over `Metres` is not called.
#[test]
fn a_token_and_a_named_call_select_the_same_operator_with_the_operands_written() {
    let program = Program::of(
        "domain u8::Km; domain u8::Metres;
machine + other(left: u8 in Metres, right: u8 in Metres) -> u8 in Metres { left }
machine + pick(left: u8 in Km, right: u8 in Km) -> u8 in Km { right }
machine by_token(a: u8 in Km, b: u8 in Km) -> u8 in Km { b + a }
machine by_name(a: u8 in Km, b: u8 in Km) -> u8 in Km { pick(b, a) }",
    );
    let lowered = program.lower();
    let pick = lowered.machine_id("pick");
    for caller in ["by_token", "by_name"] {
        let machine = lowered.machine(caller);
        let [a, b] = formals(machine)[..] else {
            panic!("`{caller}` has two formals")
        };
        let [(_, call)] = lowered.operations(caller)[..] else {
            panic!("`{caller}` is one call: {:?}", lowered.operations(caller))
        };
        let OperationKind::Call {
            callee, arguments, ..
        } = &call.kind
        else {
            panic!("{call:?}")
        };
        assert_eq!(
            (*callee, arguments.as_slice()),
            (pick, &[b, a][..]),
            "{caller}"
        );
        assert_eq!(returned(machine), scalar(call), "{caller}");
    }
    program.judged(|_| {}).accepted();
}

/// Trace a value inside `machine` back across scalar qualification coercions
/// (`as -Wrapping`, etc.) to the formal or value it came from.
fn uncoerced(
    lowered: &program::Lowered<'_>,
    machine: semantic_vocabulary::MachineId,
    mut value: semantic_vocabulary::ValueId,
) -> semantic_vocabulary::ValueId {
    let coercions = &lowered
        .elaboration
        .module
        .types
        .scalar_qualifications
        .coercions;
    while let Some(row) = coercions
        .iter()
        .find(|row| row.machine == machine && row.destination == value)
    {
        value = row.source;
    }
    value
}

/// The primitive operation inside the called `core/numeric_policy/numeric_policy.omg`
/// operator machine (with coerced formal operands traced back to the callee's
/// formals), verifying that the call passes `expected_args` in order.
fn core_policy_operation(
    program: &Program,
    lowered: &program::Lowered<'_>,
    kind: &OperationKind,
    expected_args: &[semantic_vocabulary::ValueId],
) -> String {
    let OperationKind::Call {
        callee, arguments, ..
    } = kind
    else {
        panic!("expected call to core numeric_policy operator, got `{kind:?}`")
    };
    assert_eq!(arguments.as_slice(), expected_args, "{kind:?}");
    let symbol = *lowered
        .elaboration
        .machines
        .get(*callee)
        .expect("callee has a source symbol");
    let span = program
        .trees()
        .symbols
        .symbol_provenance_source_span(symbol)
        .expect("callee has a source span");
    assert_eq!(
        program.trees().symbols.bundled_core_file(span),
        Some(language_core::bundled_files::BundledFile::CoreNumericPolicy),
        "expected core numeric_policy callee, got `{}`",
        program.trees().symbols.display_path(symbol, "::")
    );
    let machine = lowered
        .elaboration
        .module
        .machines
        .iter()
        .find(|machine| machine.id == *callee)
        .expect("callee is lowered");
    let operations: Vec<_> = machine.operations().collect();
    let [operation] = operations.as_slice() else {
        panic!("policy callee `{callee:?}` is one operation: {operations:?}")
    };
    let mut normalized = operation.kind.clone();
    let resolve = |value: &mut semantic_vocabulary::ValueId| {
        *value = uncoerced(lowered, *callee, *value);
    };
    match &mut normalized {
        OperationKind::WrappingIntegerAdd { left, right }
        | OperationKind::WrappingIntegerSubtract { left, right }
        | OperationKind::WrappingIntegerMultiply { left, right }
        | OperationKind::SaturatingIntegerAdd { left, right }
        | OperationKind::SaturatingIntegerSubtract { left, right }
        | OperationKind::SaturatingIntegerMultiply { left, right }
        | OperationKind::IntegerEqual { left, right }
        | OperationKind::IntegerLessThan { left, right }
        | OperationKind::IntegerLessOrEqual { left, right } => {
            resolve(left);
            resolve(right);
        }
        OperationKind::TrappingInteger {
            operation:
                terminal_psi::TrappingIntegerOperation::Add { left, right }
                | terminal_psi::TrappingIntegerOperation::Subtract { left, right }
                | terminal_psi::TrappingIntegerOperation::Multiply { left, right },
        } => {
            resolve(left);
            resolve(right);
        }
        _ => {}
    }
    format!("{normalized:?}")
}

/// The primitive operation each policy operator lowers to via its call into
/// `core/numeric_policy/numeric_policy.omg`, after verifying its argument order.
fn only_operation(program: &Program, path: &str) -> String {
    let lowered = program.lower();
    let formals = formals(lowered.machine(path));
    let [(_, operation)] = lowered.operations(path)[..] else {
        panic!("`{path}` is one operation: {:?}", lowered.operations(path))
    };
    core_policy_operation(program, &lowered, &operation.kind, &formals)
}

/// Under `Wrapping`, `Saturating` and `Trapping`, `x + y`, `x - y` and
/// `x * y` lower to that policy's operation over `x` then `y`, whether the
/// policy qualifies the left operand, the right one or both. A trapping
/// operation owes its own trap; the others owe nothing. A comparison with a
/// policy operand is the plain comparison.
#[test]
fn a_policy_operand_on_either_side_selects_that_policys_operation() {
    let tokens = [("+", "Add"), ("-", "Subtract"), ("*", "Multiply")];
    for policy in ["Wrapping", "Saturating", "Trapping"] {
        for carrier in ["u8", "i13"] {
            let qualified = format!("{carrier} in |numeric_policy|::{policy}");
            let ceiling = if policy == "Trapping" {
                "crashes? Trap"
            } else {
                ""
            };
            let mut source =
                String::from("use {omega}/language/core/numeric_policy/numeric_policy.omg;\n");
            for (index, (token, _)) in tokens.iter().enumerate() {
                for (shape, left, right) in [
                    ("left", qualified.as_str(), carrier),
                    ("right", carrier, qualified.as_str()),
                    ("both", qualified.as_str(), qualified.as_str()),
                ] {
                    source.push_str(&format!(
                        "machine {shape}{index}(x: {left}, y: {right}) -> {qualified} \
                         {ceiling} {{ x {token} y }}\n"
                    ));
                }
            }
            let program = Program::of(&source);
            for (index, (_, name)) in tokens.iter().enumerate() {
                for shape in ["left", "right", "both"] {
                    let path = format!("{shape}{index}");
                    let operation = only_operation(&program, &path);
                    let expected = match policy {
                        "Trapping" => format!(
                            "TrappingInteger {{ operation: {name} {{ left: ValueId(1), right: ValueId(2) }} }}"
                        ),
                        _ => format!(
                            "{policy}Integer{name} {{ left: ValueId(1), right: ValueId(2) }}"
                        ),
                    };
                    assert_eq!(operation, expected, "{policy} {carrier} {path}");
                }
            }
            program.judged(|_| {}).accepted();
        }
    }

    let program = Program::of(
        "use {omega}/language/core/numeric_policy/numeric_policy.omg;
machine eq(x: i13 in |numeric_policy|::Wrapping, y: i13) -> bool { x == y }
machine lt(x: i13 in |numeric_policy|::Trapping, y: i13 in |numeric_policy|::Trapping) -> bool { x < y }
machine ge(x: u8 in |numeric_policy|::Saturating, y: u8) -> bool { x >= y }",
    );
    assert_eq!(
        only_operation(&program, "eq"),
        "IntegerEqual { left: ValueId(1), right: ValueId(2) }"
    );
    assert_eq!(
        only_operation(&program, "lt"),
        "IntegerLessThan { left: ValueId(1), right: ValueId(2) }"
    );
    assert_eq!(
        only_operation(&program, "ge"),
        "IntegerLessOrEqual { left: ValueId(2), right: ValueId(1) }"
    );
    program.judged(|_| {}).accepted();

    let uncovered = Program::of(
        "use {omega}/language/core/numeric_policy/numeric_policy.omg;
machine trap(x: u8 in |numeric_policy|::Trapping, y: u8) -> u8 in |numeric_policy|::Trapping { x - y }",
    );
    assert_eq!(
        uncovered.judged(|_| {}).rejected().unproved,
        ["CrashCoverage { site: Operation(OperationId(1)), cause: Trap }"]
    );
}

/// A machine of the program named `add` is still the one `add(1u8)` calls
/// beside a `Wrapping` `+`: `x + add(1u8)` calls it, then adds its result to
/// `x` under `Wrapping`.
#[test]
fn a_machine_named_add_is_called_beside_a_policy_add() {
    let program = Program::of(
        "use {omega}/language/core/numeric_policy/numeric_policy.omg;
machine add(x: u8) -> u8 { x }
machine both(x: u8 in |numeric_policy|::Wrapping) -> u8 in |numeric_policy|::Wrapping { x + add(1u8) }",
    );
    let lowered = program.lower();
    let operations = lowered.operations("both");
    let [_, (_, call), (_, sum)] = operations[..] else {
        panic!("{operations:?}")
    };
    let OperationKind::Call { callee, .. } = call.kind else {
        panic!("{call:?}")
    };
    assert_eq!(callee, lowered.machine_id("add"));
    let x = formals(lowered.machine("both"))[0];
    assert_eq!(
        core_policy_operation(&program, &lowered, &sum.kind, &[x, scalar(call)]),
        "WrappingIntegerAdd { left: ValueId(1), right: ValueId(2) }"
    );
    program.judged(|_| {}).accepted();
}

/// `Wrapping` is core's policy domain, not a reserved word. A package that
/// declares its own `domain u8::Wrapping` means that domain: `x + 10u8`
/// calls the package's `+` over it, and `250u8 as +Wrapping` adds it. The
/// twin using `|numeric_policy|::Wrapping` selects core's policy, so the
/// same `x + 10u8` is the wrapping addition.
#[test]
fn a_packages_own_wrapping_domain_is_not_the_core_policy() {
    let own = Program::of(
        "domain u8::Wrapping;
machine + add(x: u8 in Wrapping, y: u8) -> u8 in Wrapping {
    ((x as -Wrapping) +% y +% 1u8) as +Wrapping
}
machine shifted(x: u8 in Wrapping) -> u8 in Wrapping { x + 10u8 }
machine start() -> u8 in Wrapping { 250u8 as +Wrapping }",
    );
    // `shifted` lands `10u8` and then applies the selected `+` to `x` and it.
    let sum = |program: &Program| {
        let lowered = program.lower();
        let operations = lowered.operations("shifted");
        let [(_, ten), (_, sum)] = operations[..] else {
            panic!("{operations:?}")
        };
        let x = formals(lowered.machine("shifted"))[0];
        (lowered.machine_id("add"), x, scalar(ten), sum.kind.clone())
    };
    let (add, x, ten, kind) = sum(&own);
    let OperationKind::Call {
        callee, arguments, ..
    } = &kind
    else {
        panic!("{kind:?}")
    };
    assert_eq!((*callee, arguments.as_slice()), (add, &[x, ten][..]));
    own.judged(|_| {}).accepted();

    let core = Program::of(
        "use {omega}/language/core/numeric_policy/numeric_policy.omg;
machine shifted(x: u8 in |numeric_policy|::Wrapping) -> u8 in |numeric_policy|::Wrapping { x + 10u8 }
machine start() -> u8 in |numeric_policy|::Wrapping { 250u8 as + |numeric_policy|::Wrapping }",
    );
    let lowered = core.lower();
    let operations = lowered.operations("shifted");
    let [(_, ten), (_, sum)] = operations[..] else {
        panic!("{operations:?}")
    };
    let x = formals(lowered.machine("shifted"))[0];
    assert_eq!(
        core_policy_operation(&core, &lowered, &sum.kind, &[x, scalar(ten)]),
        "WrappingIntegerAdd { left: ValueId(1), right: ValueId(2) }"
    );
    core.judged(|_| {}).accepted();
}

/// `x as + |numeric_policy|::Wrapping` and `x as - |numeric_policy|::Wrapping`
/// keep the carrier: each is one qualification change of `x` on the edge out
/// of the entry, with no operation. `x as u13 + |numeric_policy|::Wrapping`
/// widens `x` first and qualifies the widened value.
#[test]
fn a_policy_cast_keeps_its_carrier_or_widens_first() {
    let program = Program::of(
        "use {omega}/language/core/numeric_policy/numeric_policy.omg;
machine left(x: u13) -> u13 in |numeric_policy|::Wrapping { x as + |numeric_policy|::Wrapping }
machine erase(x: i17 in |numeric_policy|::Wrapping) -> i17 { x as - |numeric_policy|::Wrapping }
machine widen(x: u8) -> u13 in |numeric_policy|::Wrapping { x as u13 + |numeric_policy|::Wrapping }",
    );
    let lowered = program.lower();
    let coercions = &lowered
        .elaboration
        .module
        .types
        .scalar_qualifications
        .coercions;
    for (path, widens) in [("left", false), ("erase", false), ("widen", true)] {
        let machine = lowered.machine(path);
        let x = formals(machine)[0];
        let qualified = match lowered.operations(path)[..] {
            [] if !widens => x,
            [(_, widened)] if widens => {
                assert_eq!(widened.kind, OperationKind::IntegerWiden { operand: x });
                scalar(widened)
            }
            ref other => panic!("`{path}`: {other:?}"),
        };
        let rows: Vec<_> = coercions
            .iter()
            .filter(|row| row.machine == machine.id)
            .collect();
        let [row] = rows.as_slice() else {
            panic!("`{path}` changes one qualification: {rows:?}")
        };
        assert_eq!(row.source, qualified, "{path}");
        let Terminator::Jump {
            edge, arguments, ..
        } = &machine.blocks[0].terminator
        else {
            panic!("`{path}` leaves its entry on a jump")
        };
        assert_eq!(
            (row.edge, arguments.as_slice()),
            (*edge, &[qualified][..]),
            "{path}"
        );
    }
    program.judged(|_| {}).accepted();
}

/// An element read from a plain `[u8; 4]` is a plain `u8`: returning it as
/// `u8 in Mark` is refused at the read, and the same read cast with
/// `as +Mark` is accepted.
#[test]
fn an_element_read_does_not_gain_the_result_domain() {
    let refusal = Program::try_of(&[(
        "product/main.omg",
        "domain u8::Mark; machine f(a: [u8; 4], i: u64) -> u8 in Mark requires i < 4 { a[i] }",
    )])
    .err()
    .expect("a plain element is not a member of Mark");
    assert_eq!(refusal.stage, "lowering");
    assert!(
        refusal.message.starts_with(
            "Violation: this value's type carries no domain and the machine's result declares `u8::Mark`"
        ),
        "{}",
        refusal.message
    );
    Program::of(
        "domain u8::Mark; \
         machine f(a: [u8; 4], i: u64) -> u8 in Mark requires i < 4 { a[i] as +Mark }",
    )
    .judged(|_| {})
    .accepted();
}

/// The callee and arguments of the one call `path` lowers to.
fn only_call(
    program: &Program,
    path: &str,
) -> (
    semantic_vocabulary::MachineId,
    Vec<semantic_vocabulary::ValueId>,
) {
    let lowered = program.lower();
    let calls = lowered
        .operations(path)
        .into_iter()
        .filter_map(|(_, operation)| match &operation.kind {
            OperationKind::Call {
                callee, arguments, ..
            } => Some((*callee, arguments.clone())),
            _ => None,
        })
        .collect::<Vec<_>>();
    let [call] = &calls[..] else {
        panic!("`{path}` makes one call: {calls:?}")
    };
    call.clone()
}

/// The declared unary `-`, `[]` and `[..]` over `Km` are selected by their
/// tokens like a binary operator: `-v` calls `flip(v)`, `v[j]` calls
/// `pick(v, j)` and `v[j..i]` calls `span(v, j, i)`, and a written `a - b`
/// still calls the two-operand `minus`. Each body returns a different
/// formal, so a call with its operands swapped would change the result.
#[test]
fn prefix_minus_and_brackets_call_their_declared_operators() {
    let program = Program::of(
        "domain u8::Km;
machine - flip(v: u8 in Km) -> u8 in Km { v }
machine - minus(a: u8 in Km, b: u8 in Km) -> u8 in Km { b }
machine [] pick(v: u8 in Km, i: u8) -> u8 { i }
machine [..] span(v: u8 in Km, i: u8, j: u8) -> u8 { j }
machine negate(v: u8 in Km) -> u8 in Km { -v }
machine subtract(a: u8 in Km, b: u8 in Km) -> u8 in Km { a - b }
machine index(v: u8 in Km, j: u8) -> u8 { v[j] }
machine range(v: u8 in Km, i: u8, j: u8) -> u8 { v[j..i] }",
    );
    let lowered = program.lower();
    for (caller, callee, order) in [
        ("negate", "flip", &[0][..]),
        ("subtract", "minus", &[0, 1][..]),
        ("index", "pick", &[0, 1][..]),
        ("range", "span", &[0, 2, 1][..]),
    ] {
        let parameters = formals(lowered.machine(caller));
        let expected = order.iter().map(|&at| parameters[at]).collect::<Vec<_>>();
        assert_eq!(
            only_call(&program, caller),
            (lowered.machine_id(callee), expected),
            "{caller}"
        );
    }
    program.judged(|_| {}).accepted();
}

/// Each twin differs from the program above in one input, and none of them
/// may reach a declaration its operands do not match. A written `0 - v`
/// has two operands, so the one-operand `flip` is not its operator and the
/// qualified `v` is refused at the builtin `-`; `-m` on another domain and
/// `v[k]` with a `u16` index match no declaration either. Prefix minus with
/// no one-operand declaration keeps its meaning `0 - x`, so `-w` on a
/// `Wrapping` operand is core's wrapping subtraction from zero.
#[test]
fn a_unary_or_index_declaration_applies_only_to_its_own_operands() {
    let declarations = "domain u8::Km; domain u8::Metres;
machine - flip(v: u8 in Km) -> u8 in Km { v }
machine [] pick(v: u8 in Km, i: u8) -> u8 { i }";
    for (body, refused) in [
        (
            "machine zero_minus(v: u8 in Km) -> u8 in Km { 0 - v }",
            "builtin operator `-` requires unqualified operands, but `v` has type `u8 in Km`",
        ),
        (
            "machine other(m: u8 in Metres) -> u8 in Metres { -m }",
            "builtin operator `-` requires unqualified operands, but `m` has type `u8 in Metres`",
        ),
        (
            "machine wide(v: u8 in Km, k: u16) -> u8 { v[k] }",
            "index into non-array storage",
        ),
    ] {
        let refusal = Program::try_of(&[("product/main.omg", &format!("{declarations}\n{body}"))])
            .err()
            .unwrap_or_else(|| panic!("`{body}` must be refused"));
        assert!(refusal.message.contains(refused), "{body}: {refusal:?}");
    }

    let program = Program::of(
        "use {omega}/language/core/numeric_policy/numeric_policy.omg;\n\
         machine negate(w: i8 in |numeric_policy|::Wrapping) -> i8 in |numeric_policy|::Wrapping { -w }",
    );
    let lowered = program.lower();
    let operations = lowered.operations("negate");
    let [(_, zero), (_, difference)] = operations[..] else {
        panic!("{operations:?}")
    };
    let w = formals(lowered.machine("negate"))[0];
    assert_eq!(
        core_policy_operation(&program, &lowered, &difference.kind, &[scalar(zero), w]),
        "WrappingIntegerSubtract { left: ValueId(1), right: ValueId(2) }"
    );
    program.judged(|_| {}).accepted();
}

/// Operator ownership does not infer a denotation/dimension role or block
/// composition: a value may carry two operator-owning qualifications (with
/// disjoint tokens or the same token, or a predicate domain alongside a unit
/// domain) for storage, fields, parameters and returns, both before and after
/// adding a comparison operator to one of them.
#[test]
fn two_operator_owning_domains_compose_for_storage_and_calls_before_and_after_comparison() {
    let base_disjoint = "domain i32::Km;
domain i32::Frame;
data Placed { value: i32 in Km & Frame; }
machine + Km::add(left: i32 in Km, right: i32 in Km) -> i32 in Km {
    ((left as -Km) +% (right as -Km)) as +Km
}
machine - Frame::sub(left: i32 in Frame, right: i32 in Frame) -> i32 in Frame {
    ((left as -Frame) -% (right as -Frame)) as +Frame
}
machine forward(x: i32 in Km & Frame) -> i32 in Km & Frame {
    let saved: i32 in Km & Frame = x;
    let boxed: Placed = Placed { value: saved };
    boxed.value
}";
    let with_disjoint_cmp = format!(
        "{base_disjoint}\n\
         machine > Km::gt(left: i32 in Km, right: i32) -> bool {{ (left as -Km) > right }}"
    );
    for source in [base_disjoint, with_disjoint_cmp.as_str()] {
        Program::of(source).judged(|_| {}).accepted();
    }

    let base_same_token = "domain i32::Km;
domain i32::Offset;
machine + Km::add(left: i32 in Km, right: i32 in Km) -> i32 in Km {
    ((left as -Km) +% (right as -Km)) as +Km
}
machine + Offset::add(left: i32 in Offset, right: i32 in Offset) -> i32 in Offset {
    ((left as -Offset) +% (right as -Offset)) as +Offset
}
machine pass_both(x: i32 in Km & Offset) -> i32 in Km & Offset { x }";
    let with_same_token_cmp = format!(
        "{base_same_token}\n\
         machine > Offset::gt(left: i32 in Offset, right: i32) -> bool {{ (left as -Offset) > right }}"
    );
    for source in [base_same_token, with_same_token_cmp.as_str()] {
        Program::of(source).judged(|_| {}).accepted();
    }

    let predicate_and_unit = "domain i32::Km;
domain i32::Small requires self >= 0 && self <= 10;
machine + Km::add(left: i32 in Km, right: i32 in Km) -> i32 in Km {
    ((left as -Km) +% (right as -Km)) as +Km
}
machine > Small::gt(left: i32 in Small, right: i32) -> bool { (left as -Small) > right }
machine keep(x: i32 in Km & Small) -> i32 in Km & Small { x }";
    Program::of(predicate_and_unit).judged(|_| {}).accepted();
}

/// An operator applies only when one declaration matches the operands' complete
/// qualified types: a combined declaration is selected for `Km & Offset`, while
/// missing combined declarations and competing exact candidates reject. A false
/// result predicate rejects in the checker independently of successful selection.
#[test]
fn combined_operand_requires_exact_operator_and_checks_result_predicate() {
    let combined = Program::of(
        "domain i32::Km;
domain i32::Offset;
machine + Km::add(left: i32 in Km, right: i32 in Km) -> i32 in Km {
    ((left as -Km) +% (right as -Km)) as +Km
}
machine + Offset::add(left: i32 in Offset, right: i32 in Offset) -> i32 in Offset {
    ((left as -Offset) +% (right as -Offset)) as +Offset
}
machine + Km::add_offset(left: i32 in Km & Offset, right: i32 in Km & Offset) -> i32 in Km & Offset {
    ((left as -Km -Offset) +% (right as -Km -Offset)) as +Km +Offset
}
machine sum(a: i32 in Km & Offset, b: i32 in Km & Offset) -> i32 in Km & Offset { a + b }",
    );
    let lowered = combined.lower();
    assert_eq!(
        only_call(&combined, "sum"),
        (
            lowered.machine_id("Km::add_offset"),
            formals(lowered.machine("sum")),
        )
    );
    combined.judged(|_| {}).accepted();

    // Missing exact combined operator for `Km & Offset` rejects even though
    // both `Km` and `Offset` declare `+`.
    let missing_combined = Program::try_of(&[(
        "product/main.omg",
        "domain i32::Km;
domain i32::Offset;
machine + Km::add(left: i32 in Km, right: i32 in Km) -> i32 in Km {
    ((left as -Km) +% (right as -Km)) as +Km
}
machine + Offset::add(left: i32 in Offset, right: i32 in Offset) -> i32 in Offset {
    ((left as -Offset) +% (right as -Offset)) as +Offset
}
machine sum(a: i32 in Km & Offset, b: i32 in Km & Offset) -> i32 in Km & Offset { a + b }",
    )])
    .err()
    .expect("missing exact combined operator must reject");
    assert!(
        missing_combined
            .message
            .contains("requires unqualified operands"),
        "{missing_combined:?}"
    );

    // Missing exact combined comparison for `Km & Small` rejects even though
    // `Small` declares `>`.
    let missing_cmp = Program::try_of(&[(
        "product/main.omg",
        "domain i32::Km;
domain i32::Small requires self >= 0 && self <= 10;
machine > Small::gt(left: i32 in Small, right: i32) -> bool { (left as -Small) > right }
machine check(a: i32 in Km & Small) -> bool { a > 0 }",
    )])
    .err()
    .expect("missing exact combined comparison must reject");
    assert!(
        missing_cmp
            .message
            .contains("requires unqualified operands"),
        "{missing_cmp:?}"
    );

    // Competing exact candidates for the same operand types reject.
    let duplicate_op = Program::try_of(&[(
        "product/main.omg",
        "domain i32::Km;
machine + Km::first(left: i32 in Km, right: i32 in Km) -> i32 in Km { left }
machine + Km::second(left: i32 in Km, right: i32 in Km) -> i32 in Km { right }",
    )])
    .err()
    .expect("competing exact operator declarations must reject");
    assert!(
        duplicate_op.message.contains("already bound"),
        "{duplicate_op:?}"
    );

    // A false result predicate rejects in the checker even when selection succeeds.
    let bad_predicate = Program::of(
        "domain i32::Positive requires self > 0;
machine + Positive::bad(left: i32 in Positive, right: i32 in Positive) -> i32 in Positive {
    0 as +Positive
}
machine run(a: i32 in Positive, b: i32 in Positive) -> i32 in Positive { a + b }",
    );
    let verdict = bad_predicate.judged(|_| {}).rejected();
    assert!(
        !verdict.unproved.is_empty(),
        "false result predicate must be rejected by the checker: {verdict:?}"
    );
}

/// Result-domain overloads distinguish named predicate domains without
/// operators (even with equivalent predicates), retain the exact same
/// selection after adding an operator to one of them, select the empty domain
/// set when no expected result domain is given, and ignore flow membership.
#[test]
fn result_domain_overloads_distinguish_predicate_domains_and_ignore_operators() {
    let base = "domain u32::PosA requires self > 0;
domain u32::PosB requires self > 0;
machine pick(x: u32) -> u32 in PosA requires x > 0 { x as +PosA }
machine pick(x: u32) -> u32 in PosB requires x > 0 { x as +PosB }
machine pick(x: u32) -> u32 { x }
machine want_a(x: u32) -> u32 in PosA requires x > 0 { pick(x) }
machine want_b(x: u32) -> u32 in PosB requires x > 0 { pick(x) }
machine want_plain(x: u32) -> u32 { pick(x) }
machine flow_only(x: u32) -> u32 requires x in PosA { pick(x) }
machine flow_cmp(x: u32) -> bool requires x in PosA { x > 0u32 }";
    let with_operator = format!(
        "{base}\n\
         machine > PosA::gt(left: u32 in PosA, right: u32) -> bool {{ (left as -PosA) > right }}"
    );

    for (label, source) in [
        ("without_operator", base),
        ("with_operator", &with_operator),
    ] {
        let program = Program::of(source);
        let lowered = program.lower();
        let (callee_a, _) = only_call(&program, "want_a");
        let (callee_b, _) = only_call(&program, "want_b");
        let (callee_plain, _) = only_call(&program, "want_plain");
        let (callee_flow, _) = only_call(&program, "flow_only");
        assert_ne!(callee_a, callee_b, "{label}: PosA and PosB must differ");
        assert_ne!(
            callee_a, callee_plain,
            "{label}: PosA and plain must differ"
        );
        assert_ne!(
            callee_b, callee_plain,
            "{label}: PosB and plain must differ"
        );
        assert_eq!(
            callee_flow, callee_plain,
            "{label}: flow membership must not select a result overload"
        );
        assert!(
            lowered
                .operations("flow_cmp")
                .iter()
                .all(|(_, op)| !matches!(op.kind, OperationKind::Call { .. })),
            "{label}: flow membership must not select PosA::gt"
        );
        program.judged(|_| {}).accepted();
    }
}

/// Declaration-site duplicate result-domain overloads reject for alias-expanded
/// keys, refinement-expanded keys, and repeated predicate domains with different
/// ensures clauses. Calling a qualified-only machine without an expected result
/// domain also rejects.
#[test]
fn result_domain_overloads_reject_duplicate_alias_and_missing_expected_context() {
    let dup_alias = Program::try_of(&[(
        "product/main.omg",
        "domain u32::A;
domain u32::B;
domain u32::AB = u32::A & u32::B;
machine dup(x: u32) -> u32 in A & B { x as +A +B }
machine dup(x: u32) -> u32 in AB { x as +AB }",
    )])
    .err()
    .expect("duplicate alias-expanded result-domain key must reject");
    assert!(
        dup_alias.message.contains("duplicate declaration of"),
        "{dup_alias:?}"
    );

    let dup_refinement = Program::try_of(&[(
        "product/main.omg",
        "domain u32::Pos requires self > 0;
domain u32::Pos::Small requires self < 10;
machine dup(x: u32) -> u32 in Pos::Small requires x > 0 && x < 10 { x as +Pos::Small }
machine dup(x: u32) -> u32 in Pos & Pos::Small requires x > 0 && x < 10 { x as +Pos +Pos::Small }",
    )])
    .err()
    .expect("duplicate refinement-expanded result-domain key must reject");
    assert!(
        dup_refinement.message.contains("duplicate declaration of"),
        "{dup_refinement:?}"
    );

    let dup_predicate = Program::try_of(&[(
        "product/main.omg",
        "domain u32::Pos requires self > 0;
machine dup(x: u32) -> u32 in Pos requires x > 0 ensures (result as -Pos) == x { x as +Pos }
machine dup(x: u32) -> u32 in Pos requires x > 0 ensures (result as -Pos) >= 1 { x as +Pos }",
    )])
    .err()
    .expect("different ensures clauses must not distinguish duplicate result-domain keys");
    assert!(
        dup_predicate.message.contains("duplicate declaration of"),
        "{dup_predicate:?}"
    );

    let missing_expected = Program::try_of(&[(
        "product/main.omg",
        "domain u32::Pos requires self > 0;
machine only() -> u32 in Pos { 1u32 as +Pos }
machine caller() { only(); }",
    )])
    .err()
    .expect("calling a qualified-only machine without an expected result must reject");
    assert!(
        missing_expected.message.contains("declared result domains")
            || missing_expected.message.contains("result"),
        "{missing_expected:?}"
    );
}

/// Selected combined-domain operators and predicate-domain result overloads
/// preserve their identities and signatures through portable `.psi` artifact
/// publication, independent wire decoding, and Psi execution.
#[test]
fn composed_domains_and_predicate_overloads_round_trip_through_portable_psi_artifact_and_execute() {
    use semantic_vocabulary::{IntegerValue, PackageKeyIdentity};
    use source_compiler::test_support::{TerminalSourceCompilation, judge_terminal_source};
    use source_provenance::DependencyScope;
    use terminal_interpreter::{
        TerminalExecutionResult, TerminalExecutionStatus, TerminalProgram, TerminalScalarValue,
    };

    let source = "domain i32::Km;
domain i32::Offset;
domain i32::PosA requires self > 0;
domain i32::PosB requires self > 0;
data Placed { value: i32 in Km & Offset; }
machine + Km::add(left: i32 in Km, right: i32 in Km) -> i32 in Km {
    ((left as -Km) +% (right as -Km)) as +Km
}
machine + Offset::add(left: i32 in Offset, right: i32 in Offset) -> i32 in Offset {
    ((left as -Offset) +% (right as -Offset)) as +Offset
}
machine > Offset::gt(left: i32 in Offset, right: i32) -> bool {
    (left as -Offset) > right
}
machine + Km::add_offset(left: i32 in Km & Offset, right: i32 in Km & Offset) -> i32 in Km & Offset {
    ((left as -Km -Offset) +% (right as -Km -Offset)) as +Km +Offset
}
machine > PosA::gt(left: i32 in PosA, right: i32) -> bool {
    (left as -PosA) > right
}
machine pick(x: i32) -> i32 in PosA requires x > 0 && x < 100 { (x + 10) as +PosA }
machine pick(x: i32) -> i32 in PosB requires x > 0 && x < 100 { (x + 20) as +PosB }
machine pick(x: i32) -> i32 { x }
machine compute() -> i32 {
    let a: i32 in Km & Offset = 5 as +Km +Offset;
    let b: i32 in Km & Offset = 7 as +Km +Offset;
    let boxed: Placed = Placed { value: a + b };
    let pa: i32 in PosA = pick(1i32);
    let pb: i32 in PosB = pick(2i32);
    let plain: i32 = pick(3i32);
    (boxed.value as -Km -Offset) +% (pa as -PosA) +% (pb as -PosB) +% plain
}";
    let program = Program::of(source);
    let entry = program
        .prepared
        .trees()
        .machines()
        .iter()
        .find(|machine| machine.name.as_str() == "compute")
        .expect("compute entry")
        .symbol;
    let package = PackageKeyIdentity::from_digest(program::PACKAGE).expect("package key");
    let accepted = judge_terminal_source(
        program.prepared.clone(),
        TerminalSourceCompilation {
            declaration_metadata: &[],
            supplies: &[],
            entries: &[entry],
            subjects: &[Some(package)],
            purpose: DependencyScope::Product,
            selected: &[],
            calling: None,
            providers: None,
            bindings: &[],
        },
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap_or_else(|refused| panic!("portable publication must accept: {refused:?}"));

    let artifact = accepted
        .produce(Default::default(), &mut Default::default())
        .expect("accepted source publishes")
        .into_portable_publication()
        .expect("portable publication");
    let wire_bytes = artifact.to_bytes();
    let reloaded = terminal_codec::CanonicalTerminalArtifact::from_bytes(&wire_bytes)
        .expect("saved portable .psi artifact must decode cleanly");
    assert_eq!(artifact.view().identity(), reloaded.view().identity());

    let host = psi_authorization::HostProducerTrust::accept("operator selection test host");
    let authorized =
        psi_authorization::authorize_terminal_artifact(std::sync::Arc::new(reloaded), Some(&host))
            .expect("host-authorized reloaded Psi artifact");
    let terminal = TerminalProgram::admit(&authorized);
    let mut instance = terminal
        .instantiate(Default::default())
        .expect("instantiate reloaded Psi program");
    let status = instance
        .invoke(&mut build_model::work::unsponsored_meter(Some(10_000)))
        .expect("execute reloaded Psi program");
    let TerminalExecutionStatus::Complete(TerminalExecutionResult::Scalar(
        TerminalScalarValue::Integer {
            value: IntegerValue::Signed(value),
            ..
        },
    )) = status
    else {
        panic!("expected signed integer result from compute(): {status:?}");
    };
    assert_eq!(value, 48);
}

/// `f64 in D` and `i32 in D` both lower through their declared machine
/// operators, execute through portable `.psi` publication, and reject missing
/// operator declarations as negative twins.
#[test]
fn f64_in_domain_and_i32_in_domain_lower_through_declared_operators_and_execute() {
    use semantic_vocabulary::{IntegerValue, PackageKeyIdentity};
    use source_compiler::test_support::{TerminalSourceCompilation, judge_terminal_source};
    use source_provenance::DependencyScope;
    use terminal_interpreter::{
        TerminalExecutionResult, TerminalExecutionStatus, TerminalProgram, TerminalScalarValue,
    };

    let source = "domain f64::Seconds;
domain i32::Delta;
machine + Seconds::add(left: f64 in Seconds, right: f64 in Seconds) -> f64 in Seconds {
    right
}
machine + Delta::add(left: i32 in Delta, right: i32 in Delta) -> i32 in Delta {
    ((left as -Delta) +% (right as -Delta)) as +Delta
}
machine sum_f64(a: f64 in Seconds, b: f64 in Seconds) -> f64 in Seconds { a + b }
machine sum_i32(a: i32 in Delta, b: i32 in Delta) -> i32 in Delta { a + b }
machine run_both() -> i32 {
    let t: f64 in Seconds = sum_f64(1.5f64 as +Seconds, 2.25f64 as +Seconds);
    let _raw_t: f64 = t as -Seconds;
    let d: i32 in Delta = sum_i32(17i32 as +Delta, 25i32 as +Delta);
    d as -Delta
}";

    let program = Program::of(source);
    let lowered = program.lower();
    assert_eq!(
        only_call(&program, "sum_f64"),
        (
            lowered.machine_id("Seconds::add"),
            formals(lowered.machine("sum_f64")),
        )
    );
    assert_eq!(
        only_call(&program, "sum_i32"),
        (
            lowered.machine_id("Delta::add"),
            formals(lowered.machine("sum_i32")),
        )
    );
    program.judged(|_| {}).accepted();

    let entry = program
        .prepared
        .trees()
        .machines()
        .iter()
        .find(|machine| machine.name.as_str() == "run_both")
        .expect("run_both entry")
        .symbol;
    let package = PackageKeyIdentity::from_digest(program::PACKAGE).expect("package key");
    let accepted = judge_terminal_source(
        program.prepared.clone(),
        TerminalSourceCompilation {
            declaration_metadata: &[],
            supplies: &[],
            entries: &[entry],
            subjects: &[Some(package)],
            purpose: DependencyScope::Product,
            selected: &[],
            calling: None,
            providers: None,
            bindings: &[],
        },
        terminal_codec::TerminalPublication::Portable,
    )
    .unwrap_or_else(|refused| panic!("portable publication must accept: {refused:?}"));

    let artifact = accepted
        .produce(Default::default(), &mut Default::default())
        .expect("accepted source publishes")
        .into_portable_publication()
        .expect("portable publication");
    let wire_bytes = artifact.to_bytes();
    let reloaded = terminal_codec::CanonicalTerminalArtifact::from_bytes(&wire_bytes)
        .expect("saved portable .psi artifact must decode cleanly");
    let host = psi_authorization::HostProducerTrust::accept("operator selection test host");
    let authorized =
        psi_authorization::authorize_terminal_artifact(std::sync::Arc::new(reloaded), Some(&host))
            .expect("host-authorized reloaded Psi artifact");
    let terminal = TerminalProgram::admit(&authorized);
    let mut instance = terminal
        .instantiate(Default::default())
        .expect("instantiate reloaded Psi program");
    let status = instance
        .invoke(&mut build_model::work::unsponsored_meter(Some(10_000)))
        .expect("execute reloaded Psi program");
    let TerminalExecutionStatus::Complete(TerminalExecutionResult::Scalar(
        TerminalScalarValue::Integer {
            value: IntegerValue::Signed(value),
            ..
        },
    )) = status
    else {
        panic!("expected signed integer result from run_both(): {status:?}");
    };
    assert_eq!(value, 42);

    // Negative twin 1: `f64 in Seconds` without a declared `+` rejects.
    let missing_f64 = Program::try_of(&[(
        "product/main.omg",
        "domain f64::Seconds;
machine sum_f64(a: f64 in Seconds, b: f64 in Seconds) -> f64 in Seconds { a + b }",
    )])
    .err()
    .expect("f64 in Seconds without declared + must reject");
    assert!(
        missing_f64.message.contains("with no declared `+`"),
        "{missing_f64:?}"
    );

    // Negative twin 2: `i32 in Delta` without a declared `+` rejects.
    let missing_i32 = Program::try_of(&[(
        "product/main.omg",
        "domain i32::Delta;
machine sum_i32(a: i32 in Delta, b: i32 in Delta) -> i32 in Delta { a + b }",
    )])
    .err()
    .expect("i32 in Delta without declared + must reject");
    assert!(
        missing_i32.message.contains("with no declared `+`"),
        "{missing_i32:?}"
    );
}
