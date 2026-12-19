//! Pair coverage over the composable integer core, plus constrained interactions.
//! Every cell runs both twins against all three CLI paths (the seventh axis).
#[path = "support/project.rs"]
mod project;

fn twins(name: &str, program: &str, from: &str, to: &str, diagnostic: &str) {
    assert_eq!(program.matches(from).count(), 1, "{name}: {from}");
    let refused = program.replace(from, to);
    assert_ne!(program, refused);
    let host = target::TargetProfile::host_if_supported()
        .unwrap()
        .target_name();
    let provider = if program.contains("boundary trait Service") {
        format!("Build::select_provider::<|app|::Service, |app|::Actual>(builder, {host});")
    } else {
        String::new()
    };
    let group_provider = provider.replace(");", ", group);");
    let build = format!(
        "use main.omg as app;
machine build(builder: @mutable BuildPlan) {{
    builder.product = BuildProduct::Application {{ name: \"semantic_array\" }};
    {provider}
    Build::bind(builder, {host}::ProgramEntry, |app|::main);
    let group: TestGroup = builder.tests.group::<|app|::Checks::interaction>();
    {group_provider}
}}"
    );
    for (source, expected) in [(program, 0), (refused.as_str(), 1)] {
        let scratch = project::stage(
            "semantic-array",
            &[("build.omg", &build), ("main.omg", source)],
        );
        for arguments in [
            &["--check", "build.omg"][..],
            &["run", "build.omg"],
            &["build", "--compare-tests", "build.omg"],
        ] {
            let output = project::omega(scratch.path(), arguments);
            let report = format!(
                "{}{}",
                String::from_utf8_lossy(&output.stdout),
                String::from_utf8_lossy(&output.stderr)
            );
            let context = || format!("{name} {arguments:?}\n{source}\n{report}");
            // run reserves 200 for a Psi compile refusal, distinct from guest failure.
            let status = if expected == 1 && arguments[0] == "run" {
                200
            } else {
                expected
            };
            assert_eq!(output.status.code(), Some(status), "{}", context());
            for failure in [
                "panicked",
                "internal compiler error",
                "ICE:",
                "stack backtrace",
                "compiler defect:",
            ] {
                assert!(!report.contains(failure), "{}", context());
            }
            if expected == 1 {
                assert!(
                    report.contains(diagnostic) && !report.contains("passed on"),
                    "{}",
                    context()
                );
            } else if arguments[0] == "run" {
                assert!(report.is_empty(), "{}", context());
            } else if arguments[0] == "build" {
                assert!(
                    report.lines().any(|line| line
                        .contains("test `probe` in group `Checks::interaction`")
                        && line.contains("passed on Psi interpreter, native")
                        && line.contains("native/Psi comparison agrees")),
                    "{}",
                    context()
                );
            }
        }
    }
}

fn registered(body: &str, effects: &str) -> String {
    let marker = if effects.contains("blocks?") {
        "blocks? "
    } else if effects.contains("suspends?") {
        "suspends? "
    } else {
        ""
    };
    format!(
        "{body}\ntrait Checks {{ machine interaction() {effects}; }}
machine probe() satisfies Checks::interaction {effects} {{ {marker}main(); }}"
    )
}

// The full width × storage × arithmetic product gives the high-risk triples.
// Rotate the remaining factors independently, then check every projection.
const WIDTHS: [u32; 6] = [8, 13, 16, 32, 64, 128];
const LEVELS: [usize; 6] = [WIDTHS.len(), 5, 3, 3, 4, 3];
type Row = [usize; 6];

fn rows() -> Vec<Row> {
    let mut rows = Vec::new();
    for width in 0..WIDTHS.len() {
        for storage in 0..LEVELS[1] {
            for policy in 0..LEVELS[5] {
                let contract = (width + storage + policy) % 3;
                let flow = (width + 2 * storage + policy) % 3;
                let call = (width + storage + 3 * policy) % 4;
                rows.push([width, storage, contract, flow, call, policy]);
            }
        }
    }
    rows
}

#[test]
fn every_pair_and_selected_triples_are_present() {
    let rows = rows();
    for (left, &left_count) in LEVELS.iter().enumerate() {
        for (right, &right_count) in LEVELS.iter().enumerate().skip(left + 1) {
            let mut seen = vec![false; left_count * right_count];
            for row in &rows {
                seen[row[left] * right_count + row[right]] = true;
            }
            assert!(seen.iter().all(|covered| *covered), "axes {left}, {right}");
        }
    }
    for axes in [[0, 1, 5], [1, 2, 5], [2, 3, 4]] {
        let mut triples = rows
            .iter()
            .map(|row| axes.map(|axis| row[axis]))
            .collect::<Vec<_>>();
        triples.sort_unstable();
        triples.dedup();
        assert_eq!(
            triples.len(),
            axes.map(|axis| LEVELS[axis]).iter().product::<usize>(),
            "{axes:?}"
        );
    }
}

fn integer([width, storage, contract, flow, call, policy]: Row) {
    let bits = WIDTHS[width];
    let maximum = u128::MAX >> (128 - bits);
    let (operator, input, expected) =
        [("+", 41, 42), ("+%", maximum, 0), ("+|", maximum, maximum)][policy];
    let (transport, observe) = [
        (
            "data Cell [copy] { word: Word; }",
            "let cell: Cell = Cell { word: sent }; let copied: Cell = cell; let observed: Word = copied.word; let original: Word = cell.word;",
        ),
        (
            "machine read(slot: @Word) -> Word { $slot }",
            "let observed: Word = read(@sent);",
        ),
        (
            "machine store(slot: @mutable Word, value: Word) { $slot = value; }",
            "mutable slot: Word = 0; store(@mutable slot, sent); let observed: Word = slot;",
        ),
        (
            "machine fill(slot: @write Word, value: Word) { $slot = value; }",
            "mutable slot: Word; fill(@write slot, sent); let observed: Word = slot;",
        ),
        (
            "machine read(slice: @[Word]) -> Word requires slice.length >= 2 { slice[1] }",
            "mutable pair: [Word; 2] = [3, 4]; let view: @mutable [Word] = @mutable pair[..]; view[1] = sent; let observed: Word = read(@pair[..]);",
        ),
    ][storage];
    let (dispatch, send) = [
        (
            "machine pass(value: Word) -> Word reaches none { value }",
            "pass(seed)",
        ),
        (
            "machine pass<T>(value: T) -> T reaches none { move value }",
            "pass::<Word>(seed)",
        ),
        (
            "data Callback = machine(value: Word) -> Word reaches none;
machine pass(value: Word) -> Word reaches none { value }
machine invoke(callback: Callback, value: Word) -> Word invokes callback { callback(value) }",
            "invoke(pass, seed)",
        ),
        (
            "trait Channel { machine send(value: Word) -> Word; }
Local satisfies Channel { machine send(value: Word) -> Word { value } }
machine invoke<const Send: Channel::send>(value: Word) -> Word { Send(value) }",
            "invoke::<Local::send>(seed)",
        ),
    ][call];
    let (obligation, checked, diagnostic) = [
        (
            "machine admit(value: Word) -> Word requires value == INPUT ensures result == value { value }",
            "admit(value)",
            "cannot prove requires contract for call admit",
        ),
        (
            "data Valid requires self.word == INPUT { word: Word; }",
            "(Valid { word: value }).word",
            "cannot prove requires clause 1 of a data type",
        ),
        (
            "domain Word::Valid requires self == INPUT;",
            "(value as +Valid) as -Valid",
            "cannot prove the value of this cast is in the domain it adds",
        ),
    ][contract];
    let calculation = format!("({checked}) {operator} 1u{bits}");
    let route = [
        format!("transition value == INPUT {{ true -> ({calculation}), false -> 5 }}"),
        format!("match value == INPUT {{ true -> ({calculation}), false -> 5 }}"),
        format!(
            "transition value == INPUT {{ true -> advance(value), false -> 5 }}
        machine advance(value: Word) -> Word requires value == INPUT {{ {calculation} }}"
        ),
    ];
    let copy_check = if storage == 0 {
        " && original == INPUT"
    } else {
        ""
    };
    let body = format!(
        "{dispatch}
{transport}
{obligation}
machine calculate(value: Word) -> Word {{ {} }}
machine main() crashes? Trap {{
    let seed: Word = INPUT;
    let sent: Word = {send};
    {observe}
    transition calculate(observed) == {expected}u{bits}{copy_check} {{
        true -> done(), false -> wrong()
    }}
    machine done() {{}}
    machine wrong() crashes Trap {{ crash Trap; }}
}}",
        route[flow]
    )
    .replace("Word", &format!("u{bits}"))
    .replace("INPUT", &format!("{input}u{bits}"));
    let guard = if flow == 1 {
        "match value =="
    } else {
        "transition value =="
    };
    let name =
        format!("u{bits} {operator} storage={storage} contract={contract} flow={flow} call={call}");
    twins(
        &name,
        &registered(&body, "crashes? Trap"),
        guard,
        &guard.replace("==", "!="),
        if flow == 2 {
            "cannot prove requires contract for call advance"
        } else {
            diagnostic
        },
    );
}

// Independent projections give each width its own failure report and
// let the test runner bound parallel CLI work.
macro_rules! integer_tests {
    ($($name:ident: $bits:literal),+) => {
        $(
            #[test]
            fn $name() {
                let mut count = 0;
                for row in rows().into_iter().filter(|row| WIDTHS[row[0]] == $bits) {
                    integer(row);
                    count += 1;
                }
                assert_eq!(count, LEVELS[1] * LEVELS[5]);
            }
        )+
    };
}
integer_tests!(word8: 8, word13: 13, word16: 16, word32: 32, word64: 64, word128: 128);

fn fixture(name: &str, body: &str, effects: &str, from: &str, to: &str, diagnostic: &str) {
    twins(name, &registered(body, effects), from, to, diagnostic);
}

#[test]
fn linear_sum_and_sibling_move() {
    fixture(
        "partial move",
        include_str!("fixtures/semantic_array/run/ownership/main.omg"),
        "crashes? Trap",
        "pair.right.word",
        "pair.left.word",
        "owned storage is used after its value was transferred or consumed",
    );
}

#[test]
fn sibling_snapshot() {
    fixture(
        "snapshot",
        include_str!("fixtures/semantic_array/run/snapshot/main.omg"),
        "crashes? Trap",
        "old(pair.right)",
        "old(pair.left)",
        "cannot prove ensures contract for exit from change",
    );
}

#[test]
fn ranked_slice() {
    fixture(
        "rank",
        include_str!("fixtures/semantic_array/run/rank/main.omg"),
        "crashes? Trap",
        "count(bytes, remaining - 1u64,",
        "count(bytes, remaining,",
        "cannot prove termination",
    );
}

#[test]
fn atomic_domain_and_ordering() {
    let body = include_str!("fixtures/semantic_array/run/atomic/main.omg");
    for (from, to, reason) in [
        ("load(Receive)", "load(Publish)", "atomic load cannot use"),
        (", Publish)", ", Receive)", "atomic store cannot use"),
        (
            "42u32 as +Small",
            "43u32 as +Small",
            "cannot prove the value of this cast is in the domain it adds",
        ),
    ] {
        fixture(from, body, "crashes? Trap", from, to, reason);
    }
}

#[test]
fn packed_domain_and_byte_view() {
    let body = include_str!("fixtures/semantic_array/run/packed/main.omg");
    fixture(
        "packed mode",
        body,
        "crashes? Trap",
        "5u3 as +Mode",
        "4u3 as +Mode",
        "cannot prove the value of this cast is in the domain it adds",
    );
    fixture(
        "overlap",
        body,
        "crashes? Trap",
        "destination_lsb: 3",
        "destination_lsb: 2",
        "overlap",
    );
}

#[test]
fn access_policy_and_call_chain() {
    fixture(
        "issuer",
        include_str!("fixtures/domains/run/access_plan_issuer/main.omg"),
        "crashes? Trap",
        "callable(stamp)",
        "callable(unrelated)",
        "not one of the domain's establishment routes",
    );
}

#[test]
fn service_reach_and_exact_subtraction() {
    let body = include_str!("fixtures/semantic_array/run/boundary/main.omg");
    let effects = "reaches Service crashes? Trap";
    fixture(
        "reach",
        body,
        effects,
        "difference() -> u64 reaches Service",
        "difference() -> u64 reaches none",
        "service reach",
    );
    fixture(
        "bound",
        body,
        effects,
        "read() - 42u64",
        "read() - 43u64",
        "may overflow",
    );
}

#[test]
fn fixed_activation_and_never() {
    let body = include_str!("fixtures/semantic_array/run/activation/main.omg");
    let effects = "blocks? crashes? Trap crashes? Abort terminates?";
    fixture(
        "prepare",
        body,
        effects,
        "ActivationStorage::Fixed",
        "ActivationStorage::Split",
        "differs from the parameter's generic application",
    );
    fixture(
        "blocking step",
        body,
        effects,
        "match blocks? |activation|",
        "match |activation|",
        "call may block",
    );
}

#[test]
fn phantom_distance_through_suspending_callable() {
    for carrier in ["f32", "f64"] {
        let body =
            include_str!("fixtures/semantic_array/run/float/main.omg").replace("f32", carrier);
        let effects = "crashes? Trap suspends?";
        fixture(
            carrier,
            &body,
            effects,
            " as +Distance",
            "",
            "type carries no domain",
        );
        fixture(
            carrier,
            &body,
            effects,
            "suspends? callback(value)",
            "callback(value)",
            "call may suspend",
        );
    }
}

#[test]
fn signed_one_bit_borrow() {
    fixture(
        "i1",
        include_str!("fixtures/semantic_array/run/signed/main.omg"),
        "crashes? Trap",
        "+%",
        "+",
        "may overflow",
    );
}

#[test]
fn linear_sibling_across_generic_call() {
    fixture(
        "affine sibling",
        include_str!("fixtures/semantic_array/run/loan/main.omg"),
        "crashes? Trap",
        "pair.right.word",
        "pair.left.word",
        "owned storage is used after its value was transferred or consumed",
    );
}

#[test]
fn suspending_sum_result() {
    let body = include_str!("fixtures/semantic_array/run/measure/main.omg");
    let effects = "crashes? Trap suspends?";
    fixture(
        "sum qualification",
        body,
        effects,
        " as +Distance",
        "",
        "type carries no domain",
    );
    fixture(
        "sum effect",
        body,
        effects,
        "suspends? scale",
        "scale",
        "call may suspend",
    );
}

#[test]
fn phantom_float_callback() {
    for carrier in ["f32", "f64"] {
        let body =
            include_str!("fixtures/semantic_array/run/distance/main.omg").replace("f32", carrier);
        fixture(
            carrier,
            &body,
            "crashes? Trap",
            " as +Distance",
            "",
            "type carries no domain",
        );
    }
}
