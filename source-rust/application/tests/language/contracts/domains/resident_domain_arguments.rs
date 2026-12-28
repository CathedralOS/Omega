// Verifies that core memory `Resident` and `EachAt` preserve their exact
// placement/value domain indices and linear custody across existential
// packages, forwards, splits, merges, and retirement contracts.

#[path = "../../../support/program.rs"]
mod program;

const DOMAINS: &str = r#"use {omega}/language/core/memory/region.omg as region;
use {omega}/language/core/memory/resident.omg as resident;
use {omega}/language/core/memory/each.omg as each;
use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/memory/access.omg as access;
use {omega}/language/core/types/reflect.omg as reflect;

data Word { value: u64; }
domain Word::Placed access WordAccess;
domain Word::Other access WordAccess;
data WordPlacement = Word in Word::Placed;
WordAccess satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan reaches none {
        |access|::new_plan(@schema, |layout|::Issuance::Unrestricted)
    }
}
"#;

const RESIDENT_RETURN: &str = r#"machine carry(
    input: @|resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, WordPlacement, 4096> in |resident|::Resident::Live<|resident|::Movable>
) -> @|resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Word in Word::Placed, 4096> in |resident|::Resident::Live<|resident|::Movable> { input }"#;

fn inspect(declaration: &str) -> (std::process::Output, String) {
    let source = format!("{DOMAINS}\n{declaration}\nmachine main() {{}}");
    program::invoke(&source, &["psi", "inspect", "--machine", "carry"])
}

#[test]
fn an_owned_package_retains_the_resident_theory_of_its_own_hidden_type() {
    let direct = "data Receipt<some S> [linear] {
        addr: address;
        storage [erased]: |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, S, addr> in |resident|::Resident::Live<|resident|::Movable>;
    }";
    let nested = "data Owner<T> [linear] {
        addr: address;
        storage [erased]: |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, T, addr> in |resident|::Resident::Live<|resident|::Movable>;
    }
    data Receipt<some S> [linear] { returned: Owner<S>; }";
    for declaration in [direct, nested] {
        let (output, report) = inspect(&format!(
            "{declaration}\nmachine carry(value: Receipt) -> Receipt {{ move value }}"
        ));
        assert!(output.status.success(), "{declaration}\n{report}");
        assert!(report.contains("psi selected_machine=carry"), "{report}");
    }
    let (output, report) = inspect(&format!(
        "{direct}\n
        machine carry(value: Receipt) -> |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, u8, 4096> in |resident|::Resident::Live<|resident|::Movable> {{
            let {{ addr as _, storage }} = move value;
            move storage
        }}"
    ));
    assert!(!output.status.success(), "{report}");
}

fn change_result(source: &str) -> String {
    source.replace("Word in Word::Placed, 4096>", "Word in Word::Other, 4096>")
}

#[test]
fn a_resident_forward_preserves_its_exact_domain_argument() {
    let (output, report) = inspect(RESIDENT_RETURN);
    assert!(output.status.success(), "{report}");
    assert!(report.contains("psi selected_machine=carry"), "{report}");

    let (output, report) = inspect(&change_result(RESIDENT_RETURN));
    assert!(!output.status.success(), "{report}");
    let (expected, carried) = report
        .lines()
        .find_map(|line| line.split_once("but this value carries"))
        .expect(&report);
    assert!(
        expected.contains("Word::Other") && carried.contains("Word::Placed"),
        "{report}"
    );
}

#[test]
fn an_owned_resident_return_names_both_mismatched_domain_arguments() {
    let owned = RESIDENT_RETURN.replace("@|resident|::Resident", "|resident|::Resident");
    let (output, report) = inspect(&owned);
    assert!(output.status.success(), "{report}");

    let (output, report) = inspect(&change_result(&owned));
    assert!(!output.status.success(), "{report}");
    let (expected, carried) = report
        .lines()
        .find_map(|line| line.split_once("but this value carries"))
        .expect(&report);
    assert!(expected.contains("Word::Other"), "{report}");
    assert!(carried.contains("Word::Placed"), "{report}");
}

#[test]
fn a_generic_forward_keeps_the_resident_value_type_selected_by_its_caller() {
    let (output, report) = inspect(
        r#"
machine forward<T, addr: address>(
    input: |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, T, addr> in |resident|::Resident::Live<|resident|::Movable>
) -> |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, T, addr> in |resident|::Resident::Live<|resident|::Movable> {
    input
}
machine carry(
    input: |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, WordPlacement, 4096> in |resident|::Resident::Live<|resident|::Movable>
) -> |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, WordPlacement, 4096> in |resident|::Resident::Live<|resident|::Movable> {
    forward::<WordPlacement, 4096>(input)
}"#,
    );
    assert!(output.status.success(), "{report}");
}

#[test]
fn split_and_merge_each_roundtrip_preserves_geometry_and_rejects_broken_contracts() {
    let source = r#"
data WordSpan [linear] {
    base: address;
    start: u64;
    end: u64;
    live [erased]: |each|::EachAt<|region|::ActiveVirtual, |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Word, base> in |resident|::Resident::Live<|resident|::Movable>, base, 8u64, start, end> in |each|::EachAt::Custody;
}
machine carry(input: WordSpan, cut: u64) -> WordSpan
requires input.start <= cut, cut <= input.end
{
    let { base, start, end, live } = move input;
    let parts: |each|::EachAtParts<|region|::ActiveVirtual, |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Word, base> in |resident|::Resident::Live<|resident|::Movable>, base, 8u64, start, cut, end> =
        |each|::split_at::<|region|::ActiveVirtual, |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Word, base> in |resident|::Resident::Live<|resident|::Movable>, base, 8u64, start, end, cut>(move live);
    let { left, right } = move parts;
    let joined: |each|::EachAt<|region|::ActiveVirtual, |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Word, base> in |resident|::Resident::Live<|resident|::Movable>, base, 8u64, start, end> in |each|::EachAt::Custody =
        |each|::merge_at::<|region|::ActiveVirtual, |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Word, base> in |resident|::Resident::Live<|resident|::Movable>, base, 8u64, start, cut, cut, end, start, end>(move left, move right);
    WordSpan { base: base, start: start, end: end, live: move joined }
}"#;
    let (output, report) = inspect(source);
    assert!(output.status.success(), "{report}");

    let unchecked = source.replace("requires input.start <= cut, cut <= input.end", "");
    let (output, report) = inspect(&unchecked);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("cannot prove requires"), "{report}");
}

#[test]
fn an_empty_each_retires_only_when_start_equals_end() {
    let source = r#"
data WordSpan [linear] {
    base: address;
    start: u64;
    end: u64;
    live [erased]: |each|::EachAt<|region|::ActiveVirtual, |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Word, base> in |resident|::Resident::Live<|resident|::Movable>, base, 8u64, start, end> in |each|::EachAt::Custody;
}
machine carry(input: WordSpan)
requires input.start == input.end
{
    let { base, start, end, live } = move input;
    |each|::retire_empty_at::<|region|::ActiveVirtual, |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Word, base> in |resident|::Resident::Live<|resident|::Movable>, base, 8u64, start, end>(move live);
}"#;
    let (output, report) = inspect(source);
    assert!(output.status.success(), "{report}");

    let nonempty = source.replace(
        "requires input.start == input.end",
        "requires input.start < input.end",
    );
    let (output, report) = inspect(&nonempty);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("cannot prove requires"), "{report}");
}

#[test]
fn merge_vacant_moves_the_left_owner_before_evaluating_the_right_operand() {
    let source = r#"
data Window [linear] {
    base: address;
    length: u64;
    region [erased]: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, base, length> in |region|::Region::Backed & |region|::Region::Vacant;
}
machine carry(only: Window) -> Window
requires only.length == 0u64
{
    let { base, length, region as r } = move only;
    let joined: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, base, length> in |region|::Region::Backed & |region|::Region::Vacant =
        |region|::merge_vacant::<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, base, length, base, length, base, length>(move r, move r);
    Window { base: base, length: length, region: move joined }
}"#;
    let (output, report) = inspect(source);
    assert!(!output.status.success(), "{report}");
}
