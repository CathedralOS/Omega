// Verifies that mutable omission (`..`) opens restoration windows for default-domain
// predicates, borrowed fields, and issuer-controlled fields until later writes repair them.

use super::program;

const DOMAIN: &str =
    include_str!("../../../fixtures/ownership/run/mutable_omission_domain/main.omg");
const BORROW: &str =
    include_str!("../../../fixtures/ownership/run/mutable_omission_borrow/main.omg");

#[test]
fn repairing_an_omitted_field_establishes_its_domain() {
    program::assert_silent_return(DOMAIN);
}

#[test]
fn repairing_an_omitted_reference_installs_the_actual_lender() {
    program::assert_silent_return(BORROW);
}

#[test]
fn mutable_assignment_can_open_a_new_initialization_window() {
    let source = DOMAIN.replace(
        "mutable limits: Bounds = Bounds { lower: 5, .. };",
        "mutable limits: Bounds = Bounds { lower: 1, upper: 2 };\n    limits = Bounds { lower: 5, .. };",
    );
    program::assert_silent_return(&source);
}

#[test]
fn the_selected_case_can_restore_its_omitted_payload() {
    let (_, entry) = DOMAIN.split_once("machine main()").unwrap();
    let source = String::from(
        "data Bounds requires (self in Bounds::Set) && self.upper > self.lower {
    case Empty;
    case Set(lower: u32, upper: u32);
}
machine main()",
    ) + &entry.replace("= Bounds {", "= Bounds::Set {");
    program::assert_silent_return(&source);
}

fn refused(source: &str, why: &str) {
    let (output, report) = program::invoke(source, &["--check"]);
    assert!(!output.status.success() && report.contains(why), "{report}");
}

#[test]
fn immutable_and_nested_literals_must_establish_their_domain_immediately() {
    let immutable = DOMAIN
        .replace("mutable limits:", "let limits:")
        .replace("limits.upper = 7u32;", "");
    refused(&immutable, "cannot prove requires clause 1 of a data type");

    let nested = "data Bounds requires self.upper > self.lower { lower: u32; upper: u32; }
data Settings { limits: Bounds; other: u32; }
machine main() { mutable settings: Settings = Settings { limits: Bounds { lower: 5, .. }, .. }; }";
    refused(nested, "cannot prove requires clause 1 of a data type");
}

#[test]
fn observing_borrowing_or_leaving_an_open_domain_fails_at_consumption() {
    for premature in [
        "let observed: u32 = limits.upper;",
        "let borrowed: @Bounds = @limits;",
    ] {
        let source = DOMAIN.replace(
            "limits.upper = 7u32;",
            &format!("{premature}\n    limits.upper = 7u32;"),
        );
        refused(&source, "open default-domain invariant window");
    }

    let scope_exit = "data Bounds requires self.upper > self.lower { lower: u32; upper: u32; }
machine main() { mutable limits: Bounds = Bounds { lower: 5, .. }; }";
    refused(scope_exit, "open default-domain invariant window");
}

#[test]
fn immutable_literals_cannot_supply_a_reference_from_zero() {
    let immutable = BORROW
        .replace("mutable reading:", "let reading:")
        .replace("reading.at = input;", "");
    refused(&immutable, "zeroed storage supplies no borrowed reference");
}

#[test]
fn observing_borrowing_or_leaving_a_hole_requires_the_missing_field() {
    for premature in [
        "let observed: @'r u8 = reading.at;",
        "let borrowed: @Reading<'r> = @reading;",
    ] {
        let source = BORROW.replace(
            "reading.at = input;",
            &format!("{premature}\n    reading.at = input;"),
        );
        refused(&source, "uninitialized");
    }
    let scope_exit = BORROW.replace(
        "reading.at = input;\n    let installed: @'r u8 = reading.at;\n    $installed",
        "$input",
    );
    refused(&scope_exit, "uninitialized");
}

#[test]
fn a_later_write_restores_the_omitted_childs_own_requirement() {
    let source = r#"data Positive requires self.value > 0 { value: u32; }
data Settings { code: u32; limit: Positive; }
machine main() crashes? Trap {
    mutable settings: Settings = Settings { code: 3, .. };
    settings.limit.value = 19u32;
    transition settings.code == 3u32 && settings.limit.value == 19u32 {
        true -> done(), false -> wrong()
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}"#;
    program::assert_silent_return(source);
}

#[test]
fn the_installed_callable_runs_after_its_field_is_filled() {
    let source = r#"data Action = machine(input: u8) -> u8 reaches none;
data Worker { action: Action; }
machine pass(input: u8) -> u8 reaches none { input }
machine main() crashes? Trap {
    mutable worker: Worker = Worker { .. };
    worker.action = pass;
    transition invoke worker.action(17u8) == 17u8 { true -> done(), false -> wrong() }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}"#;
    program::assert_silent_return(source);
}

#[test]
fn replacing_a_field_can_leave_a_hole_for_a_new_lender() {
    let source = r#"data Reading<'r> { at: @'r u8; }
data Meter<'r> { reading: Reading<'r>; }
machine read<'r>(input: @'r u8, previous: @'r u8) -> u8 {
    mutable meter: Meter<'r> = Meter { reading: Reading { at: previous } };
    meter.reading = Reading { .. };
    meter.reading.at = input;
    let installed: @'r u8 = meter.reading.at;
    $installed
}
machine main() crashes? Trap {
    let first: u8 = 9;
    let next: u8 = 17;
    transition read(@next, @first) == 17u8 { true -> done(), false -> wrong() }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}"#;
    program::assert_silent_return(source);
}

const QUALIFIED: &str = r#"domain u8::Positive requires self > 0u8;
data Counter { n: u8 in Positive; }
machine main() crashes? Trap {
    mutable counter: Counter = Counter { .. };
    counter.n = 17u8 as +Positive;
    transition (counter.n as -Positive) == 17u8 { true -> done(), false -> wrong() }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}"#;

#[test]
fn a_qualified_scalar_keeps_its_zero_bits_until_a_qualified_store() {
    program::assert_silent_return(QUALIFIED);
    let includes_zero = QUALIFIED
        .replace("self > 0u8", "self <= 17u8")
        .replace("counter.n = 17u8 as +Positive;", "")
        .replace("== 17u8", "== 0u8");
    program::assert_silent_return(&includes_zero);
}

#[test]
fn a_qualified_scalar_cannot_be_read_before_its_predicate_holds() {
    let premature = QUALIFIED.replace(
        "counter.n = 17u8 as +Positive;",
        "let early: u8 = counter.n as -Positive;\n    counter.n = 17u8 as +Positive;",
    );
    refused(&premature, "open default-domain invariant window");

    let immutable = QUALIFIED
        .replace("mutable counter:", "let counter:")
        .replace("counter.n = 17u8 as +Positive;", "");
    refused(
        &immutable,
        "cannot prove the value of this cast is in the domain it adds",
    );
}

const QUALIFIED_STRUCTURAL: &str = r#"data Cell { n: u8; }
domain Cell::Positive requires self.n > 0u8;
data Owner { cell: Cell in Positive; }
machine main() crashes? Trap {
    mutable owner: Owner = Owner { .. };
    owner.cell.n = 17u8;
    transition owner.cell.n == 17u8 { true -> pass(), false -> fail() }
    machine pass() {}
    machine fail() crashes Trap { crash Trap; }
}"#;

#[test]
fn a_qualified_structural_field_closes_at_its_repaired_child() {
    let source = QUALIFIED_STRUCTURAL;
    program::assert_silent_return(source);
    let premature = source.replace(
        "owner.cell.n = 17u8;",
        "let early: u8 = owner.cell.n; owner.cell.n = 17u8;",
    );
    refused(&premature, "open default-domain invariant window");
}

// Zero already satisfies a marker domain with no predicate, issuer or
// prerequisite, so an uninitialized local may carry one; a predicated
// domain's zero still has to be repaired inside a field before use.
#[test]
fn an_uninitialized_local_carries_a_marker_domain_but_not_a_predicate() {
    let marker = r#"data Counter [copy] { code: i32; }
domain Counter::Ready;
domain Counter::ReadyAlias = Ready;
machine main() {
    let counter: Counter in Counter::ReadyAlias;
    let observed: i32 = counter.code;
}"#;
    program::assert_silent_return(marker);
    let predicated = marker.replace(
        "domain Counter::Ready;",
        "domain Counter::Ready requires self.code > 0;",
    );
    refused(
        &predicated,
        "domain `Counter::Ready` requires `self.code > 0`",
    );
}

#[test]
fn a_qualified_array_owes_each_omitted_element() {
    let source = r#"domain u8::Positive requires self > 0u8;
data Owner { cells: [u8 in Positive; 2]; }
machine main() crashes? Trap {
    mutable owner: Owner = Owner { .. };
    owner.cells[0] = 13u8 as +Positive;
    owner.cells[1] = 17u8 as +Positive;
    transition (owner.cells[0] as -Positive) == 13u8 && (owner.cells[1] as -Positive) == 17u8 {
        true -> pass(), false -> fail()
    }
    machine pass() {}
    machine fail() crashes Trap { crash Trap; }
}"#;
    program::assert_silent_return(source);
    let missing = source.replace("owner.cells[1] = 17u8 as +Positive;", "");
    refused(&missing, "open default-domain invariant window");
}

#[test]
fn an_omitted_issuer_controlled_field_requires_a_value_from_its_issuer() {
    let source = r#"use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg as reflect;
domain u8::Stamped requires self > 0u8 access |layout|::IssuedBy<|reflect|::callable(issue)>;
data Packet { id: u8 in Stamped; }
machine issue() -> u8 in Stamped { 3u8 as +Stamped }
machine main() crashes? Trap {
    mutable packet: Packet = Packet { .. };
    packet.id = issue();
    transition (packet.id as -Stamped) == 3u8 { true -> done(), false -> wrong() }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}"#;
    program::assert_silent_return(source);
    let forged = source.replace("packet.id = issue();", "packet.id = 3u8 as +Stamped;");
    refused(&forged, "not one of the domain's establishment routes");
    let premature = source.replace(
        "packet.id = issue();",
        "let early: u8 = packet.id as -Stamped;\n    packet.id = issue();",
    );
    refused(&premature, "uninitialized");
}

fn saved_module(source: &str) -> terminal_psi::TerminalModule {
    let scratch = platform_custody::temporary_directory::TemporaryDirectory::create(
        "mutable-default-receiver",
        false,
    )
    .unwrap();
    let artifact = scratch.path().join("counter.psi");
    let (output, report) = program::invoke(
        source,
        &[
            "psi",
            "inspect",
            "--machine",
            "main",
            "--output",
            artifact.to_str().unwrap(),
        ],
    );
    assert!(output.status.success(), "{report}");
    let bytes = std::fs::read(artifact).unwrap();
    let saved = terminal_codec::CanonicalTerminalArtifact::from_bytes(&bytes).unwrap();
    assert_eq!(saved.to_bytes(), bytes);
    saved.semantic_module().clone()
}

#[test]
fn saved_structural_defaults_cannot_escape_as_established_values() {
    let mut changed = saved_module(QUALIFIED_STRUCTURAL);
    let (machine, zero) = changed
        .machines
        .iter_mut()
        .find_map(|machine| {
            let zero = machine.operations().find_map(|operation| {
                let result = operation.result.structural()?;
                (matches!(
                    operation.kind,
                    terminal_psi::OperationKind::EstablishZeroedStructural {}
                ) && !result.qualifications.is_empty())
                .then_some(result.place)
            })?;
            Some((machine, zero))
        })
        .expect("the program provisions its qualified record field");
    let read = machine
        .blocks
        .iter_mut()
        .flat_map(|block| &mut block.operations)
        .find_map(|operation| match &mut operation.kind {
            terminal_psi::OperationKind::PrimitiveScalarRead { source, path } if path.len() > 1 => {
                Some((source, path))
            }
            _ => None,
        })
        .expect("the program reads the repaired child of the aggregate");
    *read.0 = zero;
    read.1.remove(0);
    let bytes = terminal_codec::encode_module(&changed).unwrap();
    let decoded = terminal_codec::decode_module(&bytes).unwrap();
    let refused = terminal_codec::sealing::prepare_received_execution(&decoded).unwrap_err();
    assert!(
        format!("{refused:?}").contains("provisional structural zero"),
        "{refused:?}"
    );
}

#[test]
fn saved_mutable_defaults_authenticate_zero_and_issuer_permission() {
    let original = saved_module(QUALIFIED);
    let (owner, field, zero) = original
        .machines
        .iter()
        .enumerate()
        .find_map(|(owner, machine)| {
            machine.operations().find_map(|operation| {
                let terminal_psi::OperationKind::EstablishRecord { fields } = &operation.kind
                else {
                    return None;
                };
                fields.iter().find_map(|field| match field.value {
                    terminal_psi::RecordFieldValue::PendingScalar { value } => {
                        Some((owner, field.field, value))
                    }
                    _ => None,
                })
            })
        })
        .expect("the omitted qualified field receives a plain zero");
    let expect_refusal = |module: &terminal_psi::TerminalModule, reason: &str| {
        let encoded =
            terminal_codec::encode_module(module).expect("the changed field is encodable");
        let error = terminal_codec::decode_module(&encoded).unwrap_err();
        assert!(format!("{error:?}").contains(reason), "{error:?}");
    };

    let mut changed = original.clone();
    let definition = changed.machines[owner]
        .blocks
        .iter_mut()
        .flat_map(|block| &mut block.operations)
        .find(|operation| {
            operation
                .result
                .scalar_ref()
                .is_some_and(|scalar| scalar.id == zero)
        })
        .expect("the constructor names its zero producer");
    definition.kind = terminal_psi::OperationKind::IntegerConstant {
        value: semantic_vocabulary::IntegerValue::Unsigned(1),
    };
    expect_refusal(&changed, "must store an unqualified zero");

    let mut denied = original.clone();
    let set = terminal_semantics::scalar_qualifications::field_qualifications(&denied, field);
    let domain =
        terminal_semantics::scalar_qualifications::qualification_domains(&denied, set).unwrap()[0];
    denied
        .types
        .scalar_qualifications
        .domains
        .iter_mut()
        .find(|row| row.id == domain)
        .expect("the saved field has its declared domain")
        .establishment_routes = Some(Vec::new());
    expect_refusal(&denied, "no authorized establishment route");
}

#[test]
fn an_omitted_shared_byte_view_starts_empty() {
    let source = r#"data Settings<'storage> { identifier: @'storage [u8]; }
machine main() crashes? Trap {
    mutable settings: Settings = Settings { .. };
    transition settings.identifier.length == 0 { true -> done(), false -> wrong() }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}"#;
    program::assert_silent_return(source);
}

#[test]
fn a_literal_without_the_omission_marker_is_rejected_for_its_missing_fields() {
    // `data_and_literals.md`, "Explicit field omission": without `..` a literal
    // supplies every runtime field, so leaving one out is the program's error,
    // named by field, and never a form the checker declines to judge.
    let source = "data Options { timeout_ms: u32; retries: u32; }
machine main() { let missing: Options = Options { timeout_ms: 1000 }; }";
    let (output, report) = program::invoke(source, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("this literal omits `retries`"), "{report}");
    assert!(!report.contains("not supported yet"), "{report}");

    let defaults = "data Options { timeout_ms: u32; retries: u32; }
machine main() { let defaults: Options = Options { timeout_ms: 1000, .. }; }";
    let (output, report) = program::invoke(defaults, &["--check"]);
    assert!(output.status.success(), "{report}");
}
