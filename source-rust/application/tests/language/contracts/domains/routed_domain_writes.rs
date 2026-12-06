//! Issuance names the machines that add a domain. The field writer rule
//! decides which machines may change a value that already carries it.

use super::project;

const DECLARATIONS: &str = r#"
use {omega}/language/core/layout.omg;
use {omega}/language/core/reflect/reflect.omg;
use {omega}/language/core/access/access.omg;

data Ticket { amount: u32; }
data Stub { ticket: Ticket in Stamped; count: u32; }
domain Ticket::Stamped access TicketPolicy;

TicketPolicy satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan reaches none {
        mutable plan: |layout|::AccessPlan = |access|::new_plan(
            @schema, |layout|::Issuance::Only { routes: [|reflect|::callable(stamp)] });
        |access|::allow_writers(@mutable plan, |reflect|::field(Ticket::amount), WRITERS);
        plan
    }
}

machine stamp(raw: Ticket) -> Ticket in Stamped { raw as +Stamped }
"#;

fn check(policy: &str, operation: &str, entry: &str) -> (bool, String) {
    let source = format!("{policy}\n{operation}\npublic machine main() {{ {entry} }}");
    project::check(
        "issued-field-writers",
        &[
            (
                "build.omg",
                include_str!("../../../fixtures/domains/run/access_plan_issuer/build.omg"),
            ),
            ("main.omg", &source),
        ],
        &[
            "--check",
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
            "build.omg",
        ],
    )
}

const CHANGE: &str = "machine change(ticket: @mutable Ticket in Stamped) { ticket.amount = 9u32; }";
const ENTRY: &str =
    "mutable ticket: Ticket in Stamped = stamp(Ticket { amount: 1u32 }); change(@mutable ticket);";

#[test]
fn a_field_writer_can_change_an_issued_ticket_but_cannot_mint_one() {
    let policy = DECLARATIONS.replace("WRITERS", "[|reflect|::callable(change)]");
    let (ok, report) = check(&policy, CHANGE, ENTRY);
    assert!(ok, "{report}");

    let issuer_writes = policy.replace(
        "{ raw as +Stamped }",
        "{ mutable issued: Ticket in Stamped = raw as +Stamped; issued.amount = 9u32; issued }",
    );
    let (ok, report) = check(&issuer_writes, CHANGE, ENTRY);
    assert!(!ok && report.contains("not allowed to write"), "{report}");

    let sealed = DECLARATIONS.replace("WRITERS", "[|reflect|::callable(stamp)]");
    let (ok, report) = check(&sealed, CHANGE, ENTRY);
    assert!(!ok && report.contains("not allowed to write"), "{report}");

    let (ok, report) = check(
        &policy,
        "machine change(raw: Ticket) -> Ticket in Stamped { raw as +Stamped }",
        "let ticket: Ticket in Stamped = change(Ticket { amount: 1u32 });",
    );
    assert!(
        !ok && report.contains("not one of the domain's establishment routes"),
        "{report}"
    );
}

#[test]
fn sealing_a_field_protects_its_mutable_loans_and_leaves_siblings_writable() {
    let lend = "machine set(amount: @mutable u32) { $amount = 9u32; }
        machine change(stub: @mutable Stub) { set(@mutable stub.ticket.amount); }";
    let entry = "let ticket: Ticket in Stamped = stamp(Ticket { amount: 1u32 });
        mutable stub: Stub = Stub { ticket: ticket, count: 0u32 }; change(@mutable stub);";
    let policy = DECLARATIONS.replace("WRITERS", "[|reflect|::callable(change)]");
    let (ok, report) = check(&policy, lend, entry);
    assert!(ok, "{report}");

    let sealed = DECLARATIONS.replace("WRITERS", "[]");
    let (ok, report) = check(&sealed, lend, entry);
    assert!(!ok && report.contains("not allowed to write"), "{report}");
    let (ok, report) = check(
        &sealed,
        "machine change(stub: @mutable Stub) { stub.count = 2u32; }",
        entry,
    );
    assert!(ok, "{report}");
}

#[test]
fn issuance_alone_allows_an_ordinary_field_write() {
    let policy = DECLARATIONS
        .lines()
        .filter(|line| !line.contains("allow_writers"))
        .collect::<Vec<_>>()
        .join("\n");
    let (ok, report) = check(
        &policy,
        "machine change(ticket: Ticket in Stamped) -> Ticket in Stamped {
            mutable held: Ticket in Stamped = ticket; held.amount = 9u32; held
        }",
        "let ticket: Ticket in Stamped = stamp(Ticket { amount: 1u32 });
         let changed: Ticket in Stamped = change(ticket);",
    );
    assert!(ok, "{report}");
}

#[test]
fn a_selected_scalar_observation_preserves_a_write_sealed_ticket() {
    let policy = DECLARATIONS.replace("WRITERS", "[]");
    let build = r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "sealed_observation" };
    Build::select_provider::<|app|::Clock, |app|::ClockProvider>(builder, linux_x86_64);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
}"#;
    for (loan, extra, allowed) in [
        ("@", "", true),
        ("@mutable ", "ticket.amount = 0u32;", false),
    ] {
        let main = format!(
            r#"{policy}
public boundary trait Clock {{ machine tick() -> u32 reaches none; }}
public ClockProvider satisfies Clock {{ machine tick() -> u32 {{ 0u32 }} }}
machine observe(ticket: {loan}Ticket in Stamped) -> u32 {{
    let tick: u32 = Clock::tick();
    {extra}
    ticket.amount +% tick
}}
public machine main() {{
    mutable ticket: Ticket in Stamped = stamp(Ticket {{ amount: 8u32 }});
    _ = observe({loan}ticket);
}}"#
        );
        let (ok, report) = project::check(
            "sealed-observation",
            &[("main.omg", main.as_str()), ("build.omg", build)],
            &["--check", "--target", "linux_x86_64", "build.omg"],
        );
        assert_eq!(ok, allowed, "{report}");
        if !allowed {
            assert!(report.contains("not allowed to write"), "{report}");
        }
    }
}
