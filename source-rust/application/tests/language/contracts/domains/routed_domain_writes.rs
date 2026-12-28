// Verifies `allow_readers` and `allow_writers` field-access rules across loans,
// sums, slices, provider helpers, loops, and struct-stored views.

use super::project;

const DECLARATIONS: &str = r#"
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg;
use {omega}/language/core/memory/access.omg;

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
    let (command_succeeded, report) = check(&policy, CHANGE, ENTRY);
    assert!(command_succeeded, "{report}");

    let issuer_writes = policy.replace(
        "{ raw as +Stamped }",
        "{ mutable issued: Ticket in Stamped = raw as +Stamped; issued.amount = 9u32; issued }",
    );
    let (command_succeeded, report) = check(&issuer_writes, CHANGE, ENTRY);
    assert!(
        !command_succeeded && report.contains("not allowed to write"),
        "{report}"
    );

    let sealed = DECLARATIONS.replace("WRITERS", "[|reflect|::callable(stamp)]");
    let (command_succeeded, report) = check(&sealed, CHANGE, ENTRY);
    assert!(
        !command_succeeded && report.contains("not allowed to write"),
        "{report}"
    );

    let (command_succeeded, report) = check(
        &policy,
        "machine change(raw: Ticket) -> Ticket in Stamped { raw as +Stamped }",
        "let ticket: Ticket in Stamped = change(Ticket { amount: 1u32 });",
    );
    assert!(
        !command_succeeded && report.contains("not one of the domain's establishment routes"),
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
    let (command_succeeded, report) = check(&policy, lend, entry);
    assert!(command_succeeded, "{report}");

    let sealed = DECLARATIONS.replace("WRITERS", "[]");
    let (command_succeeded, report) = check(&sealed, lend, entry);
    assert!(
        !command_succeeded && report.contains("not allowed to write"),
        "{report}"
    );
    let (command_succeeded, report) = check(
        &sealed,
        "machine change(stub: @mutable Stub) { stub.count = 2u32; }",
        entry,
    );
    assert!(command_succeeded, "{report}");
}

#[test]
fn matching_a_sum_reads_its_tag_and_the_scalar_payloads_it_binds() {
    let template = r#"
use {omega}/language/core/memory/access.omg;
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg;
data Answer { case Empty; case Number(value: u32); }
domain Answer::Sealed access Seal;
Seal satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan reaches none {
        mutable p: |layout|::AccessPlan = |access|::new_plan(@schema, |layout|::Issuance::Only { routes: [|reflect|::callable(seal)] });
        |access|::allow_readers(@mutable p, SUBJECT, []);
        p
    }
}
machine seal() -> Answer in Answer::Sealed { Answer::Number { value: 7u32 } as +Answer::Sealed }
machine is_empty(answer: @Answer in Answer::Sealed) -> bool8 {
    transition answer { ARM }
}
"#;
    let tag = "Answer::Empty -> true, _ -> false";
    let bind = "Answer::Number { value } -> (value == 0u32), _ -> true";
    let field = "|reflect|::field(Answer::Number::value)";
    for (subject, arm, allowed) in [
        (field, tag, true),
        (field, bind, false),
        ("schema", tag, false),
        ("schema", bind, false),
    ] {
        let source = template.replace("SUBJECT", subject).replace("ARM", arm);
        let (command_succeeded, report) = check(
            &source,
            "",
            "let a: Answer in Answer::Sealed = seal(); _ = is_empty(@a);",
        );
        assert_eq!(command_succeeded, allowed, "{subject} with {arm}: {report}");
        if !allowed {
            assert!(report.contains("not allowed to read"), "{report}");
        }
    }
}

#[test]
fn issuance_alone_allows_an_ordinary_field_write() {
    let policy = DECLARATIONS
        .lines()
        .filter(|line| !line.contains("allow_writers"))
        .collect::<Vec<_>>()
        .join("\n");
    let (command_succeeded, report) = check(
        &policy,
        "machine change(ticket: Ticket in Stamped) -> Ticket in Stamped {
            mutable held: Ticket in Stamped = ticket; held.amount = 9u32; held
        }",
        "let ticket: Ticket in Stamped = stamp(Ticket { amount: 1u32 });
         let changed: Ticket in Stamped = change(ticket);",
    );
    assert!(command_succeeded, "{report}");
}

const SELECT_CLOCK: &str = r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "clock_client" };
    Build::select_provider::<|app|::Clock, |app|::ClockProvider>(builder, linux_x86_64);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
}"#;

#[test]
fn a_selected_scalar_observation_preserves_a_write_sealed_ticket() {
    let policy = DECLARATIONS.replace("WRITERS", "[]");

    for (loan, extra, parameter, argument, wait, allowed) in [
        ("@", "", "", "", "", true),
        ("@", "", "ordinal: i32", "1i32", "", true),
        ("@", "", "ordinal: i32", "1i32", "blocks?", true),
        (
            "@mutable ",
            "ticket.amount = 0u32;",
            "ordinal: i32",
            "1i32",
            "blocks?",
            false,
        ),
    ] {
        let main_source = format!(
            r#"{policy}
public boundary trait Clock {{ machine tick({parameter}) -> u32 reaches none {wait}; }}
public ClockProvider satisfies Clock {{ machine tick({parameter}) -> u32 {{ 0u32 }} }}
machine observe(ticket: {loan}Ticket in Stamped) -> u32 {wait} {{
    let tick: u32 = {wait} Clock::tick({argument});
    {extra}
    ticket.amount +% tick
}}
public machine main() {wait} {{
    mutable ticket: Ticket in Stamped = stamp(Ticket {{ amount: 8u32 }});
    _ = {wait} observe({loan}ticket);
}}"#
        );
        let (command_succeeded, report) = project::check(
            "sealed-observation",
            &[
                ("main.omg", main_source.as_str()),
                ("build.omg", SELECT_CLOCK),
            ],
            &["--check", "--target", "linux_x86_64", "build.omg"],
        );
        assert_eq!(command_succeeded, allowed, "{report}");
        if !allowed {
            assert!(report.contains("not allowed to write"), "{report}");
        }
    }
}

#[test]
fn a_selected_numeric_write_checks_the_storage_at_its_actual_argument() {
    for (restriction, denied) in [
        ("allow_writers", "not allowed to write"),
        ("allow_readers", "not allowed to read"),
    ] {
        let policy = DECLARATIONS
            .replace("WRITERS", "[]")
            .replace("allow_writers", restriction);
        for (field, allowed) in [("count", true), ("ticket.amount", false)] {
            let main_source = format!(
                r#"{policy}
public boundary trait Clock {{ machine tick(cell: @mutable u32) reaches none; }}
public ClockProvider satisfies Clock {{
    machine tick(cell: @mutable u32) {{ $cell = $cell +% 1u32; }}
}}
machine advance(row: @mutable Stub) {{ Clock::tick(@mutable row.{field}); }}
public machine main() crashes? Trap {{
    let ticket: Ticket in Stamped = stamp(Ticket {{ amount: 8u32 }});
    mutable row: Stub = Stub {{ ticket: move ticket, count: 0u32 }};
    advance(@mutable row);
    transition row.count == 1u32 {{ true -> done(), false -> bad() }}
    machine done() {{ }}
    machine bad() crashes? Trap {{ crash Trap; }}
}}"#
            );
            let (command_succeeded, report) = project::check(
                "sealed-sibling",
                &[
                    ("main.omg", main_source.as_str()),
                    ("build.omg", SELECT_CLOCK),
                ],
                if allowed {
                    &["run", "--target", "linux_x86_64", "build.omg"]
                } else {
                    &["--check", "--target", "linux_x86_64", "build.omg"]
                },
            );
            assert_eq!(command_succeeded, allowed, "{report}");
            if !allowed {
                assert!(report.contains(denied), "{report}");
            }
        }
    }
}

#[test]
fn a_selected_byte_write_follows_the_slice_to_its_array() {
    let source = r#"
use {omega}/language/core/memory/access.omg;
use {omega}/language/core/authority/filesystem_authority.omg as authority;
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg;

data Page { bytes: [u8; 4]; }
domain Page::Sealed access Seal;
Seal satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan reaches none {
        mutable p: |layout|::AccessPlan = |access|::new_plan(
            @schema, |layout|::Issuance::Only { routes: [|reflect|::callable(seal)] });
        |access|::allow_writers(@mutable p, schema, []);
        p
    }
}
machine seal() -> Page in Page::Sealed { Page { bytes: [0, 0, 0, 0] } as +Page::Sealed }

data Pages { fixed: Page in Page::Sealed; scratch: [u8; 4]; }
public boundary trait OtherService {}
public boundary trait Clock { machine fill(bytes: @mutable [u8]) reaches SERVICE; }
public ClockProvider satisfies Clock {
    machine fill(bytes: @mutable [u8]) {
        transition bytes.length > 0 { true -> first(bytes), false -> done() }
        machine first(bytes: @mutable [u8]) requires bytes.length > 0 { bytes[0] = 7u8; }
        machine done() {}
    }
}
machine fill(pages: @mutable Pages) reaches SERVICE { Clock::fill(@mutable pages.ARRAY[1..3]); }
public machine main() reaches SERVICE crashes? Trap {
    mutable pages: Pages = Pages { fixed: seal(), scratch: [1, 2, 3, 4] };
    fill(@mutable pages);
    transition pages.scratch[0] == 1u8 && pages.scratch[1] == 7u8 && pages.scratch[2] == 3u8 {
        true -> done(), false -> bad()
    }
    machine done() {}
    machine bad() crashes? Trap { crash Trap; }
}"#;
    let metadata = "|authority|::FilesystemMetadataQuery";
    for (service, array, refusal) in [
        ("none", "scratch", None),
        ("none", "fixed.bytes", Some("not allowed to write")),
        (metadata, "scratch", None),
        (metadata, "fixed.bytes", Some("not allowed to write")),
        (
            "OtherService",
            "scratch",
            Some("memory accesses are unresolved"),
        ),
    ] {
        let main_source = source.replace("ARRAY", array).replace("SERVICE", service);
        let command = if refusal.is_some() { "--check" } else { "run" };
        let (command_succeeded, report) = project::check(
            "selected-slice",
            &[("main.omg", &main_source), ("build.omg", SELECT_CLOCK)],
            &[command, "--target", "linux_x86_64", "build.omg"],
        );
        assert_eq!(
            command_succeeded,
            refusal.is_none(),
            "{service} on {array}: {report}"
        );
        if let Some(reason) = refusal {
            assert!(report.contains(reason), "{service} on {array}: {report}");
        }
    }
}

#[test]
fn a_boundary_writer_delegates_its_actual_argument_to_its_provider_and_helpers() {
    let policy = DECLARATIONS
        .replace("data Ticket {", "public data Ticket {")
        .replace("domain Ticket::Stamped", "public domain Ticket::Stamped")
        .replace("WRITERS", "[|reflect|::callable(Clock::advance)]");
    let platforms = SELECT_CLOCK.replace(
        "    Build::bind(",
        "    Build::select_provider::<|app|::Clock, |app|::OtherClock>(builder, windows_x86_64);\n    Build::bind(",
    );
    for (entry, other_body, allowed) in [
        ("Clock::advance(@mutable ticket)", "", true),
        ("Clock::advance(@mutable ticket)", "bump(ticket);", false),
        ("bump(@mutable ticket)", "", false),
    ] {
        let source = format!(
            r#"{policy}
public boundary trait Clock {{
    machine advance(ticket: @mutable Ticket in Stamped) reaches none;
    machine sample(ticket: @mutable Ticket in Stamped) reaches none;
}}
public ClockProvider satisfies Clock {{
    machine advance(ticket: @mutable Ticket in Stamped) {{ bump(ticket); }}
    machine sample(ticket: @mutable Ticket in Stamped) {{ {other_body} }}
}}
public OtherClock satisfies Clock {{
    machine advance(ticket: @mutable Ticket in Stamped) {{ bump(ticket); }}
    machine sample(ticket: @mutable Ticket in Stamped) {{ {other_body} }}
}}
machine bump(ticket: @mutable Ticket in Stamped) {{ ticket.amount = ticket.amount +% 1u32; }}
public machine main() crashes? Trap {{
    mutable ticket: Ticket in Stamped = stamp(Ticket {{ amount: 7u32 }});
    {entry};
    transition ticket.amount == 8u32 {{ true -> done(), false -> wrong() }}
    machine done() {{}}
    machine wrong() crashes? Trap {{ crash Trap; }}
}}"#
        );
        let command = if allowed { "run" } else { "--check" };
        let (command_succeeded, report) = project::check(
            "delegated-boundary-writer",
            &[("main.omg", &source), ("build.omg", &platforms)],
            &[command, "--target", "linux_x86_64", "build.omg"],
        );
        assert_eq!(command_succeeded, allowed, "{report}");
        if !allowed {
            assert!(report.contains("not allowed to write"), "{report}");
        }
    }
}

#[test]
fn an_inline_record_returning_an_enum_keeps_the_lenders_access_rules() {
    let declarations = DECLARATIONS
        .replace("WRITERS", "[]")
        .replace("amount: u32;", "state: State;")
        .replace("field(Ticket::amount)", "field(Ticket::state)")
        .replace("count: u32;", "side: State;");
    for (field, allowed) in [("side", true), ("ticket.state", false)] {
        let source = format!(
            r#"{declarations}
public data State {{ amount: u32; }}
public data Outcome [copy] {{ case More; case End; }}
public boundary trait Clock {{ machine tick(cell: @mutable State) -> Outcome reaches none; }}
public ClockProvider satisfies Clock {{
    machine tick(cell: @mutable State) -> Outcome {{
        cell.amount = cell.amount +% 1u32;
        Outcome::More
    }}
}}
machine advance(row: @mutable Stub) -> Outcome {{ Clock::tick(@mutable row.{field}) }}
public machine main() crashes? Trap {{
    let ticket: Ticket in Stamped = stamp(Ticket {{ state: State {{ amount: 8u32 }} }});
    mutable row: Stub = Stub {{ ticket: move ticket, side: State {{ amount: 0u32 }} }};
    let outcome: Outcome = advance(@mutable row);
    transition outcome {{ Outcome::More -> check(row.side.amount), Outcome::End -> fail() }}
    machine check(count: u32) crashes? Trap {{ transition count == 1u32 {{ true -> done(), false -> fail() }} }}
    machine done() {{}}
    machine fail() crashes? Trap {{ crash Trap; }}
}}"#
        );
        let command = if allowed { "run" } else { "--check" };
        let (command_succeeded, report) = project::check(
            "inline-provider-input",
            &[("main.omg", &source), ("build.omg", SELECT_CLOCK)],
            &[command, "--target", "linux_x86_64", "build.omg"],
        );
        assert_eq!(command_succeeded, allowed, "{report}");
        if !allowed {
            assert!(report.contains("not allowed to write"), "{report}");
        }
    }
}

#[test]
fn a_provider_read_of_a_returned_record_slice_checks_the_lending_field() {
    let declarations = DECLARATIONS
        .replace("WRITERS", "[]")
        .replace("allow_writers", "allow_readers")
        .replace("amount: u32;", "entries: [Entry; 2];")
        .replace("field(Ticket::amount)", "field(Ticket::entries)")
        .replace("count: u32;", "side: [Entry; 2];");
    for (field, allowed) in [("side", true), ("ticket.entries", false)] {
        let source = format!(
            r#"{declarations}
public data Entry {{ value: u32; }}
public data Outcome [copy] {{ case Found; case Missing; }}
public boundary trait Clock {{ machine find(entries: @[Entry]) -> Outcome reaches none; }}
public ClockProvider satisfies Clock {{
    machine find(entries: @[Entry]) -> Outcome {{
        transition entries.length == 2 && entries[1].value == 9u32 {{
            true -> Outcome::Found,
            false -> Outcome::Missing
        }}
    }}
}}
machine selected(row: @Stub) -> @[Entry] {{ @row.{field}[..] }}
machine lookup(row: @Stub) -> Outcome {{ Clock::find(selected(row)) }}
public machine main() crashes? Trap {{
    let ticket: Ticket in Stamped = stamp(Ticket {{ entries: [Entry {{ value: 2u32 }}, Entry {{ value: 3u32 }}] }});
    let row: Stub = Stub {{ ticket: move ticket, side: [Entry {{ value: 7u32 }}, Entry {{ value: 9u32 }}] }};
    match lookup(@row) {{
        Outcome::Found -> {{}},
        Outcome::Missing -> {{ crash Trap; }}
    }};
}}"#
        );
        let command = if allowed { "run" } else { "--check" };
        let (command_succeeded, report) = project::check(
            "provider-record-slice",
            &[("main.omg", &source), ("build.omg", SELECT_CLOCK)],
            &[command, "--target", "linux_x86_64", "build.omg"],
        );
        assert_eq!(command_succeeded, allowed, "{report}");
        if !allowed {
            assert!(report.contains("not allowed to read"), "{report}");
        }
    }
}

#[test]
fn a_provider_can_return_an_issued_value_without_acquiring_its_issuance_or_write_rights() {
    let policy = DECLARATIONS
        .replace("data Ticket {", "public data Ticket {")
        .replace("domain Ticket::Stamped", "public domain Ticket::Stamped")
        .replace("WRITERS", "[]");
    let source = format!(
        r#"{policy}
public boundary trait Clock {{ machine tick() -> Ticket in Stamped reaches none; }}
public ClockProvider satisfies Clock {{
    machine tick() -> Ticket in Stamped {{ stamp(Ticket {{ amount: 8u32 }}) }}
}}
machine cost() -> u32 {{
    mutable ticket: Ticket in Stamped = Clock::tick();
    ticket.amount
}}
public machine main() crashes? Trap {{
    match cost() == 8u32 {{ true -> {{}}, false -> {{ crash Trap; }} }};
}}"#
    );
    let invoke = |program: &str, command: &str| {
        project::check(
            "returned-issued-ticket",
            &[("main.omg", program), ("build.omg", SELECT_CLOCK)],
            &[command, "--target", "linux_x86_64", "build.omg"],
        )
    };
    let (command_succeeded, report) = invoke(&source, "run");
    assert!(command_succeeded, "{report}");

    let changed = source.replace("ticket.amount", "ticket.amount = 9u32; ticket.amount");
    let (command_succeeded, report) = invoke(&changed, "--check");
    assert!(
        !command_succeeded && report.contains("not allowed to write"),
        "{report}"
    );

    let forged = source.replace(
        "stamp(Ticket { amount: 8u32 })",
        "Ticket { amount: 8u32 } as +Stamped",
    );
    let (command_succeeded, report) = invoke(&forged, "--check");
    assert!(
        !command_succeeded && report.contains("not one of the domain's establishment routes"),
        "{report}"
    );
}

#[test]
fn an_owned_boundary_argument_keeps_its_issued_reader_at_the_forwarding_call() {
    let policy = DECLARATIONS
        .replace("data Ticket {", "public data Ticket {")
        .replace("domain Ticket::Stamped", "public domain Ticket::Stamped")
        .replace("allow_writers", "allow_readers")
        .replace("WRITERS", "[|reflect|::callable(Clock::tick)]");
    for (call, allowed) in [("Clock::tick", true), ("ordinary", false)] {
        let ordinary = if allowed {
            ""
        } else {
            "machine ordinary(ticket: Ticket in Stamped) -> u32 { ticket.amount }"
        };
        let source = format!(
            r#"{policy}
public boundary trait Clock {{ machine tick(ticket: Ticket in Stamped) -> u32 reaches none; }}
public ClockProvider satisfies Clock {{
    machine tick(ticket: Ticket in Stamped) -> u32 {{ ticket.amount }}
}}
{ordinary}
public machine main() crashes? Trap {{
    let reference: Ticket in Stamped = stamp(Ticket {{ amount: 8u32 }});
    let expected: u32 = Clock::tick(move reference);
    let ticket: Ticket in Stamped = stamp(Ticket {{ amount: 8u32 }});
    let result: u32 = {call}(move ticket);
    transition expected == 8u32 && result == expected {{ true -> done(), false -> fail() }}
    machine done() {{}}
    machine fail() crashes? Trap {{ crash Trap; }}
}}"#
        );
        let command = if allowed { "run" } else { "--check" };
        let (command_succeeded, report) = project::check(
            "owned-boundary-reader",
            &[("main.omg", &source), ("build.omg", SELECT_CLOCK)],
            &[command, "--target", "linux_x86_64", "build.omg"],
        );
        assert_eq!(command_succeeded, allowed, "{report}");
        if !allowed {
            assert!(
                report.contains("not allowed to read this value in machine `ordinary`"),
                "{report}"
            );
        }
    }
}

#[test]
fn package_routed_provider_private_helpers_inherit_boundary_access() {
    let build = r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "cursor_pkg" };
    Build::select_provider::<|app|::Fs, |app|::PosixProvider>(builder, linux_x86_64);
    Build::select_provider::<|app|::Fs, |app|::WindowsProvider>(builder, windows_x86_64);
}"#;
    for (label, helper_vis, extra_write, ordinary_caller, allowed) in [
        ("private-helper", "", "", "", true),
        ("public-helper", "public ", "", "", false),
        (
            "ordinary-caller",
            "",
            "",
            "public machine ordinary(directory: @mutable ReadDir) -> u64 terminates? { helper_read(directory) }",
            false,
        ),
        (
            "forbidden-handle-write",
            "",
            "directory.cursor.handle = 0u64;",
            "",
            false,
        ),
    ] {
        let source = format!(
            r#"use {{omega}}/language/core/memory/layout.omg as layout;
use {{omega}}/language/core/types/reflect.omg as reflect;
use {{omega}}/language/core/memory/access.omg as access;

public data Cursor {{
    handle: u64;
    offset: u64;
}}

public domain Cursor::Open access CursorAccess;
CursorAccess satisfies |layout|::AccessPolicy {{
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan reaches none {{
        mutable plan: |layout|::AccessPlan = |access|::new_plan(
            @schema, |layout|::Issuance::Only {{ routes: [] }}
        );
        |access|::allow_writers(@mutable plan, schema, [|reflect|::callable(Fs::read_dir_next)]);
        |access|::allow_writers(@mutable plan, |reflect|::field(Cursor::handle), []);
        |access|::allow_readers(@mutable plan, |reflect|::field(Cursor::handle),
            [|reflect|::callable(Fs::read_dir_next)]);
        plan
    }}
}}

public data ReadDir [linear] {{
    cursor: Cursor in Cursor::Open;
}}

public boundary trait Fs {{
    machine read_dir_next(directory: @mutable ReadDir) -> u64 terminates? reaches none;
}}

{helper_vis}machine helper_read(directory: @mutable ReadDir) -> u64 terminates? reaches none {{
    next(directory)
    machine next(directory: @mutable ReadDir) -> u64 terminates? {{
        child(directory)
    }}
    machine child(directory: @mutable ReadDir) -> u64 terminates? {{
        directory.cursor.offset = directory.cursor.offset +% 1u64;
        {extra_write}
        transition directory.cursor.offset == 0u64 {{
            true -> next(directory),
            false -> directory.cursor.handle
        }}
    }}
}}

public PosixProvider satisfies Fs {{
    machine read_dir_next(directory: @mutable ReadDir) -> u64 terminates? {{
        helper_read(directory)
    }}
}}

public WindowsProvider satisfies Fs {{
    machine read_dir_next(directory: @mutable ReadDir) -> u64 terminates? {{
        helper_read(directory)
    }}
}}
{ordinary_caller}
"#
        );
        let (command_succeeded, report) = project::check(
            label,
            &[("main.omg", &source), ("build.omg", build)],
            &["--check", "--target", "linux_x86_64", "build.omg"],
        );
        assert_eq!(command_succeeded, allowed, "{label}: {report}");
        if !allowed {
            assert!(report.contains("not allowed to write"), "{label}: {report}");
        }
    }
}

#[test]
fn core_wait_wake_and_process_arguments_boundaries_enforce_atomic_and_slice_policies() {
    let source = r#"
use {omega}/language/core/memory/access.omg;
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/authority/process_authority.omg as proc;
use {omega}/language/core/types/reflect.omg;
use {omega}/language/core/concurrency/wait_wake.omg as core_wait;

public data SealBox { locked: AtomicU64; open: AtomicU64; }
public domain SealBox::Protected access BoxPolicy;
BoxPolicy satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan reaches none {
        mutable p: |layout|::AccessPlan = |access|::new_plan(
            @schema, |layout|::Issuance::Only { routes: [|reflect|::callable(seal_box)] });
        |access|::allow_writers(@mutable p, |reflect|::field(SealBox::locked), []);
        p
    }
}
machine seal_box() -> SealBox in SealBox::Protected {
    mutable b: SealBox;
    b as +SealBox::Protected
}

public data Pool {
    box: SealBox in SealBox::Protected;
    slots: [AtomicU64; 2];
}

public boundary trait Waiter {
    machine wake(word: @AtomicU64) reaches |core_wait|::WaitWake;
    machine spawn(pool: @Pool) reaches |core_wait|::WaitWake;
}
public WaiterProvider satisfies Waiter {
    machine wake(word: @AtomicU64) reaches |core_wait|::WaitWake { }
    machine spawn(pool: @Pool) reaches |core_wait|::WaitWake { }
}

public data Page { bytes: [u8; 4]; }
public domain Page::Sealed access PagePolicy;
PagePolicy satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan reaches none {
        mutable p: |layout|::AccessPlan = |access|::new_plan(
            @schema, |layout|::Issuance::Only { routes: [|reflect|::callable(seal_page)] });
        |access|::allow_writers(@mutable p, schema, []);
        p
    }
}
machine seal_page() -> Page in Page::Sealed { Page { bytes: [0, 0, 0, 0] } as +Page::Sealed }
public data Pages { fixed: Page in Page::Sealed; scratch: [u8; 4]; }

public boundary trait Args {
    machine read(buf: @mutable [u8]) reaches |proc|::ProcessArguments;
}
public ArgsProvider satisfies Args {
    machine read(buf: @mutable [u8]) reaches |proc|::ProcessArguments { }
}

machine call_wake(p: @Pool) reaches |core_wait|::WaitWake {
    Waiter::wake(@p.box.WAKE_FIELD);
}
machine call_spawn(p: @Pool) reaches |core_wait|::WaitWake {
    Waiter::spawn(p);
}
machine call_args(pages: @mutable Pages) reaches |proc|::ProcessArguments {
    Args::read(@mutable pages.ARRAY[1..3]);
}

public machine main()
reaches |core_wait|::WaitWake, |proc|::ProcessArguments {
    mutable pages: Pages = Pages { fixed: seal_page(), scratch: [1, 2, 3, 4] };
    mutable zero_slots: [AtomicU64; 2];
    let pool: Pool = Pool {
        box: seal_box(),
        slots: zero_slots
    };
    CALL
}"#;
    let build = r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "core_boundary_access" };
    Build::select_provider::<|app|::Waiter, |app|::WaiterProvider>(builder, linux_x86_64);
    Build::select_provider::<|app|::Args, |app|::ArgsProvider>(builder, linux_x86_64);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
}"#;
    for (label, wake_field, array, call, expected_error) in [
        (
            "wake-open-atomic",
            "open",
            "scratch",
            "call_wake(@pool);",
            None,
        ),
        (
            "wake-sealed-atomic",
            "locked",
            "scratch",
            "call_wake(@pool);",
            Some("not allowed to write"),
        ),
        (
            "spawn-sealed-pool",
            "open",
            "scratch",
            "call_spawn(@pool);",
            Some("memory accesses are unresolved"),
        ),
        (
            "args-scratch-bytes",
            "open",
            "scratch",
            "call_args(@mutable pages);",
            None,
        ),
        (
            "args-sealed-bytes",
            "open",
            "fixed.bytes",
            "call_args(@mutable pages);",
            Some("not allowed to write"),
        ),
    ] {
        let main_source = source
            .replace("WAKE_FIELD", wake_field)
            .replace("ARRAY", array)
            .replace("CALL", call);
        let (command_succeeded, report) = project::check(
            label,
            &[("main.omg", &main_source), ("build.omg", build)],
            &["--check", "--target", "linux_x86_64", "build.omg"],
        );
        assert_eq!(
            command_succeeded,
            expected_error.is_none(),
            "{label}: {report}"
        );
        if let Some(expected_fragment) = expected_error {
            assert!(report.contains(expected_fragment), "{label}: {report}");
        }
    }
}

fn provider_slice_project() -> (&'static str, &'static str) {
    let source = r#"use {omega}/language/core/memory/access.omg;
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg;

data Entry [copy] { key: u64; }

public data Page {
    bytes: [u8; 4];
    rows: [Entry; 2];
}
public domain Page::Sealed access Policy;
Policy satisfies |layout|::AccessPolicy {
    machine plan(
        schema: |reflect|::TypeSchema
    ) -> |layout|::AccessPlan
        reaches none
    {
        mutable policy: |layout|::AccessPlan = |access|::new_plan(@schema, |layout|::Issuance::Only { routes: [|reflect|::callable(seal_page)] });
        |access|::allow_writers(@mutable policy, schema, []);
        policy
    }
}
machine seal_page(
) -> Page in Page::Sealed {
    Page { bytes: [0, 0, 0, 0], .. } as + Page::Sealed
}
public data Pages {
    fixed: Page in Page::Sealed;
    scratch: [u8; 4];
}

public boundary trait Fill {
    machine write(rows: @mutable [Entry], bytes: @mutable [u8]) -> bool8
        reaches Fill;
}

public Writer satisfies Fill {
    machine write(rows: @mutable [Entry], bytes: @mutable [u8]) -> bool8
        reaches Fill
    {
        let outcome: bool8 = match rows.length > 0 && bytes.length > 0 {
            true -> {
                rows[0].key = 42;
                bytes[0] = 7;
                true
            },
            false -> false
        };
        outcome
    }
}

machine forward(rows: @mutable [Entry], bytes: @mutable [u8]) -> bool8
    reaches Fill
{
    Fill::write(rows, bytes)
}

public machine main()
    reaches Fill
    crashes? Trap
{
    mutable pages: Pages = Pages { fixed: seal_page(), scratch: [0, 0, 0, 0] };
    mutable records: [Entry; 2];
    let wrote: bool8 = forward(@mutable ROWS[..], @mutable pages.ARRAY[1..3]);
    transition wrote && pages.scratch[1] == 7 && records[0].key == 42 {
        true -> {},
        false -> { crash Trap; }
    }
}"#;
    let build = r#"use main.omg as app;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "checked_views" };
    Build::select_provider::<|app|::Fill, |app|::Writer>(builder, windows_x86_64);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
}"#;
    (source, build)
}

#[test]
fn provider_writes_check_each_borrowed_slice_at_the_callers_storage() {
    let (source, build) = provider_slice_project();
    for (label, rows, bytes, allowed) in [
        ("scratch-views", "records", "scratch", true),
        ("sealed-bytes", "records", "fixed.bytes", false),
        ("sealed-rows", "pages.fixed.rows", "scratch", false),
    ] {
        let main_source = source.replace("ROWS", rows).replace("ARRAY", bytes);
        let (command_succeeded, report) = project::check(
            label,
            &[("main.omg", &main_source), ("build.omg", build)],
            &["--check", "--target", "windows_x86_64", "build.omg"],
        );
        assert_eq!(command_succeeded, allowed, "{label}: {report}");
        if !allowed {
            assert!(report.contains("not allowed to write"), "{label}: {report}");
        }
    }
}

#[test]
fn provider_slice_checks_the_lent_field_under_observation_rules() {
    let (source, build) = provider_slice_project();
    let source = source
        .replace("ROWS", "records")
        .replace("ARRAY[1..3]", "fixed.bytes")
        .replace(
            "machine forward(rows: @mutable [Entry], bytes: @mutable [u8])",
            "machine forward(rows: @mutable [Entry], bytes: @mutable [u8; 4])",
        )
        .replace("Fill::write(rows, bytes)", "Fill::write(rows, @mutable bytes[..])")
        .replace(
            "|access|::allow_writers(@mutable policy, schema, []);",
            r#"|access|::allow_writers(@mutable policy, schema, [|reflect|::callable(main)]);
        |access|::observe(@mutable policy, |reflect|::field(Page::HIDDEN), |layout|::FieldAccess::Inaccessible);"#,
        );
    for (hidden, allowed) in [("rows", true), ("bytes", false)] {
        let main_source = source.replace("HIDDEN", hidden);
        let (command_succeeded, report) = project::check(
            &format!("provider-hidden-{hidden}"),
            &[("main.omg", &main_source), ("build.omg", build)],
            &["--check", "--target", "windows_x86_64", "build.omg"],
        );
        assert_eq!(command_succeeded, allowed, "{hidden}: {report}");
        if !allowed {
            assert!(report.contains("inaccessible"), "{report}");
        }
    }
}

const SELECT_CHANGE: &str = r#"use main.omg as app;
use {omega}/language/core/memory/unsafe.omg;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "record_update" };
    Build::enable_unsafe::<|unsafe|::ForeignCodeExecution>(builder);
    Build::select_provider::<|app|::Change, |app|::Provider>(builder, windows_x86_64);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
}"#;

#[test]
fn selected_provider_with_host_reach_checks_the_actual_record_through_a_helper() {
    let declarations = DECLARATIONS
        .replace("WRITERS", "[]")
        .replace("amount: u32", "amount: Counter");
    let source = r#"use {omega}/language/core/memory/unsafe.omg;
DECLARATIONS
public data Status [copy] { case Updated; case Failed; }
public data Response { success: bool8; name: [u8; 32]; }
public data Counter { value: u32; }
public boundary trait Change {
    machine update(counter: @mutable Counter) -> RESULT
        BLOCK reaches |unsafe|::ForeignCodeExecution;
}

public Provider satisfies Change {
    machine update(counter: @mutable Counter) -> RESULT BLOCK {
        counter.value = 9;
        SUCCESS
    }
}

machine forward(counter: @mutable Counter) -> RESULT
    BLOCK reaches |unsafe|::ForeignCodeExecution {
    BLOCK Change::update(counter)
}

public machine main()
    BLOCK reaches |unsafe|::ForeignCodeExecution
    crashes? Trap {
    mutable fixed: Ticket in Stamped = stamp(Ticket { amount: Counter { value: 1 } });
    mutable scratch: Ticket = Ticket { amount: Counter { value: 0 } };
    let changed: RESULT = BLOCK forward(@mutable FIELD.amount);
    transition SUCCEEDED && scratch.amount.value == 9 {
        true -> {},
        false -> { crash Trap; }
    }
}
"#;
    for (name, effect, result, success, succeeded) in [
        ("host-record", "", "bool8", "true", "changed"),
        ("blocking-record", "blocks?", "bool8", "true", "changed"),
        (
            "status",
            "blocks?",
            "Status",
            "Status::Updated",
            "changed in Status::Updated",
        ),
        (
            "affine-response",
            "blocks?",
            "Response",
            "Response { success: true, .. }",
            "changed.success",
        ),
    ] {
        let program = source
            .replace("RESULT", result)
            .replace("SUCCESS", success)
            .replace("SUCCEEDED", succeeded)
            .replace("DECLARATIONS", &declarations)
            .replace("BLOCK", effect);
        for (field, allowed) in [("scratch", true), ("fixed", false)] {
            let label = format!("{name}-{field}");
            let main_source = program.replace("FIELD", field);
            let (command_succeeded, report) = project::check(
                &label,
                &[("main.omg", &main_source), ("build.omg", SELECT_CHANGE)],
                &["--check", "--target", "windows_x86_64", "build.omg"],
            );
            assert_eq!(command_succeeded, allowed, "{label}: {report}");
            if !allowed {
                assert!(report.contains("not allowed to write"), "{label}: {report}");
            }
        }
    }
}

#[test]
fn a_checked_provider_reads_only_permitted_bytes_while_updating_a_record() {
    let declarations = DECLARATIONS
        .replace("WRITERS", "[]")
        .replace("allow_writers", "allow_readers")
        .replace("amount: u32", "amount: [u8; 2]");
    let source = r#"use {omega}/language/core/memory/unsafe.omg;
DECLARATIONS
public data Counter { value: u32; }
public data Status [copy] { case Updated; case Failed; }
public boundary trait Change {
    machine update(counter: @mutable Counter, bytes: @[u8]) -> Status
        blocks? reaches |unsafe|::ForeignCodeExecution;
}

public Provider satisfies Change {
    machine update(counter: @mutable Counter, bytes: @[u8]) -> Status blocks? {
        transition bytes.length == 2 && bytes[0] == 7 {
            true -> {
                counter.value = 9;
                Status::Updated
            },
            false -> Status::Failed
        }
    }
}

machine forward(counter: @mutable Counter, bytes: @[u8]) -> Status
    blocks? reaches |unsafe|::ForeignCodeExecution {
    blocks? Change::update(counter, bytes)
}

public machine main()
    blocks? reaches |unsafe|::ForeignCodeExecution
    crashes? Trap {
    let fixed: Ticket in Stamped = stamp(Ticket { amount: [7, 9] });
    let scratch: Ticket = Ticket { amount: [7, 9] };
    mutable counter: Counter = Counter { value: 0 };
    let changed: Status = blocks? forward(@mutable counter, @FIELD.amount[..]);
    transition changed in Status::Updated && counter.value == 9 {
        true -> {},
        false -> { crash Trap; }
    }
}
"#;
    for (field, allowed) in [("scratch", true), ("fixed", false)] {
        let main_source = source
            .replace("DECLARATIONS", &declarations)
            .replace("FIELD", field);
        let (command_succeeded, report) = project::check(
            &format!("provider-bytes-{field}"),
            &[("main.omg", &main_source), ("build.omg", SELECT_CHANGE)],
            &["--check", "--target", "windows_x86_64", "build.omg"],
        );
        assert_eq!(command_succeeded, allowed, "{field}: {report}");
        if !allowed {
            assert!(report.contains("not allowed to read"), "{field}: {report}");
        }
    }
}

#[test]
fn checked_provider_reads_a_shared_scalar_slice_and_respects_its_lender() {
    let declarations = DECLARATIONS
        .replace("WRITERS", "[]")
        .replace("allow_writers", "allow_readers")
        .replace("amount: u32", "amount: [u32; 2]");
    let build = SELECT_CHANGE.replace(
        "    Build::select_provider",
        "    Build::enable_unsafe::<|unsafe|::RawMemoryRead>(builder);\n    Build::select_provider",
    );
    let source = r#"use {omega}/language/core/memory/unsafe.omg;
DECLARATIONS
public data Counter { value: u32; }
data Input { base: u64; }
public boundary trait Change {
    machine update(counter: @mutable Counter, values: @[u32]) -> bool8
        reaches |unsafe|::ForeignCodeExecution;
}

public Provider satisfies Change {
    machine update(counter: @mutable Counter, values: @[u32]) -> bool8 {
        transition values.length > 0 {
            true -> { counter.value = values[0]; true },
            false -> false
        }
    }
}

machine forward(counter: @mutable Counter, values: @[u32]) -> bool8 {
    Change::update(counter, values)
}

machine read_native(counter: @mutable Counter, input: Input) -> bool8 {
    let values: @[u32] = |unsafe|::borrow_slice_at::<u32>(input.base, 2);
    Change::update(counter, values)
}

machine forward_native(counter: @mutable Counter, input: Input) -> bool8 {
    let values: @[u32] = |unsafe|::borrow_slice_at::<u32>(input.base, 2);
    verify(counter, values)
}

machine verify(counter: @mutable Counter, values: @[u32]) -> bool8 {
    transition values.length > 0 && values[0] == 7 {
        true -> forward(counter, values),
        false -> false
    }
}

public machine main()
    reaches |unsafe|::RawMemoryRead + |unsafe|::ForeignCodeExecution
    crashes? Trap {
    let fixed: Ticket in Stamped = stamp(Ticket { amount: [7, 9] });
    let scratch: Ticket = Ticket { amount: [7, 9] };
    mutable counter: Counter;
    let changed: bool8 = CALL;
    transition changed && counter.value == 7 {
        true -> {},
        false -> { crash Trap; }
    }
}
"#;
    for (case, call, allowed) in [
        (
            "ordinary",
            "forward(@mutable counter, @scratch.amount[..])",
            true,
        ),
        (
            "restricted",
            "forward(@mutable counter, @fixed.amount[..])",
            false,
        ),
        (
            "native",
            "read_native(@mutable counter, Input { base: address_of(@scratch.amount[0]) as u64 })",
            true,
        ),
        (
            "forwarded-native",
            "forward_native(@mutable counter, Input { base: address_of(@scratch.amount[0]) as u64 })",
            true,
        ),
        (
            "forwarded-restricted",
            "verify(@mutable counter, @fixed.amount[..])",
            false,
        ),
    ] {
        let main_source = source
            .replace("DECLARATIONS", &declarations)
            .replace("CALL", call);
        let (command_succeeded, report) = project::check(
            &format!("provider-scalar-slice-{case}"),
            &[("main.omg", &main_source), ("build.omg", &build)],
            &["--check", "--target", "windows_x86_64", "build.omg"],
        );
        assert_eq!(command_succeeded, allowed, "{case}: {report}");
        if !allowed {
            assert!(report.contains("not allowed to read"), "{case}: {report}");
        }
    }
}

#[test]
fn blocking_provider_writes_follow_a_forwarded_scalar_slice() {
    let declarations = DECLARATIONS
        .replace("WRITERS", "[]")
        .replace("amount: u32", "amount: [i16; 2]");
    let source = r#"use {omega}/language/core/memory/unsafe.omg;
DECLARATIONS
public boundary trait Change {
    machine update(samples: @mutable [i16], count: u64) -> i64
        blocks? reaches |unsafe|::ForeignCodeExecution
        requires samples.length > 0 && count <= samples.length;
}

public Provider satisfies Change {
    machine update(samples: @mutable [i16], count: u64) -> i64
        blocks? requires samples.length > 0 && count <= samples.length {
        samples[0] = 9;
        1
    }
}

machine forward(samples: @mutable [i16]) -> i64
    blocks? reaches |unsafe|::ForeignCodeExecution {
    transition samples.length > 0 {
        true -> blocks? Change::update(samples, samples.length),
        false -> 0
    }
}

public machine main()
    blocks? reaches |unsafe|::ForeignCodeExecution
    crashes? Trap {
    mutable fixed: Stub = Stub { ticket: stamp(Ticket { amount: [0, 0] }), count: 0 };
    mutable scratch: Ticket = Ticket { amount: [0, 0] };
    let count: i64 = blocks? forward(@mutable FIELD.amount[1..2]);
    transition count == 1 && scratch.amount[0] == 0 && scratch.amount[1] == 9 {
        true -> {},
        false -> { crash Trap; }
    }
}
"#;
    let build = SELECT_CHANGE.replace("windows_x86_64", "linux_x86_64");
    for (field, allowed) in [("scratch", true), ("fixed.ticket", false)] {
        let main_source = source
            .replace("DECLARATIONS", &declarations)
            .replace("FIELD", field);
        let project = project::stage(
            &format!("blocking-slice-{field}"),
            &[("main.omg", &main_source), ("build.omg", &build)],
        );
        let (command_succeeded, report) = project::status(&project::omega(
            project.path(),
            &["--check", "--target", "linux_x86_64", "build.omg"],
        ));
        assert_eq!(command_succeeded, allowed, "{field}: {report}");
        if !allowed {
            assert!(report.contains("not allowed to write"), "{field}: {report}");
        } else if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
            for action in ["run", "build"] {
                let output = project::observe(project.path(), &[action, "build.omg"]);
                assert!(output.status.success(), "{action}: {output:?}");
                assert!(
                    output.stdout.is_empty() && output.stderr.is_empty(),
                    "{action}: {output:?}"
                );
            }
        }
    }
}

#[test]
fn a_checked_host_provider_can_write_only_the_unprotected_slice_through_a_helper() {
    let declarations = DECLARATIONS
        .replace("WRITERS", "[]")
        .replace("amount: u32", "amount: [Counter; 2]");
    let source = r#"use {omega}/language/core/authority/presentation_authority.omg as presentation;
DECLARATIONS
public data Counter [copy] { value: u32; }

public boundary trait Change {
    machine update(counters: @mutable [Counter]) -> bool8
        reaches |presentation|::WindowManagement;
}

public Provider satisfies Change {
    machine update(counters: @mutable [Counter]) -> bool8 {
        transition counters.length > 0 {
            true -> {
                counters[0].value = 9;
                true
            },
            false -> false
        }
    }
}

machine forward(counters: @mutable [Counter]) -> bool8
    reaches |presentation|::WindowManagement {
    Change::update(counters)
}

public machine main()
    reaches |presentation|::WindowManagement
    crashes? Trap {
    let zero: Counter = Counter { value: 0 };
    mutable fixed: Ticket in Stamped = stamp(Ticket { amount: [zero, zero] });
    mutable scratch: Ticket = Ticket { amount: [zero, zero] };
    let changed: bool8 = forward(@mutable FIELD.amount[1..2]);
    transition changed && scratch.amount[0].value == 0 && scratch.amount[1].value == 9 {
        true -> {},
        false -> { crash Trap; }
    }
}
"#;
    let build = r#"use main.omg as app;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "record_slice" };
    Build::select_provider::<|app|::Change, |app|::Provider>(builder, windows_x86_64);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
}"#;
    for (label, field, allowed) in [
        ("open-host-slice", "scratch", true),
        ("protected-host-slice", "fixed", false),
    ] {
        let main_source = source
            .replace("DECLARATIONS", &declarations)
            .replace("FIELD", field);
        let (command_succeeded, report) = project::check(
            label,
            &[("main.omg", &main_source), ("build.omg", build)],
            &["--check", "--target", "windows_x86_64", "build.omg"],
        );
        assert_eq!(command_succeeded, allowed, "{label}: {report}");
        if !allowed {
            assert!(report.contains("not allowed to write"), "{label}: {report}");
        }
    }
}

#[test]
fn an_unselected_host_call_checks_its_operands_without_supplying_a_provider() {
    let declarations = DECLARATIONS
        .replace("WRITERS", "[]")
        .replace("amount: u32", "amount: [Counter; 2]");
    let source = r#"use {omega}/language/core/authority/presentation_authority.omg as presentation;
DECLARATIONS
public data Counter [copy] { value: u32; }

public boundary trait Change {
    machine update(counters: @mutable [Counter]) -> bool8
        reaches |presentation|::WindowManagement;
}

machine forward(counters: @mutable [Counter]) -> bool8
    reaches |presentation|::WindowManagement {
    Change::update(counters)
}

public machine edit() reaches |presentation|::WindowManagement {
    let zero: Counter = Counter { value: 0 };
    mutable fixed: Ticket in Stamped = stamp(Ticket { amount: [zero, zero] });
    mutable scratch: Ticket = Ticket { amount: [zero, zero] };
    _ = forward(@mutable FIELD.amount[1..2]);
}

public machine idle() {}
"#;
    let build = r#"use main.omg as app;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "record_slice" };
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::ENTRY);
}"#;
    for (label, entry, field, refusal) in [
        ("unused-host", "idle", "scratch", None),
        (
            "unused-sealed",
            "idle",
            "fixed",
            Some("not allowed to write"),
        ),
        ("required-host", "edit", "scratch", Some("no provider")),
    ] {
        let main_source = source
            .replace("DECLARATIONS", &declarations)
            .replace("FIELD", field);
        let build = build.replace("ENTRY", entry);
        let (command_succeeded, report) = project::check(
            label,
            &[("main.omg", &main_source), ("build.omg", &build)],
            &["--check", "--target", "linux_x86_64", "build.omg"],
        );
        assert_eq!(command_succeeded, refusal.is_none(), "{label}: {report}");
        if let Some(message) = refusal {
            assert!(report.contains(message), "{label}: {report}");
        }
    }
}

#[test]
fn native_mutable_byte_view_checks_the_callers_backing() {
    // Native calls are checked only. No foreign routine is loaded or executed.
    let source = r#"use {omega}/language/core/memory/access.omg;
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg;
use {omega}/language/core/memory/unsafe.omg;
use {omega}/language/core/authority/native_execution_authority.omg as native_exec;

public data Page {
    bytes: [u8; 4];
}
public domain Page::Sealed access Policy;
Policy satisfies |layout|::AccessPolicy {
    machine plan(
        schema: |reflect|::TypeSchema
    ) -> |layout|::AccessPlan
        reaches none
    {
        mutable p: |layout|::AccessPlan = |access|::new_plan(@schema, |layout|::Issuance::Only { routes: [|reflect|::callable(seal_page)] });
        |access|::allow_writers(@mutable p, schema, []);
        p
    }
}
machine seal_page(
) -> Page in Page::Sealed {
    Page { bytes: [0, 0, 0, 0] } as + Page::Sealed
}
public data Pages {
    fixed: Page in Page::Sealed;
    scratch: [u8; 4];
}
public boundary trait Native {
    machine read(
        stream: u64,
        out: @mutable [u8],
        length: u32
    ) -> i32
        reaches REACH;
}
machine fill(
    out: @mutable [u8]
)
    reaches REACH
{
    _ = Native::read(0, out, 1);
}
machine relay(
    pages: @mutable Pages
)
    reaches REACH
{
    fill(@mutable pages.ARRAY[1..3]);
}
public machine main()
    reaches Native + |native_exec|::NativeImageLoad + |unsafe|::ForeignCodeExecution
{
    mutable pages: Pages = Pages { fixed: seal_page(), scratch: [0, 0, 0, 0] };
    relay(@mutable pages);
}"#;
    let build = r#"use main.omg as app;
use {omega}/language/core/process/external_binding.omg as native;
use {omega}/language/core/memory/unsafe.omg;
machine build(
    builder: @mutable BuildPlan
) {
    builder.product = BuildProduct::Application { name: "native_views" };
    Build::enable_unsafe::<|unsafe|::ForeignCodeExecution>(builder);
    Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);
    Build::bind_native::<|app|::Native::read>(
        builder,
        windows_x86_64,
        |native|::ForeignBinding::DllImport {
            import: |native|::DllImport::PeByName { library: "shlwapi.dll", export: "IStream_Read" }
        }
    );
}"#;
    // Naming the foreign call's execution authority must not hide the
    // actual borrow, or let an import write through a protected sibling.
    let execution = "|unsafe|::ForeignCodeExecution";
    for (label, effect, field, allowed) in [
        ("native-writable-slice", "Native", "scratch", true),
        ("native-sealed-slice", "Native", "fixed.bytes", false),
        ("foreign-writable-slice", execution, "scratch", true),
        ("foreign-sealed-slice", execution, "fixed.bytes", false),
    ] {
        let main_source = source.replace("ARRAY", field).replace("REACH", effect);
        let (command_succeeded, report) = project::check(
            label,
            &[("main.omg", &main_source), ("build.omg", build)],
            &["--check", "--target", "windows_x86_64", "build.omg"],
        );
        assert_eq!(command_succeeded, allowed, "{label}: {report}");
        if !allowed {
            assert!(
                report.contains("not allowed to write")
                    || report.contains("memory accesses are unresolved"),
                "{label}: {report}"
            );
        }
    }
}

#[test]
fn runtime_indexed_reference_borrows_enforce_domain_policies_in_loops() {
    let source = r#"
use {omega}/language/core/memory/access.omg;
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg;

data Slot { sealed: AtomicU64; open: AtomicU64; }
domain Slot::Guarded access SlotPolicy;
SlotPolicy satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan reaches none {
        mutable p: |layout|::AccessPlan = |access|::new_plan(
            @schema, |layout|::Issuance::Only { routes: [|reflect|::callable(make_slot)] });
        |access|::RULE(@mutable p, |reflect|::field(Slot::sealed), []);
        p
    }
}
machine make_slot() -> Slot in Slot::Guarded {
    mutable slot: Slot;
    slot as +Slot::Guarded
}
data Pool { slots: [Slot in Slot::Guarded; 2]; }

machine write_slot_field(slot: @mutable Slot in Slot::Guarded) {
    slot.WRITE_FIELD.store(1u64, Publish);
}

machine write_slot(pool: @mutable Pool, idx: u64)
requires idx < 2u64 {
    let slot: @mutable Slot in Slot::Guarded = @mutable pool.slots[idx];
    write_slot_field(slot);
}

machine write_loop(pool: @mutable Pool, idx: u64, rem: u64)
requires idx <= 2u64, rem <= 2u64, idx + rem == 2u64
terminates by rem {
    transition rem > 0u64 {
        true -> step(pool, idx, rem),
        false -> done()
    }
    machine step(pool: @mutable Pool, idx: u64, rem: u64)
    requires idx < 2u64, rem <= 2u64, rem > 0u64, idx + rem == 2u64
    terminates by rem {
        write_slot(pool, idx);
        write_loop(pool, idx + 1u64, rem - 1u64);
    }
    machine done() {}
}

machine read_loop(pool: @Pool, idx: u64, rem: u64, acc: u64) -> u64
requires idx <= 2u64, rem <= 2u64, idx + rem == 2u64
terminates by rem {
    transition rem > 0u64 {
        true -> step(pool, idx, rem, acc),
        false -> acc
    }
    machine step(pool: @Pool, idx: u64, rem: u64, acc: u64) -> u64
    requires idx < 2u64, rem <= 2u64, rem > 0u64, idx + rem == 2u64
    terminates by rem {
        let slot: @Slot in Slot::Guarded = @pool.slots[idx];
        let v: u64 = slot.READ_FIELD.load(Receive);
        read_loop(pool, idx + 1u64, rem - 1u64, acc +% v)
    }
}

public machine main() {
    mutable pool: Pool = Pool { slots: [make_slot(), make_slot()] };
    write_loop(@mutable pool, 0u64, 2u64);
    let _sum: u64 = read_loop(@pool, 0u64, 2u64, 0u64);
}
"#;
    for (label, rule, write_field, read_field, expected_error) in [
        ("open-fields", "allow_writers", "open", "open", None),
        (
            "sealed-write",
            "allow_writers",
            "sealed",
            "open",
            Some("not allowed to write"),
        ),
        (
            "sealed-read",
            "allow_readers",
            "open",
            "sealed",
            Some("not allowed to read"),
        ),
    ] {
        let main_source = source
            .replace("RULE", rule)
            .replace("WRITE_FIELD", write_field)
            .replace("READ_FIELD", read_field);
        let (command_succeeded, report) = project::check(
            label,
            &[
                (
                    "build.omg",
                    include_str!("../../../fixtures/domains/run/access_plan_issuer/build.omg"),
                ),
                ("main.omg", &main_source),
            ],
            &[
                "--check",
                "--build-input",
                "build.omg",
                "--build-input",
                "main.omg",
                "build.omg",
            ],
        );
        assert_eq!(
            command_succeeded,
            expected_error.is_none(),
            "{label}: {report}"
        );
        if let Some(expected_fragment) = expected_error {
            assert!(report.contains(expected_fragment), "{label}: {report}");
        }
    }
}

#[test]
fn borrowed_byte_slices_and_fixed_array_casts_enforce_domain_policies() {
    let source = r#"
use {omega}/language/core/memory/access.omg;
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/authority/process_authority.omg as proc;
use {omega}/language/core/types/reflect.omg;
use {system}/arguments/arguments.omg as args;

data Page { bytes: [u8; 16]; sealed: [u8; 16]; }
domain Page::Guarded access PagePolicy;
PagePolicy satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan reaches none {
        mutable p: |layout|::AccessPlan = |access|::new_plan(
            @schema, |layout|::Issuance::Only { routes: [|reflect|::callable(make_page)] });
        |access|::allow_writers(@mutable p, |reflect|::field(Page::bytes), []);
        |access|::allow_readers(@mutable p, |reflect|::field(Page::bytes), []);
        p
    }
}
machine make_page() -> Page in Page::Guarded {
    mutable page: Page;
    page as +Page::Guarded
}

machine copy8_chunk(src: @[u8], dst: @mutable [u8], off: u64, _page: @Page in Page::Guarded)
requires src.length >= 8u64 && off <= src.length - 8u64
    && dst.length >= 8u64 && off <= dst.length - 8u64
reaches none {
    let s: @[u8; 8] = @src[off..(off + 8u64)] as @[u8; 8];
    let d: @mutable [u8; 8] = @mutable dst[off..(off + 8u64)] as @mutable [u8; 8];
    $d = $s;
}

public machine main() reaches |proc|::ProcessArguments {
    let page: Page in Page::Guarded = make_page();
    mutable src: [u8; 16];
    mutable dst: [u8; 16];
    let n: u64 = |args|::CommandLine::read_command_line_slice(@mutable src[..]);
    let off: u64 = match n == 0u64 { true -> 0u64, false -> 0u64 };
    copy8_chunk(@src[..], @mutable dst[..], off, @page);
}
"#;
    let build = r#"use main.omg as app;
use {omega}/build/dependency.omg;
use {omega}/language/core/authority/process_authority.omg as process;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "copy8_domain_test" };
    let system_desc: DependencyDescription = |dependency|::from_source(Source::Bundled { name: "system" });
    let system_reach: [BoundaryServiceReference; 1] = [
        Build::service::<|process|::ProcessArguments>(builder)
    ];
    _ = |dependency|::add(builder, system_desc, @system_reach[..]);
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
}
"#;
    let (command_succeeded, report) = project::check(
        "copy8-domain",
        &[("main.omg", source), ("build.omg", build)],
        &["--check", "--target", "linux_x86_64", "build.omg"],
    );
    assert!(command_succeeded, "copy8-domain: {report}");
}

#[test]
fn witness_without_closed_callers_prunes_unreachable_folded_private_helpers() {
    let build = r#"use main.omg as app;
use {omega}/language/core/process/external_binding.omg as native;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::SharedLibrary { name: "cursor_lib" };
    Build::select_provider::<|app|::Fs, |app|::PosixProvider>(builder, linux_x86_64);
    Build::select_provider::<|app|::Fs, |app|::WindowsProvider>(builder, windows_x86_64);
    Build::export_native::<|app|::ping>(builder, linux_x86_64, |native|::ForeignExport::ElfVersioned {
        symbol: "ping", version: "", section: ""
    });
}"#;
    for (label, helper_vis, extra_write, ordinary_caller, allowed) in [
        ("private-helper", "", "", "", true),
        ("public-helper", "public ", "", "", false),
        (
            "ordinary-caller",
            "",
            "",
            "public machine ordinary(directory: @mutable ReadDir) -> u64 terminates? { helper_read(directory) }",
            false,
        ),
        (
            "forbidden-handle-write",
            "",
            "directory.cursor.handle = 0u64;",
            "",
            false,
        ),
    ] {
        let source = format!(
            r#"use {{omega}}/language/core/memory/layout.omg as layout;
use {{omega}}/language/core/types/reflect.omg as reflect;
use {{omega}}/language/core/memory/access.omg as access;

public data Cursor {{
    handle: u64;
    offset: u64;
}}

public domain Cursor::Open access CursorAccess;
CursorAccess satisfies |layout|::AccessPolicy {{
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan reaches none {{
        mutable plan: |layout|::AccessPlan = |access|::new_plan(
            @schema, |layout|::Issuance::Only {{ routes: [] }}
        );
        |access|::allow_writers(@mutable plan, schema, [|reflect|::callable(Fs::read_dir_next)]);
        |access|::allow_writers(@mutable plan, |reflect|::field(Cursor::handle), []);
        |access|::allow_readers(@mutable plan, |reflect|::field(Cursor::handle),
            [|reflect|::callable(Fs::read_dir_next)]);
        plan
    }}
}}

public data ReadDir [linear] {{
    cursor: Cursor in Cursor::Open;
}}

public boundary trait Fs {{
    machine read_dir_next(directory: @mutable ReadDir) -> u64 terminates? reaches none;
}}

{helper_vis}machine helper_read(directory: @mutable ReadDir) -> u64 terminates? reaches none {{
    next(directory)
    machine next(directory: @mutable ReadDir) -> u64 terminates? {{
        child(directory)
    }}
    machine child(directory: @mutable ReadDir) -> u64 terminates? {{
        directory.cursor.offset = directory.cursor.offset +% 1u64;
        {extra_write}
        transition directory.cursor.offset == 0u64 {{
            true -> next(directory),
            false -> directory.cursor.handle
        }}
    }}
}}

public PosixProvider satisfies Fs {{
    machine read_dir_next(directory: @mutable ReadDir) -> u64 terminates? {{
        helper_read(directory)
    }}
}}

public WindowsProvider satisfies Fs {{
    machine read_dir_next(directory: @mutable ReadDir) -> u64 terminates? {{
        helper_read(directory)
    }}
}}

public machine ping() -> u64 {{ 0u64 }}
{ordinary_caller}
"#
        );
        let (command_succeeded, report) = project::check(
            label,
            &[("main.omg", &source), ("build.omg", build)],
            &["--check", "--target", "linux_x86_64", "build.omg"],
        );
        assert_eq!(command_succeeded, allowed, "{label}: {report}");
        if !allowed {
            assert!(report.contains("not allowed to write"), "{label}: {report}");
        }
    }
}

#[test]
fn runtime_indexed_reference_field_borrow_enforces_domain_policies() {
    let build = r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "app" };
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
}"#;
    for (label, writer, allowed) in [
        ("authorized", "set_edge_label", true),
        ("unauthorized", "ping", false),
    ] {
        let source = format!(
            r#"use {{omega}}/language/core/memory/layout.omg as layout;
use {{omega}}/language/core/types/reflect.omg as reflect;
use {{omega}}/language/core/memory/access.omg as access;

data EdgeDesc [copy] {{
    label_len: u8;
}}
domain EdgeDesc::Guarded access EdgePolicy;
EdgePolicy satisfies |layout|::AccessPolicy {{
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan reaches none {{
        mutable p: |layout|::AccessPlan = |access|::new_plan(
            @schema, |layout|::Issuance::Only {{ routes: [|reflect|::callable(make_edge)] }});
        |access|::allow_writers(@mutable p, |reflect|::field(EdgeDesc::label_len), [|reflect|::callable({writer})]);
        p
    }}
}}
machine make_edge() -> EdgeDesc in EdgeDesc::Guarded {{
    EdgeDesc {{ label_len: 0u8 }} as +EdgeDesc::Guarded
}}
data Envelope [copy] {{
    lsp: [u8; 4];
}}
data FilterGraph {{
    edges: [EdgeDesc in EdgeDesc::Guarded; 4];
    envelopes: [Envelope; 4];
}}
machine make_graph() -> FilterGraph {{
    let envs: [Envelope; 4];
    FilterGraph {{
        edges: [make_edge(), make_edge(), make_edge(), make_edge()],
        envelopes: envs,
    }}
}}
machine ping() -> u64 {{ 0u64 }}
machine set_edge_label(e: @mutable EdgeDesc in EdgeDesc::Guarded) terminates? {{
    e.label_len = 1u8;
}}
machine read_lsp(lsp: @[u8]) -> u8 requires lsp.length > 0u64 terminates? {{
    lsp[0u64]
}}
machine resolve_input_pad(g: @mutable FilterGraph, idx: u64) -> u8
requires idx < 4u64 terminates? {{
    set_edge_label(@mutable g.edges[idx]);
    read_lsp(@g.envelopes[idx].lsp[..])
}}
public machine main() terminates? {{
    mutable g: FilterGraph = make_graph();
    _ = resolve_input_pad(@mutable g, 0u64);
}}
"#
        );
        let (command_succeeded, report) = project::check(
            label,
            &[("main.omg", &source), ("build.omg", build)],
            &["--check", "--target", "linux_x86_64", "build.omg"],
        );
        assert_eq!(command_succeeded, allowed, "{label}: {report}");
        if !allowed {
            assert!(report.contains("not allowed to write"), "{label}: {report}");
        }
    }

    for (label, writer, allowed) in [
        ("large-array-authorized", "write_large", true),
        ("large-array-unauthorized", "ping", false),
    ] {
        let source = format!(
            r#"use {{omega}}/language/core/memory/layout.omg as layout;
use {{omega}}/language/core/types/reflect.omg as reflect;
use {{omega}}/language/core/memory/access.omg as access;

data EdgeDesc [copy] {{
    label_len: u8;
}}
data BigGraph {{
    edges: [EdgeDesc; 4097];
}}
domain BigGraph::Guarded access BigPolicy;
BigPolicy satisfies |layout|::AccessPolicy {{
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan reaches none {{
        mutable p: |layout|::AccessPlan = |access|::new_plan(
            @schema, |layout|::Issuance::Only {{ routes: [|reflect|::callable(make_big)] }});
        |access|::allow_writers(@mutable p, schema, [|reflect|::callable({writer})]);
        p
    }}
}}
machine make_big() -> BigGraph in BigGraph::Guarded {{
    mutable b: BigGraph;
    b as +BigGraph::Guarded
}}
machine ping() -> u64 {{ 0u64 }}
machine write_large(e: @mutable EdgeDesc) terminates? {{
    e.label_len = 1u8;
}}
machine resolve_large(g: @mutable BigGraph in BigGraph::Guarded, idx: u64)
requires idx < 4097u64 terminates? {{
    write_large(@mutable g.edges[idx]);
}}
public machine main() terminates? {{
    mutable g: BigGraph in BigGraph::Guarded = make_big();
    resolve_large(@mutable g, 0u64);
}}
"#
        );
        let (command_succeeded, report) = project::check(
            label,
            &[("main.omg", &source), ("build.omg", build)],
            &["--check", "--target", "linux_x86_64", "build.omg"],
        );
        assert_eq!(command_succeeded, allowed, "{label}: {report}");
        if !allowed {
            assert!(report.contains("not allowed to write"), "{label}: {report}");
        }
    }
}

#[test]
fn representation_view_window_over_governed_bytes_enforces_writers() {
    let build = r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "app" };
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
}"#;
    for (label, reader, allowed) in [("allowed", "main", true), ("denied", "ping", false)] {
        let source = format!(
            r#"use {{omega}}/language/core/memory/layout.omg as layout;
use {{omega}}/language/core/types/reflect.omg as reflect;
use {{omega}}/language/core/memory/access.omg as access;

data Page [copy] {{
    v: u8;
}}
domain Page::Guarded access PagePolicy;
PagePolicy satisfies |layout|::AccessPolicy {{
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan reaches none {{
        mutable p: |layout|::AccessPlan = |access|::new_plan(
            @schema, |layout|::Issuance::Only {{ routes: [|reflect|::callable(make_page)] }});
        |access|::allow_readers(@mutable p, |reflect|::field(Page::v), [|reflect|::callable({reader})]);
        |access|::allow_writers(@mutable p, |reflect|::field(Page::v), [|reflect|::callable(main)]);
        p
    }}
}}
machine make_page() -> Page in Page::Guarded {{
    Page {{ v: 0u8 }} as +Page::Guarded
}}
machine ping() -> u64 {{ 0u64 }}
machine step_pi16(pa: @mutable [u8], pos: u64) -> u8
requires pos <= 16u64 && pa.length >= 32u64 terminates? {{
    let view: @mutable [u8; 16] = @mutable pa[pos..(pos + 16u64)] as @mutable [u8; 16];
    view[0u64] = 1u8;
    view[0u64]
}}
public machine main() terminates? {{
    let page: Page in Page::Guarded = make_page();
    let _v: u8 = page.v;
    mutable bytes: [u8; 32];
    _ = step_pi16(@mutable bytes[..], 4u64);
}}
"#
        );
        let (command_succeeded, report) = project::check(
            label,
            &[("main.omg", &source), ("build.omg", build)],
            &["--check", "--target", "linux_x86_64", "build.omg"],
        );
        assert_eq!(command_succeeded, allowed, "{label}: {report}");
        if !allowed {
            assert!(report.contains("not allowed to read"), "{label}: {report}");
        }
    }
}

#[test]
fn recursive_slice_window_and_empty_array_actuals_enforce_domain_policies() {
    let build = r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "app" };
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
}"#;
    for (label, writer, allowed) in [("allowed", "lpc_helper", true), ("denied", "ping", false)] {
        let source = format!(
            r#"use {{omega}}/language/core/memory/layout.omg as layout;
use {{omega}}/language/core/types/reflect.omg as reflect;
use {{omega}}/language/core/memory/access.omg as access;

data Item [copy] {{
    v: i64;
}}
domain Item::Guarded access OutPolicy;
OutPolicy satisfies |layout|::AccessPolicy {{
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan reaches none {{
        mutable p: |layout|::AccessPlan = |access|::new_plan(
            @schema, |layout|::Issuance::Only {{ routes: [|reflect|::callable(make_out)] }});
        |access|::allow_writers(@mutable p, schema, [|reflect|::callable({writer})]);
        p
    }}
}}
machine make_out() -> Item in Item::Guarded {{
    Item {{ v: 0i64 }} as +Item::Guarded
}}
machine ping() -> u64 {{ 0u64 }}
machine lpc_helper(work: @mutable [i64], out: @mutable [Item in Item::Guarded]) {{
    let _f: f64 = 1.0f64 + 2.0f64;
    let _n: u64 = work.length;
    match out.length > 0u64 {{
        true -> {{ out[0u64].v = 1i64; }},
        false -> {{}}
    }};
}}
machine blocks(pcm: @[u8], out: @mutable [Item in Item::Guarded], count: u64)
terminates by count {{
    transition count > 0u64 && pcm.length >= 4u64 {{
        true -> emit_block(@pcm[..], out, count),
        false -> {{}}
    }}
}}
machine emit_block(pcm: @[u8], out: @mutable [Item in Item::Guarded], count: u64)
requires count > 0u64 && pcm.length >= 4u64
terminates by count {{
    mutable empty: [i64; 0];
    lpc_helper(@mutable empty[..], out);
    blocks(@pcm[2u64..], out, count - 1u64)
}}
public machine main() terminates? {{
    let pcm: [u8; 16];
    mutable out: [Item in Item::Guarded; 4] = [make_out(), make_out(), make_out(), make_out()];
    blocks(@pcm[..], @mutable out[..], 2u64);
}}
"#
        );
        let (command_succeeded, report) = project::check(
            label,
            &[("main.omg", &source), ("build.omg", build)],
            &["--check", "--target", "linux_x86_64", "build.omg"],
        );
        assert_eq!(command_succeeded, allowed, "{label}: {report}");
        if !allowed {
            assert!(report.contains("not allowed to write"), "{label}: {report}");
        }
    }
}

#[test]
fn inactive_sum_case_reference_field_still_enforces_active_arm_domain_policy() {
    let build = r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "app" };
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
}"#;
    for (label, writer, allowed) in [("allowed", "write_narrow", true), ("denied", "ping", false)] {
        let source = format!(
            r#"use {{omega}}/language/core/memory/layout.omg as layout;
use {{omega}}/language/core/types/reflect.omg as reflect;
use {{omega}}/language/core/memory/access.omg as access;

data Samples {{
    items: [i16; 4];
}}
domain Samples::Guarded access SamplesPolicy;
SamplesPolicy satisfies |layout|::AccessPolicy {{
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan reaches none {{
        mutable p: |layout|::AccessPlan = |access|::new_plan(
            @schema, |layout|::Issuance::Only {{ routes: [|reflect|::callable(make_samples)] }});
        |access|::allow_writers(@mutable p, schema, [|reflect|::callable({writer})]);
        p
    }}
}}
machine make_samples() -> Samples in Samples::Guarded {{
    mutable s: Samples;
    s as +Samples::Guarded
}}
data SampleWrap {{
    buf: Samples in Samples::Guarded;
}}
data Samples24 {{
    bytes: [u8; 4];
}}
machine ping() -> u64 {{ 0u64 }}
data Output<'buffer> {{
    case Narrow(samples: @'buffer mutable SampleWrap);
    case Packed24(samples: @'buffer mutable Samples24);
}}
machine write_narrow(w: @mutable SampleWrap) terminates? {{
    w.buf.items[0u64] = 0i16;
}}
machine write_packed(w: @mutable Samples24) terminates? {{
    w.bytes[0u64] = 0u8;
}}
machine clear_samples<'buffer>(dst: @mutable Output<'buffer>) terminates? {{
    transition dst {{
        Output::Narrow {{ samples }} -> write_narrow(samples),
        Output::Packed24 {{ samples }} -> write_packed(samples)
    }}
}}
public machine main() terminates? {{
    mutable wrap: SampleWrap = SampleWrap {{ buf: make_samples() }};
    mutable out: Output = Output::Narrow {{ samples: @mutable wrap }};
    clear_samples(@mutable out);
}}
"#
        );
        let (command_succeeded, report) = project::check(
            label,
            &[("main.omg", &source), ("build.omg", build)],
            &["--check", "--target", "linux_x86_64", "build.omg"],
        );
        assert_eq!(command_succeeded, allowed, "{label}: {report}");
        if !allowed {
            assert!(report.contains("not allowed to write"), "{label}: {report}");
        }
    }
}

#[test]
fn struct_stored_view_fields_with_windows_enforce_backing_domain_policies() {
    let build = r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "app" };
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
}"#;
    for (label, writer, allowed) in [("allowed", "write_item", true), ("denied", "ping", false)] {
        let source = format!(
            r#"use {{omega}}/language/core/memory/layout.omg as layout;
use {{omega}}/language/core/types/reflect.omg as reflect;
use {{omega}}/language/core/memory/access.omg as access;

data Page [copy] {{
    v: u8;
}}
domain Page::Guarded access PagePolicy;
PagePolicy satisfies |layout|::AccessPolicy {{
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan reaches none {{
        mutable p: |layout|::AccessPlan = |access|::new_plan(
            @schema, |layout|::Issuance::Only {{ routes: [|reflect|::callable(make_page)] }});
        |access|::allow_readers(@mutable p, |reflect|::field(Page::v), [|reflect|::callable(main)]);
        p
    }}
}}
machine make_page() -> Page in Page::Guarded {{
    Page {{ v: 0u8 }} as +Page::Guarded
}}
data OutItem [copy] {{
    v: u8;
}}
domain OutItem::Guarded access OutPolicy;
OutPolicy satisfies |layout|::AccessPolicy {{
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan reaches none {{
        mutable p: |layout|::AccessPlan = |access|::new_plan(
            @schema, |layout|::Issuance::Only {{ routes: [|reflect|::callable(make_item)] }});
        |access|::allow_writers(@mutable p, schema, [|reflect|::callable({writer})]);
        p
    }}
}}
machine make_item() -> OutItem in OutItem::Guarded {{
    OutItem {{ v: 0u8 }} as +OutItem::Guarded
}}
machine ping() -> u64 {{ 0u64 }}
data Job<'m, 'p, 'o, 'g> {{
    masks: @'m [u8];
    map: @'p [u32];
    out: @'o mutable [u8];
    items: @'g mutable [OutItem in OutItem::Guarded];
}}
machine read_u8(src: @[u8]) -> u8 requires src.length > 0u64 {{
    src[0u64]
}}
machine read_u32(src: @[u32]) -> u32 requires src.length > 0u64 {{
    src[0u64]
}}
machine write_u8(dst: @mutable [u8], v: u8) requires dst.length > 0u64 {{
    dst[0u64] = v;
}}
machine write_item(dst: @mutable [OutItem in OutItem::Guarded], v: u8)
requires dst.length > 0u64 {{
    dst[0u64].v = v;
}}
machine draw_glyph<'m, 'p, 'o, 'g>(j: @mutable Job<'m, 'p, 'o, 'g>) {{
    let m: u8 = match j.masks.length > 0u64 {{
        true -> read_u8(@j.masks[..]),
        false -> 0u8
    }};
    let _k: u32 = match j.map.length > 0u64 {{
        true -> read_u32(@j.map[..]),
        false -> 0u32
    }};
    match j.out.length > 0u64 {{
        true -> write_u8(@mutable j.out[..], m),
        false -> {{}}
    }};
    match j.items.length > 0u64 {{
        true -> write_item(@mutable j.items[..], m),
        false -> {{}}
    }};
}}
machine step<'m, 'p, 'o, 'g>(j: @mutable Job<'m, 'p, 'o, 'g>, n: u64) terminates by n {{
    transition n > 0u64 {{
        true -> step_advance(j, n),
        false -> {{}}
    }}

    machine step_advance(j: @mutable Job<'m, 'p, 'o, 'g>, n: u64) terminates by n
        requires n > 0u64 {{ draw_glyph(j); step(j, n - 1u64) }}
}}
public machine main() terminates? {{
    let page: Page in Page::Guarded = make_page();
    let _v: u8 = page.v;
    let masks: [u8; 4];
    let map: [u32; 4];
    mutable out: [u8; 4];
    mutable items: [OutItem in OutItem::Guarded; 2] = [make_item(), make_item()];
    mutable j: Job = Job {{
        masks: @masks[..],
        map: @map[..],
        out: @mutable out[..],
        items: @mutable items[..],
    }};
    step(@mutable j, 1u64);
}}
"#
        );
        let (command_succeeded, report) = project::check(
            label,
            &[("main.omg", &source), ("build.omg", build)],
            &["--check", "--target", "linux_x86_64", "build.omg"],
        );
        assert_eq!(command_succeeded, allowed, "{label}: {report}");
        if !allowed {
            assert!(report.contains("not allowed to write"), "{label}: {report}");
        }
    }
}
