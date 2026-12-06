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
fn matching_a_sum_reads_its_tag_and_the_scalar_payloads_it_binds() {
    let template = r#"
use {omega}/language/core/access/access.omg;
use {omega}/language/core/layout.omg;
use {omega}/language/core/reflect/reflect.omg;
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
machine is_empty(answer: @Answer in Answer::Sealed) -> bool {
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
        let (ok, report) = check(
            &source,
            "",
            "let a: Answer in Answer::Sealed = seal(); _ = is_empty(@a);",
        );
        assert_eq!(ok, allowed, "{subject} with {arm}: {report}");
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
        ("@mutable ", "ticket.amount = 0u32;", "ordinal: i32", "1i32", "blocks?", false),
    ] {
        let main = format!(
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
        let (ok, report) = project::check(
            "sealed-observation",
            &[("main.omg", main.as_str()), ("build.omg", SELECT_CLOCK)],
            &["--check", "--target", "linux_x86_64", "build.omg"],
        );
        assert_eq!(ok, allowed, "{report}");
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
            let main = format!(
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
            let (ok, report) = project::check(
                "sealed-sibling",
                &[("main.omg", main.as_str()), ("build.omg", SELECT_CLOCK)],
                if allowed {
                    &["run", "--target", "linux_x86_64", "build.omg"]
                } else {
                    &["--check", "--target", "linux_x86_64", "build.omg"]
                },
            );
            assert_eq!(ok, allowed, "{report}");
            if !allowed {
                assert!(report.contains(denied), "{report}");
            }
        }
    }
}

#[test]
fn a_selected_byte_write_follows_the_slice_to_its_array() {
    let source = r#"
use {omega}/language/core/access/access.omg;
use {omega}/language/core/filesystem_authority.omg as authority;
use {omega}/language/core/layout.omg;
use {omega}/language/core/reflect/reflect.omg;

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
        let main = source.replace("ARRAY", array).replace("SERVICE", service);
        let command = if refusal.is_some() { "--check" } else { "run" };
        let (ok, report) = project::check(
            "selected-slice",
            &[("main.omg", &main), ("build.omg", SELECT_CLOCK)],
            &[command, "--target", "linux_x86_64", "build.omg"],
        );
        assert_eq!(ok, refusal.is_none(), "{service} on {array}: {report}");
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
        let (ok, report) = project::check(
            "delegated-boundary-writer",
            &[("main.omg", &source), ("build.omg", &platforms)],
            &[command, "--target", "linux_x86_64", "build.omg"],
        );
        assert_eq!(ok, allowed, "{report}");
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
        let (ok, report) = project::check(
            "inline-provider-input",
            &[("main.omg", &source), ("build.omg", SELECT_CLOCK)],
            &[command, "--target", "linux_x86_64", "build.omg"],
        );
        assert_eq!(ok, allowed, "{report}");
        if !allowed {
            assert!(report.contains("not allowed to write"), "{report}");
        }
    }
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
        let (ok, report) = project::check(
            "owned-boundary-reader",
            &[("main.omg", &source), ("build.omg", SELECT_CLOCK)],
            &[command, "--target", "linux_x86_64", "build.omg"],
        );
        assert_eq!(ok, allowed, "{report}");
        if !allowed {
            assert!(report.contains("not allowed to read this value in machine `ordinary`"), "{report}");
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
            r#"use {{omega}}/language/core/layout.omg as layout;
use {{omega}}/language/core/reflect/reflect.omg as reflect;
use {{omega}}/language/core/access/access.omg as access;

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
        let (ok, report) = project::check(
            label,
            &[("main.omg", &source), ("build.omg", build)],
            &["--check", "--target", "linux_x86_64", "build.omg"],
        );
        assert_eq!(ok, allowed, "{label}: {report}");
        if !allowed {
            assert!(report.contains("not allowed to write"), "{label}: {report}");
        }
    }
}

#[test]
fn witness_without_closed_callers_prunes_unreachable_folded_private_helpers() {
    let build = r#"use main.omg as app;
use {omega}/language/core/external_binding.omg as native;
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
            r#"use {{omega}}/language/core/layout.omg as layout;
use {{omega}}/language/core/reflect/reflect.omg as reflect;
use {{omega}}/language/core/access/access.omg as access;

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
        let (ok, report) = project::check(
            label,
            &[("main.omg", &source), ("build.omg", build)],
            &["--check", "--target", "linux_x86_64", "build.omg"],
        );
        assert_eq!(ok, allowed, "{label}: {report}");
        if !allowed {
            assert!(report.contains("not allowed to write"), "{label}: {report}");
        }
    }
}
