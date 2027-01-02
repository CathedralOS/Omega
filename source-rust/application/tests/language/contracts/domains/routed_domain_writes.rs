// Verifies `allow_readers` and `allow_writers` field-access rules across loans,
// sums, slices, provider helpers, loops, and struct-stored views.

use super::{ACCESS_ISSUER_BUILD, build_manifest, project};

const ACCESS_IMPORTS: &str = "use {omega}/language/core/memory/access.omg;\n\
use {omega}/language/core/memory/layout.omg;\n\
use {omega}/language/core/types/reflect.omg;\n";

const DECLARATIONS: &str = r#"
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg;
use {omega}/language/core/memory/access.omg;
data Ticket { amount: u32; }
data Stub { ticket: Ticket in Stamped; count: u32; }
domain Ticket::Stamped access TicketPolicy;
TicketPolicy satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan reaches none {
        mutable plan: |layout|::AccessPlan = |access|::new_plan(@schema, |layout|::Issuance::Only { routes: [|reflect|::callable(stamp)] });
        |access|::allow_writers(@mutable plan, |reflect|::field(Ticket::amount), WRITERS);
        plan
    }
}
machine stamp(raw: Ticket) -> Ticket in Stamped { raw as +Stamped }
"#;

const CHANGE: &str = "machine change(ticket: @mutable Ticket in Stamped) { ticket.amount = 9u32; }";
const ENTRY: &str =
    "mutable ticket: Ticket in Stamped = stamp(Ticket { amount: 1u32 }); change(@mutable ticket);";

fn app_manifest(product_name: &str, target_name: &str, extra_statements: &str) -> String {
    build_manifest::hosted_application_manifest(
        product_name,
        "|app|::main",
        &[target_name],
        &[],
        &[],
        &[],
        extra_statements,
    )
}

fn select_clock_manifest() -> String {
    app_manifest(
        "clock_client",
        "linux_x86_64",
        "    Build::select_provider::<|app|::Clock, |app|::ClockProvider>(builder, linux_x86_64);",
    )
}

fn select_change_manifest(target_name: &str, extra_statements: &str) -> String {
    format!(
        "use {{omega}}/language/core/memory/unsafe.omg;\n{}",
        app_manifest(
            "record_update",
            target_name,
            &format!(
                "    Build::enable_unsafe::<|unsafe|::ForeignCodeExecution>(builder);\n\
                 {extra_statements}\
                 \x20   Build::select_provider::<|app|::Change, |app|::Provider>(builder, {target_name});"
            ),
        )
    )
}

fn access_policy(
    domain_header: &str,
    policy_name: &str,
    issuer_routes: &str,
    rules: &str,
) -> String {
    format!(
        "{domain_header} access {policy_name};\n\
         {policy_name} satisfies |layout|::AccessPolicy {{\n\
             machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan reaches none {{\n\
                 mutable plan: |layout|::AccessPlan = |access|::new_plan(@schema, |layout|::Issuance::Only {{ routes: [{issuer_routes}] }});\n\
                 {rules}\n\
                 plan\n\
             }}\n\
         }}"
    )
}

fn sealed_page_policy(visibility: &str, policy_name: &str, issuer: &str) -> String {
    access_policy(
        &format!("{visibility}domain Page::Sealed"),
        policy_name,
        &format!("|reflect|::callable({issuer})"),
        "|access|::allow_writers(@mutable plan, schema, []);",
    )
}

fn assert_access_build(policy: &str, operation: &str, entry: &str, expected_refusal: Option<&str>) {
    let source = format!("{policy}\n{operation}\npublic machine main() {{ {entry} }}");
    let (succeeded, report) = project::check(
        "issued-field-writers",
        &[("build.omg", ACCESS_ISSUER_BUILD), ("main.omg", &source)],
        &[
            "--check",
            "--build-input",
            "build.omg",
            "--build-input",
            "main.omg",
            "build.omg",
        ],
    );
    assert_eq!(succeeded, expected_refusal.is_none(), "{report}");
    if let Some(fragment) = expected_refusal {
        assert!(
            report.contains(fragment),
            "expected `{fragment}`:\n{report}"
        );
    }
}

fn assert_target(
    label: &str,
    manifest: &str,
    source: &str,
    target_name: &str,
    subcommand: &str,
    expected_refusal: Option<&str>,
) {
    let (succeeded, report) = project::check(
        label,
        &[("main.omg", source), ("build.omg", manifest)],
        &[subcommand, "--target", target_name, "build.omg"],
    );
    assert_eq!(succeeded, expected_refusal.is_none(), "{label}: {report}");
    if let Some(fragment) = expected_refusal {
        assert!(
            report.contains(fragment),
            "{label}: expected `{fragment}`:\n{report}"
        );
    }
}

fn assert_linux_check(label: &str, manifest: &str, source: &str, refusal: Option<&str>) {
    assert_target(label, manifest, source, "linux_x86_64", "--check", refusal);
}

fn assert_linux_run_or_check(label: &str, manifest: &str, source: &str, refusal: Option<&str>) {
    let subcommand = if refusal.is_some() { "--check" } else { "run" };
    assert_target(label, manifest, source, "linux_x86_64", subcommand, refusal);
}

fn assert_win64_check(label: &str, manifest: &str, source: &str, refusal: Option<&str>) {
    assert_target(
        label,
        manifest,
        source,
        "windows_x86_64",
        "--check",
        refusal,
    );
}

fn assert_linux_writer_pair(
    authorized: &str,
    unauthorized: &str,
    allowed_label: &str,
    denied_label: &str,
    expected_refusal: &str,
    render_source: impl Fn(&str) -> String,
) {
    let manifest = app_manifest("app", "linux_x86_64", "");
    for (label, actor, refusal) in [
        (allowed_label, authorized, None),
        (denied_label, unauthorized, Some(expected_refusal)),
    ] {
        assert_linux_check(label, &manifest, &render_source(actor), refusal);
    }
}

fn assert_cursor_provider_helper_access_cases(manifest: &str, extra_declarations: &str) {
    let cursor_policy = access_policy(
        "public domain Cursor::Open",
        "CursorAccess",
        "",
        "|access|::allow_writers(@mutable plan, schema, [|reflect|::callable(Fs::read_dir_next)]);\n\
         |access|::allow_writers(@mutable plan, |reflect|::field(Cursor::handle), []);\n\
         |access|::allow_readers(@mutable plan, |reflect|::field(Cursor::handle), [|reflect|::callable(Fs::read_dir_next)]);",
    );
    for (label, visibility, extra_write, ordinary_caller, is_allowed) in [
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
            "{ACCESS_IMPORTS}\
             public data Cursor {{ handle: u64; offset: u64; }}\n\
             {cursor_policy}\n\
             public data ReadDir [linear] {{ cursor: Cursor in Cursor::Open; }}\n\
             public boundary trait Fs {{ machine read_dir_next(directory: @mutable ReadDir) -> u64 terminates? reaches none; }}\n\
             {visibility}machine helper_read(directory: @mutable ReadDir) -> u64 terminates? reaches none {{\n\
                 next(directory)\n\
                 machine next(directory: @mutable ReadDir) -> u64 terminates? {{ child(directory) }}\n\
                 machine child(directory: @mutable ReadDir) -> u64 terminates? {{\n\
                     directory.cursor.offset = directory.cursor.offset +% 1u64;\n\
                     {extra_write}\n\
                     transition directory.cursor.offset == 0u64 {{ true -> next(directory), false -> directory.cursor.handle }}\n\
                 }}\n\
             }}\n\
             public PosixProvider satisfies Fs {{ machine read_dir_next(directory: @mutable ReadDir) -> u64 terminates? {{ helper_read(directory) }} }}\n\
             public WindowsProvider satisfies Fs {{ machine read_dir_next(directory: @mutable ReadDir) -> u64 terminates? {{ helper_read(directory) }} }}\n\
             {extra_declarations}\n{ordinary_caller}\n"
        );
        assert_linux_check(
            label,
            manifest,
            &source,
            (!is_allowed).then_some("not allowed to write"),
        );
    }
}

#[test]
fn a_field_writer_can_change_an_issued_ticket_but_cannot_mint_one() {
    let policy = DECLARATIONS.replace("WRITERS", "[|reflect|::callable(change)]");
    assert_access_build(&policy, CHANGE, ENTRY, None);
    let issuer_writes = policy.replace(
        "{ raw as +Stamped }",
        "{ mutable issued: Ticket in Stamped = raw as +Stamped; issued.amount = 9u32; issued }",
    );
    assert_access_build(&issuer_writes, CHANGE, ENTRY, Some("not allowed to write"));
    let sealed_policy = DECLARATIONS.replace("WRITERS", "[|reflect|::callable(stamp)]");
    assert_access_build(&sealed_policy, CHANGE, ENTRY, Some("not allowed to write"));
    assert_access_build(
        &policy,
        "machine change(raw: Ticket) -> Ticket in Stamped { raw as +Stamped }",
        "let ticket: Ticket in Stamped = change(Ticket { amount: 1u32 });",
        Some("not one of the domain's establishment routes"),
    );
}

#[test]
fn sealing_a_field_protects_its_mutable_loans_and_leaves_siblings_writable() {
    let lend_operation = "machine set(amount: @mutable u32) { $amount = 9u32; }\n\
        machine change(stub: @mutable Stub) { set(@mutable stub.ticket.amount); }";
    let entry_body = "let ticket: Ticket in Stamped = stamp(Ticket { amount: 1u32 });\n\
        mutable stub: Stub = Stub { ticket: ticket, count: 0u32 }; change(@mutable stub);";
    let policy = DECLARATIONS.replace("WRITERS", "[|reflect|::callable(change)]");
    assert_access_build(&policy, lend_operation, entry_body, None);

    let sealed_policy = DECLARATIONS.replace("WRITERS", "[]");
    assert_access_build(
        &sealed_policy,
        lend_operation,
        entry_body,
        Some("not allowed to write"),
    );
    assert_access_build(
        &sealed_policy,
        "machine change(stub: @mutable Stub) { stub.count = 2u32; }",
        entry_body,
        None,
    );
}

#[test]
fn matching_a_sum_reads_its_tag_and_the_scalar_payloads_it_binds() {
    let sum_policy = access_policy(
        "domain Answer::Sealed",
        "Seal",
        "|reflect|::callable(seal)",
        "|access|::allow_readers(@mutable plan, SUBJECT, []);",
    );
    let template = format!(
        "{ACCESS_IMPORTS}\
         data Answer {{ case Empty; case Number(value: u32); }}\n\
         {sum_policy}\n\
         machine seal() -> Answer in Answer::Sealed {{ Answer::Number {{ value: 7u32 }} as +Answer::Sealed }}\n\
         machine is_empty(answer: @Answer in Answer::Sealed) -> bool8 {{ transition answer {{ ARM }} }}\n"
    );
    let tag_arm = "Answer::Empty -> true, _ -> false";
    let bind_arm = "Answer::Number { value } -> (value == 0u32), _ -> true";
    let value_field = "|reflect|::field(Answer::Number::value)";
    for (subject, arm, is_allowed) in [
        (value_field, tag_arm, true),
        (value_field, bind_arm, false),
        ("schema", tag_arm, false),
        ("schema", bind_arm, false),
    ] {
        let source = template.replace("SUBJECT", subject).replace("ARM", arm);
        assert_access_build(
            &source,
            "",
            "let answer: Answer in Answer::Sealed = seal(); _ = is_empty(@answer);",
            (!is_allowed).then_some("not allowed to read"),
        );
    }
}

#[test]
fn issuance_alone_allows_an_ordinary_field_write() {
    let policy = DECLARATIONS
        .lines()
        .filter(|line| !line.contains("allow_writers"))
        .collect::<Vec<_>>()
        .join("\n");
    assert_access_build(
        &policy,
        "machine change(ticket: Ticket in Stamped) -> Ticket in Stamped { mutable held: Ticket in Stamped = ticket; held.amount = 9u32; held }",
        "let ticket: Ticket in Stamped = stamp(Ticket { amount: 1u32 }); let changed: Ticket in Stamped = change(ticket);",
        None,
    );
}

#[test]
fn a_selected_scalar_observation_preserves_a_write_sealed_ticket() {
    let policy = DECLARATIONS.replace("WRITERS", "[]");
    let clock_manifest = select_clock_manifest();
    for (loan_prefix, extra_statement, parameter, argument, blocking_modifier, is_allowed) in [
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
            "{policy}\n\
             public boundary trait Clock {{ machine tick({parameter}) -> u32 reaches none {blocking_modifier}; }}\n\
             public ClockProvider satisfies Clock {{ machine tick({parameter}) -> u32 {{ 0u32 }} }}\n\
             machine observe(ticket: {loan_prefix}Ticket in Stamped) -> u32 {blocking_modifier} {{\n\
                 let tick: u32 = {blocking_modifier} Clock::tick({argument});\n\
                 {extra_statement}\n\
                 ticket.amount +% tick\n\
             }}\n\
             public machine main() {blocking_modifier} {{\n\
                 mutable ticket: Ticket in Stamped = stamp(Ticket {{ amount: 8u32 }});\n\
                 _ = {blocking_modifier} observe({loan_prefix}ticket);\n\
             }}"
        );
        assert_linux_check(
            "sealed-observation",
            &clock_manifest,
            &main_source,
            (!is_allowed).then_some("not allowed to write"),
        );
    }
}

#[test]
fn a_selected_numeric_write_checks_the_storage_at_its_actual_argument() {
    let clock_manifest = select_clock_manifest();
    for (restriction_name, denied_fragment) in [
        ("allow_writers", "not allowed to write"),
        ("allow_readers", "not allowed to read"),
    ] {
        let policy = DECLARATIONS
            .replace("WRITERS", "[]")
            .replace("allow_writers", restriction_name);
        for (field_path, is_allowed) in [("count", true), ("ticket.amount", false)] {
            let main_source = format!(
                "{policy}\n\
                 public boundary trait Clock {{ machine tick(cell: @mutable u32) reaches none; }}\n\
                 public ClockProvider satisfies Clock {{ machine tick(cell: @mutable u32) {{ $cell = $cell +% 1u32; }} }}\n\
                 machine advance(row: @mutable Stub) {{ Clock::tick(@mutable row.{field_path}); }}\n\
                 public machine main() crashes? Trap {{\n\
                     let ticket: Ticket in Stamped = stamp(Ticket {{ amount: 8u32 }});\n\
                     mutable row: Stub = Stub {{ ticket: move ticket, count: 0u32 }};\n\
                     advance(@mutable row);\n\
                     transition row.count == 1u32 {{ true -> done(), false -> bad() }}\n\
                     machine done() {{ }}\n\
                     machine bad() crashes? Trap {{ crash Trap; }}\n\
                 }}"
            );
            assert_linux_run_or_check(
                "sealed-sibling",
                &clock_manifest,
                &main_source,
                (!is_allowed).then_some(denied_fragment),
            );
        }
    }
}

#[test]
fn a_selected_byte_write_follows_the_slice_to_its_array() {
    let clock_manifest = select_clock_manifest();
    let page_policy = sealed_page_policy("", "Seal", "seal");
    let source_template = format!(
        "{ACCESS_IMPORTS}\
         use {{omega}}/language/core/authority/filesystem_authority.omg as authority;\n\
         data Page {{ bytes: [u8; 4]; }}\n\
         {page_policy}\n\
         machine seal() -> Page in Page::Sealed {{ Page {{ bytes: [0, 0, 0, 0] }} as +Page::Sealed }}\n\
         data Pages {{ fixed: Page in Page::Sealed; scratch: [u8; 4]; }}\n\
         public boundary trait OtherService {{}}\n\
         public boundary trait Clock {{ machine fill(bytes: @mutable [u8]) reaches SERVICE; }}\n\
         public ClockProvider satisfies Clock {{\n\
             machine fill(bytes: @mutable [u8]) {{\n\
                 transition bytes.length > 0 {{ true -> first(bytes), false -> done() }}\n\
                 machine first(bytes: @mutable [u8]) requires bytes.length > 0 {{ bytes[0] = 7u8; }}\n\
                 machine done() {{}}\n\
             }}\n\
         }}\n\
         machine fill(pages: @mutable Pages) reaches SERVICE {{ Clock::fill(@mutable pages.ARRAY[1..3]); }}\n\
         public machine main() reaches SERVICE crashes? Trap {{\n\
             mutable pages: Pages = Pages {{ fixed: seal(), scratch: [1, 2, 3, 4] }};\n\
             fill(@mutable pages);\n\
             transition pages.scratch[0] == 1u8 && pages.scratch[1] == 7u8 && pages.scratch[2] == 3u8 {{ true -> done(), false -> bad() }}\n\
             machine done() {{}}\n\
             machine bad() crashes? Trap {{ crash Trap; }}\n\
         }}"
    );
    let metadata_service = "|authority|::FilesystemMetadataQuery";
    for (service_name, array_path, expected_refusal) in [
        ("none", "scratch", None),
        ("none", "fixed.bytes", Some("not allowed to write")),
        (metadata_service, "scratch", None),
        (
            metadata_service,
            "fixed.bytes",
            Some("not allowed to write"),
        ),
        (
            "OtherService",
            "scratch",
            Some("memory accesses are unresolved"),
        ),
    ] {
        let main_source = source_template
            .replace("ARRAY", array_path)
            .replace("SERVICE", service_name);
        assert_linux_run_or_check(
            "selected-slice",
            &clock_manifest,
            &main_source,
            expected_refusal,
        );
    }
}

#[test]
fn a_boundary_writer_delegates_its_actual_argument_to_its_provider_and_helpers() {
    let policy = DECLARATIONS
        .replace("data Ticket {", "public data Ticket {")
        .replace("domain Ticket::Stamped", "public domain Ticket::Stamped")
        .replace("WRITERS", "[|reflect|::callable(Clock::advance)]");
    let platform_manifest = app_manifest(
        "clock_client",
        "linux_x86_64",
        "    Build::select_provider::<|app|::Clock, |app|::ClockProvider>(builder, linux_x86_64);\n\
         \x20   Build::select_provider::<|app|::Clock, |app|::OtherClock>(builder, windows_x86_64);",
    );
    for (entry_call, other_body, is_allowed) in [
        ("Clock::advance(@mutable ticket)", "", true),
        ("Clock::advance(@mutable ticket)", "bump(ticket);", false),
        ("bump(@mutable ticket)", "", false),
    ] {
        let main_source = format!(
            "{policy}\n\
             public boundary trait Clock {{ machine advance(ticket: @mutable Ticket in Stamped) reaches none; machine sample(ticket: @mutable Ticket in Stamped) reaches none; }}\n\
             public ClockProvider satisfies Clock {{ machine advance(ticket: @mutable Ticket in Stamped) {{ bump(ticket); }} machine sample(ticket: @mutable Ticket in Stamped) {{ {other_body} }} }}\n\
             public OtherClock satisfies Clock {{ machine advance(ticket: @mutable Ticket in Stamped) {{ bump(ticket); }} machine sample(ticket: @mutable Ticket in Stamped) {{ {other_body} }} }}\n\
             machine bump(ticket: @mutable Ticket in Stamped) {{ ticket.amount = ticket.amount +% 1u32; }}\n\
             public machine main() crashes? Trap {{\n\
                 mutable ticket: Ticket in Stamped = stamp(Ticket {{ amount: 7u32 }});\n\
                 {entry_call};\n\
                 transition ticket.amount == 8u32 {{ true -> done(), false -> wrong() }}\n\
                 machine done() {{}}\n\
                 machine wrong() crashes? Trap {{ crash Trap; }}\n\
             }}"
        );
        assert_linux_run_or_check(
            "delegated-boundary-writer",
            &platform_manifest,
            &main_source,
            (!is_allowed).then_some("not allowed to write"),
        );
    }
}

#[test]
fn an_inline_record_returning_an_enum_keeps_the_lenders_access_rules() {
    let clock_manifest = select_clock_manifest();
    let declarations = DECLARATIONS
        .replace("WRITERS", "[]")
        .replace("amount: u32;", "state: State;")
        .replace("field(Ticket::amount)", "field(Ticket::state)")
        .replace("count: u32;", "side: State;");
    for (field_path, is_allowed) in [("side", true), ("ticket.state", false)] {
        let main_source = format!(
            "{declarations}\n\
             public data State {{ amount: u32; }}\n\
             public data Outcome [copy] {{ case More; case End; }}\n\
             public boundary trait Clock {{ machine tick(cell: @mutable State) -> Outcome reaches none; }}\n\
             public ClockProvider satisfies Clock {{ machine tick(cell: @mutable State) -> Outcome {{ cell.amount = cell.amount +% 1u32; Outcome::More }} }}\n\
             machine advance(row: @mutable Stub) -> Outcome {{ Clock::tick(@mutable row.{field_path}) }}\n\
             public machine main() crashes? Trap {{\n\
                 let ticket: Ticket in Stamped = stamp(Ticket {{ state: State {{ amount: 8u32 }} }});\n\
                 mutable row: Stub = Stub {{ ticket: move ticket, side: State {{ amount: 0u32 }} }};\n\
                 let outcome: Outcome = advance(@mutable row);\n\
                 transition outcome {{ Outcome::More -> check(row.side.amount), Outcome::End -> fail() }}\n\
                 machine check(count: u32) crashes? Trap {{ transition count == 1u32 {{ true -> done(), false -> fail() }} }}\n\
                 machine done() {{}}\n\
                 machine fail() crashes? Trap {{ crash Trap; }}\n\
             }}"
        );
        assert_linux_run_or_check(
            "inline-provider-input",
            &clock_manifest,
            &main_source,
            (!is_allowed).then_some("not allowed to write"),
        );
    }
}

#[test]
fn a_provider_read_of_a_returned_record_slice_checks_the_lending_field() {
    let clock_manifest = select_clock_manifest();
    let declarations = DECLARATIONS
        .replace("WRITERS", "[]")
        .replace("allow_writers", "allow_readers")
        .replace("amount: u32;", "entries: [Entry; 2];")
        .replace("field(Ticket::amount)", "field(Ticket::entries)")
        .replace("count: u32;", "side: [Entry; 2];");
    for (field_path, is_allowed) in [("side", true), ("ticket.entries", false)] {
        let main_source = format!(
            "{declarations}\n\
             public data Entry {{ value: u32; }}\n\
             public data Outcome [copy] {{ case Found; case Missing; }}\n\
             public boundary trait Clock {{ machine find(entries: @[Entry]) -> Outcome reaches none; }}\n\
             public ClockProvider satisfies Clock {{ machine find(entries: @[Entry]) -> Outcome {{ transition entries.length == 2 && entries[1].value == 9u32 {{ true -> Outcome::Found, false -> Outcome::Missing }} }} }}\n\
             machine selected(row: @Stub) -> @[Entry] {{ @row.{field_path}[..] }}\n\
             machine lookup(row: @Stub) -> Outcome {{ Clock::find(selected(row)) }}\n\
             public machine main() crashes? Trap {{\n\
                 let ticket: Ticket in Stamped = stamp(Ticket {{ entries: [Entry {{ value: 2u32 }}, Entry {{ value: 3u32 }}] }});\n\
                 let row: Stub = Stub {{ ticket: move ticket, side: [Entry {{ value: 7u32 }}, Entry {{ value: 9u32 }}] }};\n\
                 match lookup(@row) {{ Outcome::Found -> {{}}, Outcome::Missing -> {{ crash Trap; }} }};\n\
             }}"
        );
        assert_linux_run_or_check(
            "provider-record-slice",
            &clock_manifest,
            &main_source,
            (!is_allowed).then_some("not allowed to read"),
        );
    }
}

#[test]
fn a_provider_can_return_an_issued_value_without_acquiring_its_issuance_or_write_rights() {
    let clock_manifest = select_clock_manifest();
    let policy = DECLARATIONS
        .replace("data Ticket {", "public data Ticket {")
        .replace("domain Ticket::Stamped", "public domain Ticket::Stamped")
        .replace("WRITERS", "[]");
    let base_source = format!(
        "{policy}\n\
         public boundary trait Clock {{ machine tick() -> Ticket in Stamped reaches none; }}\n\
         public ClockProvider satisfies Clock {{ machine tick() -> Ticket in Stamped {{ stamp(Ticket {{ amount: 8u32 }}) }} }}\n\
         machine cost() -> u32 {{ mutable ticket: Ticket in Stamped = Clock::tick(); ticket.amount }}\n\
         public machine main() crashes? Trap {{ match cost() == 8u32 {{ true -> {{}}, false -> {{ crash Trap; }} }}; }}"
    );
    for (source, refusal) in [
        (base_source.clone(), None),
        (
            base_source.replace("ticket.amount", "ticket.amount = 9u32; ticket.amount"),
            Some("not allowed to write"),
        ),
        (
            base_source.replace(
                "stamp(Ticket { amount: 8u32 })",
                "Ticket { amount: 8u32 } as +Stamped",
            ),
            Some("not one of the domain's establishment routes"),
        ),
    ] {
        assert_linux_run_or_check("returned-issued-ticket", &clock_manifest, &source, refusal);
    }
}

#[test]
fn an_owned_boundary_argument_keeps_its_issued_reader_at_the_forwarding_call() {
    let clock_manifest = select_clock_manifest();
    let policy = DECLARATIONS
        .replace("data Ticket {", "public data Ticket {")
        .replace("domain Ticket::Stamped", "public domain Ticket::Stamped")
        .replace("allow_writers", "allow_readers")
        .replace("WRITERS", "[|reflect|::callable(Clock::tick)]");
    for (callee_name, is_allowed) in [("Clock::tick", true), ("ordinary", false)] {
        let ordinary_machine = if is_allowed {
            ""
        } else {
            "machine ordinary(ticket: Ticket in Stamped) -> u32 { ticket.amount }"
        };
        let main_source = format!(
            "{policy}\n\
             public boundary trait Clock {{ machine tick(ticket: Ticket in Stamped) -> u32 reaches none; }}\n\
             public ClockProvider satisfies Clock {{ machine tick(ticket: Ticket in Stamped) -> u32 {{ ticket.amount }} }}\n\
             {ordinary_machine}\n\
             public machine main() crashes? Trap {{\n\
                 let reference: Ticket in Stamped = stamp(Ticket {{ amount: 8u32 }});\n\
                 let expected: u32 = Clock::tick(move reference);\n\
                 let ticket: Ticket in Stamped = stamp(Ticket {{ amount: 8u32 }});\n\
                 let result: u32 = {callee_name}(move ticket);\n\
                 transition expected == 8u32 && result == expected {{ true -> done(), false -> fail() }}\n\
                 machine done() {{}}\n\
                 machine fail() crashes? Trap {{ crash Trap; }}\n\
             }}"
        );
        assert_linux_run_or_check(
            "owned-boundary-reader",
            &clock_manifest,
            &main_source,
            (!is_allowed).then_some("not allowed to read this value in machine `ordinary`"),
        );
    }
}

#[test]
fn package_routed_provider_private_helpers_inherit_boundary_access() {
    let manifest = build_manifest::package_manifest(
        "cursor_pkg",
        "use main.omg as app;",
        "    Build::select_provider::<|app|::Fs, |app|::PosixProvider>(builder, linux_x86_64);\n\
         \x20   Build::select_provider::<|app|::Fs, |app|::WindowsProvider>(builder, windows_x86_64);",
    );
    assert_cursor_provider_helper_access_cases(&manifest, "");
}

#[test]
fn core_wait_wake_and_process_arguments_boundaries_enforce_atomic_and_slice_policies() {
    let box_policy = access_policy(
        "public domain SealBox::Protected",
        "BoxPolicy",
        "|reflect|::callable(seal_box)",
        "|access|::allow_writers(@mutable plan, |reflect|::field(SealBox::locked), []);",
    );
    let page_policy = sealed_page_policy("public ", "PagePolicy", "seal_page");
    let source_template = format!(
        "{ACCESS_IMPORTS}\
         use {{omega}}/language/core/authority/process_authority.omg as proc;\n\
         use {{omega}}/language/core/concurrency/wait_wake.omg as core_wait;\n\
         public data SealBox {{ locked: AtomicU64; open: AtomicU64; }}\n\
         {box_policy}\n\
         machine seal_box() -> SealBox in SealBox::Protected {{ mutable b: SealBox; b as +SealBox::Protected }}\n\
         public data Pool {{ box: SealBox in SealBox::Protected; slots: [AtomicU64; 2]; }}\n\
         public boundary trait Waiter {{ machine wake(word: @AtomicU64) reaches |core_wait|::WaitWake; machine spawn(pool: @Pool) reaches |core_wait|::WaitWake; }}\n\
         public WaiterProvider satisfies Waiter {{ machine wake(word: @AtomicU64) reaches |core_wait|::WaitWake {{ }} machine spawn(pool: @Pool) reaches |core_wait|::WaitWake {{ }} }}\n\
         public data Page {{ bytes: [u8; 4]; }}\n\
         {page_policy}\n\
         machine seal_page() -> Page in Page::Sealed {{ Page {{ bytes: [0, 0, 0, 0] }} as +Page::Sealed }}\n\
         public data Pages {{ fixed: Page in Page::Sealed; scratch: [u8; 4]; }}\n\
         public boundary trait Args {{ machine read(buf: @mutable [u8]) reaches |proc|::ProcessArguments; }}\n\
         public ArgsProvider satisfies Args {{ machine read(buf: @mutable [u8]) reaches |proc|::ProcessArguments {{ }} }}\n\
         machine call_wake(pool: @Pool) reaches |core_wait|::WaitWake {{ Waiter::wake(@pool.box.WAKE_FIELD); }}\n\
         machine call_spawn(pool: @Pool) reaches |core_wait|::WaitWake {{ Waiter::spawn(pool); }}\n\
         machine call_args(pages: @mutable Pages) reaches |proc|::ProcessArguments {{ Args::read(@mutable pages.ARRAY[1..3]); }}\n\
         public machine main() reaches |core_wait|::WaitWake, |proc|::ProcessArguments {{\n\
             mutable pages: Pages = Pages {{ fixed: seal_page(), scratch: [1, 2, 3, 4] }};\n\
             mutable zero_slots: [AtomicU64; 2];\n\
             let pool: Pool = Pool {{ box: seal_box(), slots: zero_slots }};\n\
             CALL\n\
         }}"
    );
    let manifest = app_manifest(
        "core_boundary_access",
        "linux_x86_64",
        "    Build::select_provider::<|app|::Waiter, |app|::WaiterProvider>(builder, linux_x86_64);\n\
         \x20   Build::select_provider::<|app|::Args, |app|::ArgsProvider>(builder, linux_x86_64);",
    );
    for (label, wake_field, array_path, call_statement, expected_refusal) in [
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
        let source = source_template
            .replace("WAKE_FIELD", wake_field)
            .replace("ARRAY", array_path)
            .replace("CALL", call_statement);
        assert_linux_check(label, &manifest, &source, expected_refusal);
    }
}

fn provider_slice_project() -> (String, String) {
    let page_policy = sealed_page_policy("public ", "Policy", "seal_page");
    let main_source = format!(
        "{ACCESS_IMPORTS}\
         data Entry [copy] {{ key: u64; }}\n\
         public data Page {{ bytes: [u8; 4]; rows: [Entry; 2]; }}\n\
         {page_policy}\n\
         machine seal_page() -> Page in Page::Sealed {{ Page {{ bytes: [0, 0, 0, 0], .. }} as + Page::Sealed }}\n\
         public data Pages {{ fixed: Page in Page::Sealed; scratch: [u8; 4]; }}\n\
         public boundary trait Fill {{ machine write(rows: @mutable [Entry], bytes: @mutable [u8]) -> bool8 reaches Fill; }}\n\
         public Writer satisfies Fill {{\n\
             machine write(rows: @mutable [Entry], bytes: @mutable [u8]) -> bool8 reaches Fill {{\n\
                 let outcome: bool8 = match rows.length > 0 && bytes.length > 0 {{ true -> {{ rows[0].key = 42; bytes[0] = 7; true }}, false -> false }};\n\
                 outcome\n\
             }}\n\
         }}\n\
         machine forward(rows: @mutable [Entry], bytes: @mutable [u8]) -> bool8 reaches Fill {{ Fill::write(rows, bytes) }}\n\
         public machine main() reaches Fill crashes? Trap {{\n\
             mutable pages: Pages = Pages {{ fixed: seal_page(), scratch: [0, 0, 0, 0] }};\n\
             mutable records: [Entry; 2];\n\
             let wrote: bool8 = forward(@mutable ROWS[..], @mutable pages.ARRAY[1..3]);\n\
             transition wrote && pages.scratch[1] == 7 && records[0].key == 42 {{ true -> {{}}, false -> {{ crash Trap; }} }}\n\
         }}"
    );
    let manifest = app_manifest(
        "checked_views",
        "windows_x86_64",
        "    Build::select_provider::<|app|::Fill, |app|::Writer>(builder, windows_x86_64);",
    );
    (main_source, manifest)
}

#[test]
fn provider_writes_check_each_borrowed_slice_at_the_callers_storage() {
    let (source_template, manifest) = provider_slice_project();
    for (label, rows_source, bytes_source, is_allowed) in [
        ("scratch-views", "records", "scratch", true),
        ("sealed-bytes", "records", "fixed.bytes", false),
        ("sealed-rows", "pages.fixed.rows", "scratch", false),
    ] {
        let source = source_template
            .replace("ROWS", rows_source)
            .replace("ARRAY", bytes_source);
        assert_win64_check(
            label,
            &manifest,
            &source,
            (!is_allowed).then_some("not allowed to write"),
        );
    }
}

#[test]
fn provider_slice_checks_the_lent_field_under_observation_rules() {
    let (base_source, manifest) = provider_slice_project();
    let source_template = base_source
        .replace("ROWS", "records")
        .replace("ARRAY[1..3]", "fixed.bytes")
        .replace(
            "machine forward(rows: @mutable [Entry], bytes: @mutable [u8])",
            "machine forward(rows: @mutable [Entry], bytes: @mutable [u8; 4])",
        )
        .replace("Fill::write(rows, bytes)", "Fill::write(rows, @mutable bytes[..])")
        .replace(
            "|access|::allow_writers(@mutable plan, schema, []);",
            "|access|::allow_writers(@mutable plan, schema, [|reflect|::callable(main)]);\n\
             |access|::observe(@mutable plan, |reflect|::field(Page::HIDDEN), |layout|::FieldAccess::Inaccessible);",
        );
    for (hidden_field, is_allowed) in [("rows", true), ("bytes", false)] {
        assert_win64_check(
            &format!("provider-hidden-{hidden_field}"),
            &manifest,
            &source_template.replace("HIDDEN", hidden_field),
            (!is_allowed).then_some("inaccessible"),
        );
    }
}

#[test]
fn selected_provider_with_host_reach_checks_the_actual_record_through_a_helper() {
    let change_manifest = select_change_manifest("windows_x86_64", "");
    let declarations = DECLARATIONS
        .replace("WRITERS", "[]")
        .replace("amount: u32", "amount: Counter");
    let source_template = r#"use {omega}/language/core/memory/unsafe.omg;
DECLARATIONS
public data Status [copy] { case Updated; case Failed; }
public data Response { success: bool8; name: [u8; 32]; }
public data Counter { value: u32; }
public boundary trait Change { machine update(counter: @mutable Counter) -> RESULT BLOCK reaches |unsafe|::ForeignCodeExecution; }
public Provider satisfies Change { machine update(counter: @mutable Counter) -> RESULT BLOCK { counter.value = 9; SUCCESS } }
machine forward(counter: @mutable Counter) -> RESULT BLOCK reaches |unsafe|::ForeignCodeExecution { BLOCK Change::update(counter) }
public machine main() BLOCK reaches |unsafe|::ForeignCodeExecution crashes? Trap {
    mutable fixed: Ticket in Stamped = stamp(Ticket { amount: Counter { value: 1 } });
    mutable scratch: Ticket = Ticket { amount: Counter { value: 0 } };
    let changed: RESULT = BLOCK forward(@mutable FIELD.amount);
    transition SUCCEEDED && scratch.amount.value == 9 { true -> {}, false -> { crash Trap; } }
}
"#;
    for (case_name, effect_clause, result_type, success_value, check_expression) in [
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
        let program_source = source_template
            .replace("RESULT", result_type)
            .replace("SUCCESS", success_value)
            .replace("SUCCEEDED", check_expression)
            .replace("DECLARATIONS", &declarations)
            .replace("BLOCK", effect_clause);
        for (target_field, is_allowed) in [("scratch", true), ("fixed", false)] {
            assert_win64_check(
                &format!("{case_name}-{target_field}"),
                &change_manifest,
                &program_source.replace("FIELD", target_field),
                (!is_allowed).then_some("not allowed to write"),
            );
        }
    }
}

#[test]
fn a_checked_provider_reads_only_permitted_bytes_while_updating_a_record() {
    let change_manifest = select_change_manifest("windows_x86_64", "");
    let declarations = DECLARATIONS
        .replace("WRITERS", "[]")
        .replace("allow_writers", "allow_readers")
        .replace("amount: u32", "amount: [u8; 2]");
    let source_template = format!(
        "use {{omega}}/language/core/memory/unsafe.omg;\n{declarations}\n\
         public data Counter {{ value: u32; }}\n\
         public data Status [copy] {{ case Updated; case Failed; }}\n\
         public boundary trait Change {{ machine update(counter: @mutable Counter, bytes: @[u8]) -> Status blocks? reaches |unsafe|::ForeignCodeExecution; }}\n\
         public Provider satisfies Change {{ machine update(counter: @mutable Counter, bytes: @[u8]) -> Status blocks? {{ let result: Status = match bytes.length == 2 && bytes[0] == 7 {{ true -> {{ counter.value = 9; Status::Updated }}, false -> Status::Failed }}; result }} }}\n\
         machine forward(counter: @mutable Counter, bytes: @[u8]) -> Status blocks? reaches |unsafe|::ForeignCodeExecution {{ blocks? Change::update(counter, bytes) }}\n\
         public machine main() blocks? reaches |unsafe|::ForeignCodeExecution crashes? Trap {{\n\
             let fixed: Ticket in Stamped = stamp(Ticket {{ amount: [7, 9] }});\n\
             let scratch: Ticket = Ticket {{ amount: [7, 9] }};\n\
             mutable counter: Counter = Counter {{ value: 0 }};\n\
             let changed: Status = blocks? forward(@mutable counter, @FIELD.amount[..]);\n\
             transition changed in Status::Updated && counter.value == 9 {{ true -> {{}}, false -> {{ crash Trap; }} }}\n\
         }}\n"
    );
    for (target_field, is_allowed) in [("scratch", true), ("fixed", false)] {
        assert_win64_check(
            &format!("provider-bytes-{target_field}"),
            &change_manifest,
            &source_template.replace("FIELD", target_field),
            (!is_allowed).then_some("not allowed to read"),
        );
    }
}

#[test]
fn checked_provider_reads_a_shared_scalar_slice_and_respects_its_lender() {
    let declarations = DECLARATIONS
        .replace("WRITERS", "[]")
        .replace("allow_writers", "allow_readers")
        .replace("amount: u32", "amount: [u32; 2]");
    let manifest = select_change_manifest(
        "windows_x86_64",
        "    Build::enable_unsafe::<|unsafe|::RawMemoryRead>(builder);\n",
    );
    let source_template = format!(
        "use {{omega}}/language/core/memory/unsafe.omg;\n{declarations}\n\
         public data Counter {{ value: u32; }}\n\
         data Input {{ base: u64; }}\n\
         public boundary trait Change {{ machine update(counter: @mutable Counter, values: @[u32]) -> bool8 reaches |unsafe|::ForeignCodeExecution; }}\n\
         public Provider satisfies Change {{ machine update(counter: @mutable Counter, values: @[u32]) -> bool8 {{ let result: bool8 = match values.length > 0 {{ true -> {{ counter.value = values[0]; true }}, false -> false }}; result }} }}\n\
         machine forward(counter: @mutable Counter, values: @[u32]) -> bool8 {{ Change::update(counter, values) }}\n\
         machine read_native(counter: @mutable Counter, input: Input) -> bool8 {{ let values: @[u32] = |unsafe|::borrow_slice_at::<u32>(input.base, 2); Change::update(counter, values) }}\n\
         machine forward_native(counter: @mutable Counter, input: Input) -> bool8 {{ let values: @[u32] = |unsafe|::borrow_slice_at::<u32>(input.base, 2); verify(counter, values) }}\n\
         machine verify(counter: @mutable Counter, values: @[u32]) -> bool8 {{ transition values.length > 0 && values[0] == 7 {{ true -> forward(counter, values), false -> false }} }}\n\
         public machine main() reaches |unsafe|::RawMemoryRead + |unsafe|::ForeignCodeExecution crashes? Trap {{\n\
             let fixed: Ticket in Stamped = stamp(Ticket {{ amount: [7, 9] }});\n\
             let scratch: Ticket = Ticket {{ amount: [7, 9] }};\n\
             mutable counter: Counter;\n\
             let changed: bool8 = CALL;\n\
             transition changed && counter.value == 7 {{ true -> {{}}, false -> {{ crash Trap; }} }}\n\
         }}\n"
    );
    for (case_name, call_expression, is_allowed) in [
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
        assert_win64_check(
            &format!("provider-scalar-slice-{case_name}"),
            &manifest,
            &source_template.replace("CALL", call_expression),
            (!is_allowed).then_some("not allowed to read"),
        );
    }
}

#[test]
fn blocking_provider_writes_follow_a_forwarded_scalar_slice() {
    let declarations = DECLARATIONS
        .replace("WRITERS", "[]")
        .replace("amount: u32", "amount: [i16; 2]");
    let source_template = format!(
        "use {{omega}}/language/core/memory/unsafe.omg;\n{declarations}\n\
         public boundary trait Change {{ machine update(samples: @mutable [i16], count: u64) -> i64 blocks? reaches |unsafe|::ForeignCodeExecution requires samples.length > 0 && count <= samples.length; }}\n\
         public Provider satisfies Change {{ machine update(samples: @mutable [i16], count: u64) -> i64 blocks? requires samples.length > 0 && count <= samples.length {{ samples[0] = 9; 1 }} }}\n\
         machine forward(samples: @mutable [i16]) -> i64 blocks? reaches |unsafe|::ForeignCodeExecution {{ transition samples.length > 0 {{ true -> blocks? Change::update(samples, samples.length), false -> 0 }} }}\n\
         public machine main() blocks? reaches |unsafe|::ForeignCodeExecution crashes? Trap {{\n\
             mutable fixed: Stub = Stub {{ ticket: stamp(Ticket {{ amount: [0, 0] }}), count: 0 }};\n\
             mutable scratch: Ticket = Ticket {{ amount: [0, 0] }};\n\
             let count: i64 = blocks? forward(@mutable FIELD.amount[1..2]);\n\
             transition count == 1 && scratch.amount[0] == 0 && scratch.amount[1] == 9 {{ true -> {{}}, false -> {{ crash Trap; }} }}\n\
         }}\n"
    );
    let manifest = select_change_manifest("linux_x86_64", "");
    for (target_field, is_allowed) in [("scratch", true), ("fixed.ticket", false)] {
        let main_source = source_template.replace("FIELD", target_field);
        let scratch_directory = project::stage(
            &format!("blocking-slice-{target_field}"),
            &[("main.omg", &main_source), ("build.omg", &manifest)],
        );
        let (succeeded, report) = project::status(&project::omega(
            scratch_directory.path(),
            &["--check", "--target", "linux_x86_64", "build.omg"],
        ));
        assert_eq!(succeeded, is_allowed, "{target_field}: {report}");
        if !is_allowed {
            assert!(
                report.contains("not allowed to write"),
                "{target_field}: {report}"
            );
        } else if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
            for subcommand in ["run", "build"] {
                let output = project::observe(scratch_directory.path(), &[subcommand, "build.omg"]);
                assert!(
                    output.status.success() && output.stdout.is_empty() && output.stderr.is_empty(),
                    "{subcommand}: {output:?}"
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
    let source_template = format!(
        "use {{omega}}/language/core/authority/presentation_authority.omg as presentation;\n{declarations}\n\
         public data Counter [copy] {{ value: u32; }}\n\
         public boundary trait Change {{ machine update(counters: @mutable [Counter]) -> bool8 reaches |presentation|::WindowManagement; }}\n\
         public Provider satisfies Change {{ machine update(counters: @mutable [Counter]) -> bool8 {{ let result: bool8 = match counters.length > 0 {{ true -> {{ counters[0].value = 9; true }}, false -> false }}; result }} }}\n\
         machine forward(counters: @mutable [Counter]) -> bool8 reaches |presentation|::WindowManagement {{ Change::update(counters) }}\n\
         public machine main() reaches |presentation|::WindowManagement crashes? Trap {{\n\
             let zero: Counter = Counter {{ value: 0 }};\n\
             mutable fixed: Ticket in Stamped = stamp(Ticket {{ amount: [zero, zero] }});\n\
             mutable scratch: Ticket = Ticket {{ amount: [zero, zero] }};\n\
             let changed: bool8 = forward(@mutable FIELD.amount[1..2]);\n\
             transition changed && scratch.amount[0].value == 0 && scratch.amount[1].value == 9 {{ true -> {{}}, false -> {{ crash Trap; }} }}\n\
         }}\n"
    );
    let manifest = app_manifest(
        "record_slice",
        "windows_x86_64",
        "    Build::select_provider::<|app|::Change, |app|::Provider>(builder, windows_x86_64);",
    );
    for (label, target_field, is_allowed) in [
        ("open-host-slice", "scratch", true),
        ("protected-host-slice", "fixed", false),
    ] {
        assert_win64_check(
            label,
            &manifest,
            &source_template.replace("FIELD", target_field),
            (!is_allowed).then_some("not allowed to write"),
        );
    }
}

#[test]
fn an_unselected_host_call_checks_its_operands_without_supplying_a_provider() {
    let declarations = DECLARATIONS
        .replace("WRITERS", "[]")
        .replace("amount: u32", "amount: [Counter; 2]");
    let source_template = format!(
        "use {{omega}}/language/core/authority/presentation_authority.omg as presentation;\n{declarations}\n\
         public data Counter [copy] {{ value: u32; }}\n\
         public boundary trait Change {{ machine update(counters: @mutable [Counter]) -> bool8 reaches |presentation|::WindowManagement; }}\n\
         machine forward(counters: @mutable [Counter]) -> bool8 reaches |presentation|::WindowManagement {{ Change::update(counters) }}\n\
         public machine edit() reaches |presentation|::WindowManagement {{\n\
             let zero: Counter = Counter {{ value: 0 }};\n\
             mutable fixed: Ticket in Stamped = stamp(Ticket {{ amount: [zero, zero] }});\n\
             mutable scratch: Ticket = Ticket {{ amount: [zero, zero] }};\n\
             _ = forward(@mutable FIELD.amount[1..2]);\n\
         }}\n\
         public machine idle() {{}}\n"
    );
    for (label, entry_machine, target_field, expected_refusal) in [
        ("unused-host", "idle", "scratch", None),
        (
            "unused-sealed",
            "idle",
            "fixed",
            Some("not allowed to write"),
        ),
        ("required-host", "edit", "scratch", Some("no provider")),
    ] {
        let manifest = build_manifest::hosted_application_manifest(
            "record_slice",
            &format!("|app|::{entry_machine}"),
            &["linux_x86_64"],
            &[],
            &[],
            &[],
            "",
        );
        assert_linux_check(
            label,
            &manifest,
            &source_template.replace("FIELD", target_field),
            expected_refusal,
        );
    }
}

#[test]
fn native_mutable_byte_view_checks_the_callers_backing() {
    // Native calls are checked only. No foreign routine is loaded or executed.
    let page_policy = sealed_page_policy("public ", "Policy", "seal_page");
    let source_template = format!(
        "{ACCESS_IMPORTS}\
         use {{omega}}/language/core/memory/unsafe.omg;\n\
         use {{omega}}/language/core/authority/native_execution_authority.omg as native_exec;\n\
         public data Page {{ bytes: [u8; 4]; }}\n\
         {page_policy}\n\
         machine seal_page() -> Page in Page::Sealed {{ Page {{ bytes: [0, 0, 0, 0] }} as + Page::Sealed }}\n\
         public data Pages {{ fixed: Page in Page::Sealed; scratch: [u8; 4]; }}\n\
         public boundary trait Native {{ machine read(stream: u64, out: @mutable [u8], length: u32) -> i32 reaches REACH; }}\n\
         machine fill(out: @mutable [u8]) reaches REACH {{ _ = Native::read(0, out, 1); }}\n\
         machine relay(pages: @mutable Pages) reaches REACH {{ fill(@mutable pages.ARRAY[1..3]); }}\n\
         public machine main() reaches Native + |native_exec|::NativeImageLoad + |unsafe|::ForeignCodeExecution {{\n\
             mutable pages: Pages = Pages {{ fixed: seal_page(), scratch: [0, 0, 0, 0] }};\n\
             relay(@mutable pages);\n\
         }}"
    );
    let manifest = format!(
        "use {{omega}}/language/core/process/external_binding.omg as native;\n\
         use {{omega}}/language/core/memory/unsafe.omg;\n{}",
        app_manifest(
            "native_views",
            "windows_x86_64",
            "    Build::enable_unsafe::<|unsafe|::ForeignCodeExecution>(builder);\n\
             \x20   Build::bind_native::<|app|::Native::read>(builder, windows_x86_64, \
             |native|::ForeignBinding::DllImport { import: |native|::DllImport::PeByName { library: \"shlwapi.dll\", export: \"IStream_Read\" } });",
        )
    );
    // Naming the foreign call's execution authority must not hide the
    // actual borrow, or let an import write through a protected sibling.
    let execution_authority = "|unsafe|::ForeignCodeExecution";
    for (label, effect_clause, field_path, is_allowed) in [
        ("native-writable-slice", "Native", "scratch", true),
        ("native-sealed-slice", "Native", "fixed.bytes", false),
        (
            "foreign-writable-slice",
            execution_authority,
            "scratch",
            true,
        ),
        (
            "foreign-sealed-slice",
            execution_authority,
            "fixed.bytes",
            false,
        ),
    ] {
        let source = source_template
            .replace("ARRAY", field_path)
            .replace("REACH", effect_clause);
        let (succeeded, report) = project::check(
            label,
            &[("main.omg", &source), ("build.omg", &manifest)],
            &["--check", "--target", "windows_x86_64", "build.omg"],
        );
        assert_eq!(succeeded, is_allowed, "{label}: {report}");
        if !is_allowed {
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
    let slot_policy = access_policy(
        "domain Slot::Guarded",
        "SlotPolicy",
        "|reflect|::callable(make_slot)",
        "|access|::RULE(@mutable plan, |reflect|::field(Slot::sealed), []);",
    );
    let source_template = format!(
        "{ACCESS_IMPORTS}\
         data Slot {{ sealed: AtomicU64; open: AtomicU64; }}\n\
         {slot_policy}\n\
         machine make_slot() -> Slot in Slot::Guarded {{ mutable slot: Slot; slot as +Slot::Guarded }}\n\
         data Pool {{ slots: [Slot in Slot::Guarded; 2]; }}\n\
         machine write_slot_field(slot: @mutable Slot in Slot::Guarded) {{ slot.WRITE_FIELD.store(1u64, Publish); }}\n\
         machine write_slot(pool: @mutable Pool, idx: u64) requires idx < 2u64 {{ let slot: @mutable Slot in Slot::Guarded = @mutable pool.slots[idx]; write_slot_field(slot); }}\n\
         machine write_loop(pool: @mutable Pool, idx: u64, rem: u64) requires idx <= 2u64, rem <= 2u64, idx + rem == 2u64 terminates by rem {{\n\
             transition rem > 0u64 {{ true -> step(pool, idx, rem), false -> done() }}\n\
             machine step(pool: @mutable Pool, idx: u64, rem: u64) requires idx < 2u64, rem <= 2u64, rem > 0u64, idx + rem == 2u64 terminates by rem {{\n\
                 write_slot(pool, idx); write_loop(pool, idx + 1u64, rem - 1u64);\n\
             }}\n\
             machine done() {{}}\n\
         }}\n\
         machine read_loop(pool: @Pool, idx: u64, rem: u64, acc: u64) -> u64 requires idx <= 2u64, rem <= 2u64, idx + rem == 2u64 terminates by rem {{\n\
             transition rem > 0u64 {{ true -> step(pool, idx, rem, acc), false -> acc }}\n\
             machine step(pool: @Pool, idx: u64, rem: u64, acc: u64) -> u64 requires idx < 2u64, rem <= 2u64, rem > 0u64, idx + rem == 2u64 terminates by rem {{\n\
                 let slot: @Slot in Slot::Guarded = @pool.slots[idx];\n\
                 read_loop(pool, idx + 1u64, rem - 1u64, acc +% slot.READ_FIELD.load(Receive))\n\
             }}\n\
         }}\n"
    );
    let main_entry = "mutable pool: Pool = Pool { slots: [make_slot(), make_slot()] };\n\
                      write_loop(@mutable pool, 0u64, 2u64);\n\
                      let _sum: u64 = read_loop(@pool, 0u64, 2u64, 0u64);";
    for (access_rule, write_field, read_field, expected_refusal) in [
        ("allow_writers", "open", "open", None),
        (
            "allow_writers",
            "sealed",
            "open",
            Some("not allowed to write"),
        ),
        (
            "allow_readers",
            "open",
            "sealed",
            Some("not allowed to read"),
        ),
    ] {
        let policy_source = source_template
            .replace("RULE", access_rule)
            .replace("WRITE_FIELD", write_field)
            .replace("READ_FIELD", read_field);
        assert_access_build(&policy_source, "", main_entry, expected_refusal);
    }
}

#[test]
fn borrowed_byte_slices_and_fixed_array_casts_enforce_domain_policies() {
    let page_policy = access_policy(
        "domain Page::Guarded",
        "PagePolicy",
        "|reflect|::callable(make_page)",
        "|access|::allow_writers(@mutable plan, |reflect|::field(Page::bytes), []);\n\
         |access|::allow_readers(@mutable plan, |reflect|::field(Page::bytes), []);",
    );
    let source = format!(
        "{ACCESS_IMPORTS}\
         use {{omega}}/language/core/authority/process_authority.omg as proc;\n\
         use {{system}}/arguments/arguments.omg as args;\n\
         data Page {{ bytes: [u8; 16]; sealed: [u8; 16]; }}\n\
         {page_policy}\n\
         machine make_page() -> Page in Page::Guarded {{ mutable page: Page; page as +Page::Guarded }}\n\
         machine copy8_chunk(src: @[u8], dst: @mutable [u8], off: u64, _page: @Page in Page::Guarded)\n\
         requires src.length >= 8u64 && off <= src.length - 8u64 && dst.length >= 8u64 && off <= dst.length - 8u64\n\
         reaches none {{\n\
             let s: @[u8; 8] = @src[off..(off + 8u64)] as @[u8; 8];\n\
             let d: @mutable [u8; 8] = @mutable dst[off..(off + 8u64)] as @mutable [u8; 8];\n\
             $d = $s;\n\
         }}\n\
         public machine main() reaches |proc|::ProcessArguments {{\n\
             let page: Page in Page::Guarded = make_page();\n\
             mutable src: [u8; 16];\n\
             mutable dst: [u8; 16];\n\
             let n: u64 = |args|::CommandLine::read_command_line_slice(@mutable src[..]);\n\
             let off: u64 = match n == 0u64 {{ true -> 0u64, false -> 0u64 }};\n\
             copy8_chunk(@src[..], @mutable dst[..], off, @page);\n\
         }}\n"
    );
    let manifest = format!(
        "use {{omega}}/build/dependency.omg;\n\
         use {{omega}}/language/core/authority/process_authority.omg as process;\n{}",
        app_manifest(
            "copy8_domain_test",
            "linux_x86_64",
            "    let system_desc: DependencyDescription = |dependency|::from_source(Source::Bundled { name: \"system\" });\n\
             \x20   let system_reach: [BoundaryServiceReference; 1] = [Build::service::<|process|::ProcessArguments>(builder)];\n\
             \x20   _ = |dependency|::add(builder, system_desc, @system_reach[..]);",
        )
    );
    assert_linux_check("copy8-domain", &manifest, &source, None);
}

#[test]
fn witness_without_closed_callers_prunes_unreachable_folded_private_helpers() {
    let manifest = build_manifest::shared_library_manifest(
        "cursor_lib",
        "use main.omg as app;",
        "    Build::select_provider::<|app|::Fs, |app|::PosixProvider>(builder, linux_x86_64);\n\
         \x20   Build::select_provider::<|app|::Fs, |app|::WindowsProvider>(builder, windows_x86_64);",
        "    Build::export_native::<|app|::ping>(builder, linux_x86_64, |native|::ForeignExport::ElfVersioned { symbol: \"ping\", version: \"\", section: \"\" });",
    );
    assert_cursor_provider_helper_access_cases(&manifest, "public machine ping() -> u64 { 0u64 }");
}

#[test]
fn runtime_indexed_reference_field_borrow_enforces_domain_policies() {
    assert_linux_writer_pair(
        "set_edge_label",
        "ping",
        "authorized",
        "unauthorized",
        "not allowed to write",
        |writer| {
            let edge_policy = access_policy(
                "domain EdgeDesc::Guarded",
                "EdgePolicy",
                "|reflect|::callable(make_edge)",
                &format!(
                    "|access|::allow_writers(@mutable plan, |reflect|::field(EdgeDesc::label_len), [|reflect|::callable({writer})]);"
                ),
            );
            format!(
                "{ACCESS_IMPORTS}\
             data EdgeDesc [copy] {{ label_len: u8; }}\n\
             {edge_policy}\n\
             machine make_edge() -> EdgeDesc in EdgeDesc::Guarded {{ EdgeDesc {{ label_len: 0u8 }} as +EdgeDesc::Guarded }}\n\
             data Envelope [copy] {{ lsp: [u8; 4]; }}\n\
             data FilterGraph {{ edges: [EdgeDesc in EdgeDesc::Guarded; 4]; envelopes: [Envelope; 4]; }}\n\
             machine make_graph() -> FilterGraph {{ let envs: [Envelope; 4]; FilterGraph {{ edges: [make_edge(), make_edge(), make_edge(), make_edge()], envelopes: envs }} }}\n\
             machine ping() -> u64 {{ 0u64 }}\n\
             machine set_edge_label(edge: @mutable EdgeDesc in EdgeDesc::Guarded) terminates? {{ edge.label_len = 1u8; }}\n\
             machine read_lsp(lsp: @[u8]) -> u8 requires lsp.length > 0u64 terminates? {{ lsp[0u64] }}\n\
             machine resolve_input_pad(graph: @mutable FilterGraph, index: u64) -> u8 requires index < 4u64 terminates? {{ set_edge_label(@mutable graph.edges[index]); read_lsp(@graph.envelopes[index].lsp[..]) }}\n\
             public machine main() terminates? {{ mutable graph: FilterGraph = make_graph(); _ = resolve_input_pad(@mutable graph, 0u64); }}\n"
            )
        },
    );

    assert_linux_writer_pair(
        "write_large",
        "ping",
        "large-array-authorized",
        "large-array-unauthorized",
        "not allowed to write",
        |writer| {
            let big_policy = access_policy(
                "domain BigGraph::Guarded",
                "BigPolicy",
                "|reflect|::callable(make_big)",
                &format!(
                    "|access|::allow_writers(@mutable plan, schema, [|reflect|::callable({writer})]);"
                ),
            );
            format!(
                "{ACCESS_IMPORTS}\
             data EdgeDesc [copy] {{ label_len: u8; }}\n\
             data BigGraph {{ edges: [EdgeDesc; 4097]; }}\n\
             {big_policy}\n\
             machine make_big() -> BigGraph in BigGraph::Guarded {{ mutable big: BigGraph; big as +BigGraph::Guarded }}\n\
             machine ping() -> u64 {{ 0u64 }}\n\
             machine write_large(edge: @mutable EdgeDesc) terminates? {{ edge.label_len = 1u8; }}\n\
             machine resolve_large(graph: @mutable BigGraph in BigGraph::Guarded, index: u64) requires index < 4097u64 terminates? {{ write_large(@mutable graph.edges[index]); }}\n\
             public machine main() terminates? {{ mutable graph: BigGraph in BigGraph::Guarded = make_big(); resolve_large(@mutable graph, 0u64); }}\n"
            )
        },
    );
}

#[test]
fn representation_view_window_over_governed_bytes_enforces_writers() {
    assert_linux_writer_pair(
        "main",
        "ping",
        "allowed",
        "denied",
        "not allowed to read",
        |reader| {
            let page_policy = access_policy(
                "domain Page::Guarded",
                "PagePolicy",
                "|reflect|::callable(make_page)",
                &format!(
                    "|access|::allow_readers(@mutable plan, |reflect|::field(Page::v), [|reflect|::callable({reader})]);\n\
                 |access|::allow_writers(@mutable plan, |reflect|::field(Page::v), [|reflect|::callable(main)]);"
                ),
            );
            format!(
                "{ACCESS_IMPORTS}\
             data Page [copy] {{ v: u8; }}\n\
             {page_policy}\n\
             machine make_page() -> Page in Page::Guarded {{ Page {{ v: 0u8 }} as +Page::Guarded }}\n\
             machine ping() -> u64 {{ 0u64 }}\n\
             machine step_pi16(pa: @mutable [u8], pos: u64) -> u8 requires pos <= 16u64 && pa.length >= 32u64 terminates? {{\n\
                 let view: @mutable [u8; 16] = @mutable pa[pos..(pos + 16u64)] as @mutable [u8; 16];\n\
                 view[0u64] = 1u8; view[0u64]\n\
             }}\n\
             public machine main() terminates? {{ let page: Page in Page::Guarded = make_page(); let _v: u8 = page.v; mutable bytes: [u8; 32]; _ = step_pi16(@mutable bytes[..], 4u64); }}\n"
            )
        },
    );
}

#[test]
fn recursive_slice_window_and_empty_array_actuals_enforce_domain_policies() {
    assert_linux_writer_pair(
        "lpc_helper",
        "ping",
        "allowed",
        "denied",
        "not allowed to write",
        |writer| {
            let item_policy = access_policy(
                "domain Item::Guarded",
                "OutPolicy",
                "|reflect|::callable(make_out)",
                &format!(
                    "|access|::allow_writers(@mutable plan, schema, [|reflect|::callable({writer})]);"
                ),
            );
            format!(
                "{ACCESS_IMPORTS}\
             data Item [copy] {{ v: i64; }}\n\
             {item_policy}\n\
             machine make_out() -> Item in Item::Guarded {{ Item {{ v: 0i64 }} as +Item::Guarded }}\n\
             machine ping() -> u64 {{ 0u64 }}\n\
             machine lpc_helper(work: @mutable [i64], out: @mutable [Item in Item::Guarded]) {{\n\
                 let _f: f64 = 1.0f64 + 2.0f64; let _n: u64 = work.length;\n\
                 match out.length > 0u64 {{ true -> {{ out[0u64].v = 1i64; }}, false -> {{}} }};\n\
             }}\n\
             machine blocks(pcm: @[u8], out: @mutable [Item in Item::Guarded], count: u64) terminates by count {{\n\
                 transition count > 0u64 && pcm.length >= 4u64 {{ true -> emit_block(@pcm[..], out, count), false -> {{}} }}\n\
             }}\n\
             machine emit_block(pcm: @[u8], out: @mutable [Item in Item::Guarded], count: u64) requires count > 0u64 && pcm.length >= 4u64 terminates by count {{\n\
                 mutable empty: [i64; 0]; lpc_helper(@mutable empty[..], out); blocks(@pcm[2u64..], out, count - 1u64)\n\
             }}\n\
             public machine main() terminates? {{ let pcm: [u8; 16]; mutable out: [Item in Item::Guarded; 4] = [make_out(), make_out(), make_out(), make_out()]; blocks(@pcm[..], @mutable out[..], 2u64); }}\n"
            )
        },
    );
}

#[test]
fn inactive_sum_case_reference_field_still_enforces_active_arm_domain_policy() {
    assert_linux_writer_pair(
        "write_narrow",
        "ping",
        "allowed",
        "denied",
        "not allowed to write",
        |writer| {
            let samples_policy = access_policy(
                "domain Samples::Guarded",
                "SamplesPolicy",
                "|reflect|::callable(make_samples)",
                &format!(
                    "|access|::allow_writers(@mutable plan, schema, [|reflect|::callable({writer})]);"
                ),
            );
            format!(
                "{ACCESS_IMPORTS}\
             data Samples {{ items: [i16; 4]; }}\n\
             {samples_policy}\n\
             machine make_samples() -> Samples in Samples::Guarded {{ mutable s: Samples; s as +Samples::Guarded }}\n\
             data SampleWrap {{ buf: Samples in Samples::Guarded; }}\n\
             data Samples24 {{ bytes: [u8; 4]; }}\n\
             machine ping() -> u64 {{ 0u64 }}\n\
             data Output<'buffer> {{ case Narrow(samples: @'buffer mutable SampleWrap); case Packed24(samples: @'buffer mutable Samples24); }}\n\
             machine write_narrow(wrap: @mutable SampleWrap) terminates? {{ wrap.buf.items[0u64] = 0i16; }}\n\
             machine write_packed(wrap: @mutable Samples24) terminates? {{ wrap.bytes[0u64] = 0u8; }}\n\
             machine clear_samples<'buffer>(dst: @mutable Output<'buffer>) terminates? {{ transition dst {{ Output::Narrow {{ samples }} -> write_narrow(samples), Output::Packed24 {{ samples }} -> write_packed(samples) }} }}\n\
             public machine main() terminates? {{ mutable wrap: SampleWrap = SampleWrap {{ buf: make_samples() }}; mutable out: Output = Output::Narrow {{ samples: @mutable wrap }}; clear_samples(@mutable out); }}\n"
            )
        },
    );
}

#[test]
fn struct_stored_view_fields_with_windows_enforce_backing_domain_policies() {
    let page_policy = access_policy(
        "domain Page::Guarded",
        "PagePolicy",
        "|reflect|::callable(make_page)",
        "|access|::allow_readers(@mutable plan, |reflect|::field(Page::v), [|reflect|::callable(main)]);",
    );
    assert_linux_writer_pair(
        "write_item",
        "ping",
        "allowed",
        "denied",
        "not allowed to write",
        |writer| {
            let out_policy = access_policy(
                "domain OutItem::Guarded",
                "OutPolicy",
                "|reflect|::callable(make_item)",
                &format!(
                    "|access|::allow_writers(@mutable plan, schema, [|reflect|::callable({writer})]);"
                ),
            );
            format!(
                "{ACCESS_IMPORTS}\
             data Page [copy] {{ v: u8; }}\n\
             {page_policy}\n\
             machine make_page() -> Page in Page::Guarded {{ Page {{ v: 0u8 }} as +Page::Guarded }}\n\
             data OutItem [copy] {{ v: u8; }}\n\
             {out_policy}\n\
             machine make_item() -> OutItem in OutItem::Guarded {{ OutItem {{ v: 0u8 }} as +OutItem::Guarded }}\n\
             machine ping() -> u64 {{ 0u64 }}\n\
             data Job<'m, 'p, 'o, 'g> {{ masks: @'m [u8]; map: @'p [u32]; out: @'o mutable [u8]; items: @'g mutable [OutItem in OutItem::Guarded]; }}\n\
             machine read_u8(src: @[u8]) -> u8 requires src.length > 0u64 {{ src[0u64] }}\n\
             machine read_u32(src: @[u32]) -> u32 requires src.length > 0u64 {{ src[0u64] }}\n\
             machine write_u8(dst: @mutable [u8], value: u8) requires dst.length > 0u64 {{ dst[0u64] = value; }}\n\
             machine write_item(dst: @mutable [OutItem in OutItem::Guarded], value: u8) requires dst.length > 0u64 {{ dst[0u64].v = value; }}\n\
             machine draw_glyph<'m, 'p, 'o, 'g>(job: @mutable Job<'m, 'p, 'o, 'g>) {{\n\
                 let mask_byte: u8 = match job.masks.length > 0u64 {{ true -> read_u8(@job.masks[..]), false -> 0u8 }};\n\
                 let _mapped: u32 = match job.map.length > 0u64 {{ true -> read_u32(@job.map[..]), false -> 0u32 }};\n\
                 match job.out.length > 0u64 {{ true -> write_u8(@mutable job.out[..], mask_byte), false -> {{}} }};\n\
                 match job.items.length > 0u64 {{ true -> write_item(@mutable job.items[..], mask_byte), false -> {{}} }};\n\
             }}\n\
             machine step<'m, 'p, 'o, 'g>(job: @mutable Job<'m, 'p, 'o, 'g>, remaining: u64) terminates by remaining {{\n\
                 transition remaining > 0u64 {{ true -> step_advance(job, remaining), false -> {{}} }}\n\
                 machine step_advance(job: @mutable Job<'m, 'p, 'o, 'g>, remaining: u64) terminates by remaining requires remaining > 0u64 {{ draw_glyph(job); step(job, remaining - 1u64) }}\n\
             }}\n\
             public machine main() terminates? {{\n\
                 let page: Page in Page::Guarded = make_page(); let _v: u8 = page.v;\n\
                 let masks: [u8; 4]; let map: [u32; 4]; mutable out: [u8; 4];\n\
                 mutable items: [OutItem in OutItem::Guarded; 2] = [make_item(), make_item()];\n\
                 mutable job: Job = Job {{ masks: @masks[..], map: @map[..], out: @mutable out[..], items: @mutable items[..] }};\n\
                 step(@mutable job, 1u64);\n\
             }}\n"
            )
        },
    );
}

#[test]
fn declaration_only_package_retains_inactive_target_native_call_checks() {
    // A declaration-only package retains every target's concrete provider
    // conformance bodies. Inactive-target native calls must keep their ABI and
    // supply evidence so ungoverned shared/mutable byte-slice wrappers pass
    // while writer-sealed backings still fail closed.
    let page_policy = sealed_page_policy("public ", "PagePolicy", "seal_page");
    let source_template = format!(
        "{ACCESS_IMPORTS}\
         public data Page {{ bytes: [u8; 4]; }}\n\
         {page_policy}\n\
         machine seal_page() -> Page in Page::Sealed {{ Page {{ bytes: [0, 0, 0, 0] }} as + Page::Sealed }}\n\
         public data Pages {{ fixed: Page in Page::Sealed; scratch: [u8; 4]; }}\n\
         public data SharedBytesArg<'bytes> [copy] {{ bytes: @'bytes [u8]; }}\n\
         public data MutableBytesArg<'bytes> {{ bytes: @'bytes mutable [u8]; }}\n\
         public boundary trait NativeIo {{}}\n\
         public boundary trait CallHost {{\n\
             machine call_bytes_mut_bytes(input: @[u8], output: @mutable [u8], extra: u64) -> u64 reaches NativeIo;\n\
         }}\n\
         boundary trait LinuxCalls {{\n\
             machine call_bytes_mut_bytes<'input, 'output>(input: @SharedBytesArg<'input>, output: @mutable MutableBytesArg<'output>, extra: u64) -> u64 reaches NativeIo;\n\
         }}\n\
         boundary trait WindowsArm64Calls {{\n\
             machine call_bytes_mut_bytes<'input, 'output>(input: @SharedBytesArg<'input>, output: @mutable MutableBytesArg<'output>, extra: u64) -> u64 reaches NativeIo;\n\
         }}\n\
         public LinuxHost satisfies CallHost {{\n\
             machine call_bytes_mut_bytes(input: @[u8], output: @mutable [u8], extra: u64) -> u64 reaches NativeIo {{\n\
                 let input_view: SharedBytesArg = SharedBytesArg {{ bytes: input }};\n\
                 mutable output_view: MutableBytesArg = MutableBytesArg {{ bytes: output }};\n\
                 LinuxCalls::call_bytes_mut_bytes(@input_view, @mutable output_view, extra)\n\
             }}\n\
         }}\n\
         public WindowsArm64Host satisfies CallHost {{\n\
             machine call_bytes_mut_bytes(input: @[u8], output: @mutable [u8], extra: u64) -> u64 reaches NativeIo {{\n\
                 let input_view: SharedBytesArg = SharedBytesArg {{ bytes: input }};\n\
                 mutable output_view: MutableBytesArg = MutableBytesArg {{ bytes: output }};\n\
                 WindowsArm64Calls::call_bytes_mut_bytes(@input_view, @mutable output_view, extra)\n\
             }}\n\
         }}\n\
         public machine exercise_inactive(input: @[u8], pages: @mutable Pages) -> u64 reaches NativeIo {{\n\
             WindowsArm64Host::call_bytes_mut_bytes(input, @mutable pages.ARRAY[..], 0u64)\n\
         }}\n"
    );
    let manifest = "\
use main.omg as app;\n\
use {omega}/language/core/process/external_binding.omg as native;\n\
machine build(builder: @mutable BuildPlan) {\n\
    builder.product = BuildProduct::Package { name: \"inactive_native_calls\" };\n\
    Build::select_provider::<|app|::CallHost, |app|::LinuxHost>(builder, linux_x86_64);\n\
    Build::select_provider::<|app|::CallHost, |app|::WindowsArm64Host>(builder, windows_arm64);\n\
    Build::bind_native::<|app|::LinuxCalls::call_bytes_mut_bytes>(builder, linux_x86_64, |native|::ForeignBinding::DllImport { import: |native|::DllImport::ElfVersioned { object: \"libc.so.6\", symbol: \"omega_linux_call\", version: \"\" } });\n\
    Build::bind_native::<|app|::WindowsArm64Calls::call_bytes_mut_bytes>(builder, windows_arm64, |native|::ForeignBinding::DllImport { import: |native|::DllImport::PeByName { library: \"kernel32.dll\", export: \"omega_win_arm64_call\" } });\n\
}\n";
    for (label, field_path, expect_ok) in [
        ("inactive-writable-slice", "scratch", true),
        ("inactive-sealed-slice", "fixed.bytes", false),
    ] {
        let source = source_template.replace("ARRAY", field_path);
        let (succeeded, report) = project::check(
            label,
            &[("main.omg", &source), ("build.omg", manifest)],
            &["--check", "--target", "linux_x86_64", "build.omg"],
        );
        assert_eq!(succeeded, expect_ok, "{label}: {report}");
        if !expect_ok {
            assert!(
                report.contains("not allowed to write")
                    || report.contains("memory accesses are unresolved"),
                "{label}: {report}"
            );
        }
    }
}
