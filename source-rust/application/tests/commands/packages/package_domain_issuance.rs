// We verify that package audit reports each reviewed domain's effective issuance
// and uses, flags unrestricted boundary issuance as an advisory finding, and
// highlights restricted-to-unrestricted regressions.
use super::{assert_audit_with_code, package_manifest, project};

use std::fs;

fn domain_block<'a>(report: &'a str, domain_path: &str) -> &'a str {
    let prefix = format!(r#"  domain "tickets"::"declaration({domain_path},"#);
    let (_, rest) = report
        .split_once(&prefix)
        .unwrap_or_else(|| panic!("missing `{prefix}` in:\n{report}"));
    rest.split("\n  domain ")
        .next()
        .unwrap()
        .split("\n  callables ")
        .next()
        .unwrap()
        .split("\n  constant ")
        .next()
        .unwrap()
}

#[test]
fn review_lists_domain_issuance_and_uses_including_reaches_none_parameter_only() {
    let scratch_directory = project::stage(
        "review-domain-uses-and-issuance",
        &[
            (
                "build.omg",
                r#"use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "tickets" };
    Build::select_provider::<|app|::Gate, |app|::LocalGate>(builder, linux_x86_64);
}"#,
            ),
            (
                "main.omg",
                r#"use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/types/reflect.omg as reflect;

public data Ticket [copy] { number: u64; }
public domain Ticket::ParamOnly access |layout|::IssuedBy<|reflect|::callable(mint_param)>;
public domain Ticket::Stamped access |layout|::IssuedBy<|reflect|::callable(mint_stamped)>;
public domain Ticket::Stamped::Active requires self.number > 0;
public domain Ticket::Aliased = Ticket::Stamped::Active;
public domain u64::Positive requires self > 0;

public data Envelope {
    ticket: Ticket in Ticket::Stamped;
}

public boundary trait Gate {
    machine check_positive(n: u64 in Positive) -> u64 reaches none;
    machine check_stamped(t: Ticket in Stamped) -> u64 reaches none;
}

public LocalGate satisfies Gate {
    machine check_positive(n: u64 in Positive) -> u64 { n as -Positive }
    machine check_stamped(t: Ticket in Stamped) -> u64 { t.number }
}

machine mint_param() -> Ticket in ParamOnly { (Ticket { number: 1 }) as +ParamOnly }
machine mint_stamped() -> Ticket in Stamped { (Ticket { number: 2 }) as +Stamped }

public machine accept_param_only(t: Ticket in ParamOnly) -> u64 reaches none {
    t.number
}

public machine produce_stamped() -> Ticket in Stamped reaches none {
    mint_stamped()
}

public machine accept_aliased(t: Ticket in Ticket::Aliased) -> u64 reaches none {
    t.number
}

public machine require_positive(n: u64) -> u64
requires n in u64::Positive
reaches none {
    n
}
"#,
            ),
        ],
    );

    let report = assert_audit_with_code(scratch_directory.path(), "linux_x86_64", &[], 0);

    // 1. Domain used ONLY in a parameter type of a `reaches none` machine appears
    //    with its restricted issuance and its parameter use.
    let parameter_only = domain_block(&report, "path(main.omg::Ticket::ParamOnly)");
    assert!(
        parameter_only.contains("restricted issuance")
            && parameter_only.contains(r#"machine "tickets"::"main.omg::mint_param""#)
            && parameter_only
                .contains(r#"used in parameter of "tickets"::"main.omg::accept_param_only""#)
            && !parameter_only.contains("finding: unrestricted issuance"),
        "{parameter_only}"
    );

    // 2. Stamped domain lists parameter (boundary), result, and field uses, and
    //    is NOT flagged as unrestricted at the boundary interface.
    let stamped = domain_block(&report, "path(main.omg::Ticket::Stamped)");
    assert!(
        stamped.contains("restricted issuance")
            && stamped.contains(r#"used in field of "tickets"::"main.omg::Envelope""#)
            && stamped.contains(r#"used in result of "tickets"::"main.omg::produce_stamped""#)
            && stamped.contains(r#"used in parameter of "tickets"::"main.omg::Gate::check_stamped" [boundary/service]"#)
            && !stamped.contains("finding: unrestricted issuance"),
        "{stamped}"
    );

    // 3. Alias expands inherited restriction, and its expanded child domain
    //    records the parameter use from `accept_aliased`.
    let aliased = domain_block(&report, "path(main.omg::Ticket::Aliased)");
    assert!(
        aliased.contains("restricted issuance")
            && aliased
                .contains(r#"requires "tickets"::"declaration(path(main.omg::Ticket::Stamped),"#),
        "{aliased}"
    );
    let active = domain_block(&report, "path(main.omg::Ticket::Stamped::Active)");
    assert!(
        active.contains("restricted issuance")
            && active
                .contains(r#"requires "tickets"::"declaration(path(main.omg::Ticket::Stamped),"#)
            && active.contains(r#"used in parameter of "tickets"::"main.omg::accept_aliased""#),
        "{active}"
    );

    // 4. Predicate-proved unrestricted domain on a boundary/service call is
    //    highlighted as an advisory finding, NOT an error (exit code was 0),
    //    and lists both its boundary parameter use and its predicate use.
    let positive = domain_block(&report, "path(main.omg::u64::Positive)");
    assert!(
        positive.contains("unrestricted issuance")
            && positive.contains(r#"used in parameter of "tickets"::"main.omg::Gate::check_positive" [boundary/service]"#)
            && positive.contains(r#"used in predicate of "tickets"::"main.omg::require_positive""#)
            && positive.contains("finding: unrestricted issuance at boundary or service interface"),
        "{positive}"
    );
}

#[test]
fn review_highlights_restricted_to_unrestricted_domain_issuance_change() {
    let restricted_issuance_source = r#"use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/types/reflect.omg as reflect;

public data Ticket [copy] { number: u64; }
public domain Ticket::Stamped access |layout|::IssuedBy<|reflect|::callable(stamp)>;
public domain Ticket::Stamped::Active requires self.number > 0;
public domain Ticket::Alias = Ticket::Stamped;

machine stamp() -> Ticket in Stamped { (Ticket { number: 7 }) as +Stamped }
public machine read_ticket(t: Ticket in Stamped) -> u64 reaches none { t.number }
"#;
    let scratch_directory = project::stage(
        "review-domain-issuance-regression",
        &[
            ("build.omg", &package_manifest("tickets")),
            ("main.omg", restricted_issuance_source),
        ],
    );

    // Lock v1 with restricted issuance.
    let (accepted, diagnostic) = project::status(&project::omega(
        scratch_directory.path(),
        &[
            "packages",
            "update",
            "--offline",
            "--target",
            "linux_x86_64",
        ],
    ));
    assert!(accepted, "locking v1 failed: {diagnostic}");
    let lock_text = fs::read_to_string(scratch_directory.path().join("omega.lock")).unwrap();
    assert!(lock_text.contains("row domain_issuance"), "{lock_text}");

    // Change v2 so Ticket::Stamped becomes unrestricted (and so do its child and alias).
    let unrestricted_issuance_source = r#"use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/memory/access.omg as access;
use {omega}/language/core/types/reflect.omg as reflect;

public data Ticket [copy] { number: u64; }
public domain Ticket::Stamped access OpenAccess;
public domain Ticket::Stamped::Active requires self.number > 0;
public domain Ticket::Alias = Ticket::Stamped;

OpenAccess satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan
    reaches none {
        |access|::new_plan(@schema, |layout|::Issuance::Unrestricted)
    }
}

machine stamp() -> Ticket in Stamped { (Ticket { number: 7 }) as +Stamped }
public machine read_ticket(t: Ticket in Stamped) -> u64 reaches none { t.number }
"#;
    fs::write(
        scratch_directory.path().join("main.omg"),
        unrestricted_issuance_source,
    )
    .unwrap();

    let report = assert_audit_with_code(scratch_directory.path(), "linux_x86_64", &[], 0);
    assert!(report.contains("audit-recommended true"), "{report}");

    for domain_path in [
        "path(main.omg::Ticket::Stamped)",
        "path(main.omg::Ticket::Stamped::Active)",
        "path(main.omg::Ticket::Alias)",
    ] {
        let block = domain_block(&report, domain_path);
        assert!(
            block.contains("unrestricted issuance")
                && block.contains("finding: issuance changed from restricted to unrestricted"),
            "expected restricted-to-unrestricted highlight for {domain_path}:\n{block}"
        );
    }
}
