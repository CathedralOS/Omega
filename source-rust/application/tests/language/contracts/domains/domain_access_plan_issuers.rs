//! `domain Ticket::Stamped access StampAccess;` leaves who may write
//! `ticket as +Stamped` to the plan `StampAccess::plan` returns
//! (`wiki/spec/language/domains.md`, "Domain-owned read and write
//! authority"). The Build runs that plan for the demanded domain, and the
//! lowered-form checker reads its routes: the machine the plan lists may cast,
//! and the twin whose plan lists another machine is refused for that.

#[path = "../../../support/project.rs"]
mod project;
#[path = "../../../support/mod.rs"]
mod support;

mod routed_domain_writes;

fn invoke(route: &[&str], directory: &std::path::Path, arguments: &[&str]) -> (bool, String) {
    let output = project::observe(directory, &[route, arguments].concat());
    let report = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    );
    (output.status.success(), report)
}

#[test]
fn the_machine_a_domain_plan_lists_may_issue_it() {
    for command in ["run", "build"] {
        let (succeeded, report) = invoke(
            &[command],
            &support::repository_root()
                .join("source-rust/application/tests/fixtures/domains/run/access_plan_issuer"),
            &["main.omg"],
        );
        assert!(succeeded, "{report}");
    }
}

#[test]
fn a_machine_the_domain_plan_does_not_list_is_refused() {
    let (succeeded, report) = invoke(
        &["--check"],
        &support::repository_root()
            .join("source-rust/application/tests/fixtures/domains/fail/access_plan_other_issuer"),
        &["main.omg"],
    );
    assert!(!succeeded, "{report}");
    let source = include_str!("../../../fixtures/domains/fail/access_plan_other_issuer/main.omg");
    assert_denied_cast(&report, source, "Ticket::Stamped");
}

#[test]
fn an_unrestricted_policy_checks_its_predicates_on_an_unissued_value() {
    let family = support::repository_root().join("samples/spec/language/domain_membership_test");
    let arguments = [
        "--build-input",
        "build.omg",
        "--build-input",
        "main.omg",
        "build.omg",
    ];
    for command in ["run", "build"] {
        let (succeeded, report) = invoke(&[command], &family.join("local"), &arguments);
        assert!(succeeded, "{report}");
    }
    let (succeeded, report) = invoke(&["--check"], &family.join("invalid_local"), &arguments);
    assert!(!succeeded, "{report}");
    assert!(
        report.contains("requires retained authorized provenance"),
        "{report}"
    );
}

fn assert_denied_cast(report: &str, source: &str, domain: &str) {
    let (prefix, _) = source.rsplit_once("+Stamped").unwrap();
    let line = prefix.bytes().filter(|byte| *byte == b'\n').count() + 1;
    let column = prefix.rsplit('\n').next().unwrap().chars().count() + 1;
    assert!(
        report.contains(&format!("main.omg:{line}:{column}")),
        "{report}"
    );
    assert!(
        report.contains(&format!("this cast adds `{domain}` in a machine that is not one of the domain's establishment routes"))
        && report.contains("in machine `stamp`"),
        "{report}"
    );
    assert!(!report.contains("defect of the checker"), "{report}");
}

#[test]
fn scalar_casts_name_the_denied_issuer_and_its_cast() {
    let source = r#"use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/memory/access.omg as plans;
use {omega}/language/core/types/reflect.omg as reflection;
domain i64::Stamped requires self != -1 access StampAccess;
StampAccess satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflection|::TypeSchema) -> |layout|::AccessPlan {
        |plans|::new_plan(@schema, |layout|::Issuance::Only { routes: [|reflection|::callable(stamp)] })
    }
}
machine stamp() -> i64 in Stamped { 1i64 as +Stamped }
machine unrelated() -> i64 { 1i64 }
machine main() crashes? Trap {
    let result: i64 in Stamped = stamp();
    transition (result as -Stamped) == 1i64 { true -> done(), _ -> wrong() }
    machine done() {}
    machine wrong() crashes? Trap { crash Trap; }
}
"#;
    let project = project::stage(
        "scalar-domain-issuers",
        &[(
            "build.omg",
            include_str!("../../../fixtures/domains/run/access_plan_issuer/build.omg"),
        )],
    );
    for (route, allowed) in [
        ("|reflection|::callable(stamp)", true),
        ("|reflection|::callable(unrelated)", false),
        ("", false),
    ] {
        let program = source.replace("|reflection|::callable(stamp)", route);
        std::fs::write(project.path().join("main.omg"), &program).unwrap();
        for command in ["run", "build"] {
            let (succeeded, report) = invoke(
                &[command],
                project.path(),
                &[
                    "--build-input",
                    "main.omg",
                    "--build-input",
                    "build.omg",
                    "build.omg",
                ],
            );
            assert_eq!(succeeded, allowed, "{report}");
            if !allowed {
                assert_denied_cast(&report, &program, "i64::Stamped");
            }
        }
    }
}

/// A dependency's Build may select a provider whose member is the only code
/// that names a governed domain, as system's Windows filesystem adapters do with
/// their handle domains. The Product request never names that member, but
/// lowering reads it, so the Build must still run the domain's plan: the
/// member may then remove `Stamped` and the program runs. The twin's plan
/// keeps a reader rule, which a removal cannot carry, so it stays refused.
#[test]
fn a_domain_only_a_selected_dependency_provider_uses_has_its_plan_run() {
    let targets = [
        "linux_x86_64",
        "linux_arm64",
        "macos_arm64",
        "windows_x86_64",
    ];
    let mut kit_build = String::from(
        "use main/stamps.omg;\nmachine build(builder: @mutable BuildPlan) {\n    builder.product = BuildProduct::Package { name: \"stamp_kit\" };\n",
    );
    let mut consumer_build = String::from(
        r#"use main.omg as app;
use {omega}/build/dependency.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "stamp_consumer" };
    let kit: DependencyRegistration = Build::dependency(builder, |dependency|::from_source(Source::Path { location: "kit" }));
"#,
    );
    for target in targets {
        kit_build.push_str(&format!(
            "    Build::select_provider::<|stamps|::Probe, |stamps|::StampedProbe>(builder, {target});\n"
        ));
        consumer_build.push_str(&format!(
            "    Build::bind(builder, {target}::ProgramEntry, |app|::main);\n"
        ));
    }
    kit_build.push_str("}\n");
    consumer_build.push_str("}\n");
    let project = project::stage(
        "provider-domain-plans",
        &[
            ("kit/build.omg", &kit_build),
            ("kit/main.omg", "use main/stamps.omg;\n"),
            ("build.omg", &consumer_build),
            (
                "main.omg",
                r#"use {stamp_kit}/main/stamps.omg as stamp_kit;
machine main() crashes? Trap {
    let value: i64 = |stamp_kit|::Probe::probe();
    transition value == 4i64 { true -> done(), _ -> wrong() }
    machine done() {}
    machine wrong() crashes? Trap { crash Trap; }
}
"#,
            ),
        ],
    );
    let issued = "|plans|::new_plan(@schema, |layout|::Issuance::Only { routes: [|reflection|::callable(stamp)] })";
    let source = r#"use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/memory/access.omg as plans;
use {omega}/language/core/types/reflect.omg as reflection;
public boundary trait Probe {
    machine probe() -> i64 reaches none;
}
domain i64::Stamped requires self != -1 access StampAccess;
StampAccess satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflection|::TypeSchema) -> |layout|::AccessPlan {
        PLAN
    }
}
machine stamp() -> i64 in Stamped { 4i64 as +Stamped }
public StampedProbe satisfies Probe {
    machine probe() -> i64 {
        let stamped: i64 in Stamped = stamp();
        stamped as -Stamped
    }
}
"#;
    let read_restricted = format!(
        "mutable plan: |layout|::AccessPlan = {issued};\n        |plans|::allow_readers(@mutable plan, |layout|::AccessRegion::Subject {{ schema: schema }}, [|reflection|::callable(stamp)]);\n        plan"
    );
    for (plan, runs) in [(issued.to_owned(), true), (read_restricted, false)] {
        let program = source.replace("PLAN", &plan);
        project::write(project.path(), &[("kit/main/stamps.omg", &program)]);
        if runs {
            for command in ["run", "build"] {
                let (succeeded, report) = invoke(&[command], project.path(), &["build.omg"]);
                assert!(succeeded, "{report}");
            }
        } else {
            let (succeeded, report) = invoke(&["--check"], project.path(), &["build.omg"]);
            assert!(!succeeded, "{report}");
            // The checker names the member and cast whose body holds the removal.
            let (prefix, _) = program.split_once("stamped as -Stamped").unwrap();
            let line = prefix.lines().count();
            assert!(
                report.contains("removal of a domain governed by an access policy")
                    && report.contains("the body of `main::StampedProbe::probe`")
                    && report.contains(&format!("stamps.omg:{line}:20")),
                "{report}"
            );
        }
    }
}

#[test]
fn omitted_issuance_argument_rejects_and_omitted_or_zeroed_plan_admits_nobody() {
    let build = include_str!("../../../fixtures/domains/run/access_plan_issuer/build.omg");
    let project = project::stage(
        "required-issuance-omitted-and-zeroed",
        &[("build.omg", build)],
    );
    let arguments = [
        "--build-input",
        "main.omg",
        "--build-input",
        "build.omg",
        "build.omg",
    ];
    let header = r#"use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/memory/access.omg as plans;
use {omega}/language/core/types/reflect.omg as reflection;
data Ticket { number: u64; }
domain Ticket::Stamped access StampAccess;
StampAccess satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflection|::TypeSchema) -> |layout|::AccessPlan {
        PLAN_BODY
    }
}
machine forward(ticket: Ticket in Stamped) -> Ticket in Stamped { ticket }
machine read_it(ticket: @Ticket in Stamped) -> u64 { ticket.number }
"#;

    // 1. Building a plan without the issuance argument does not compile.
    let missing_arg = format!(
        "{}\nmachine main() {{}}\n",
        header.replace("PLAN_BODY", "|plans|::new_plan(@schema)")
    );
    std::fs::write(project.path().join("main.omg"), &missing_arg).unwrap();
    let (succeeded, report) = invoke(&["--check"], project.path(), &arguments);
    assert!(!succeeded, "missing issuance argument must fail: {report}");

    // 2. Record literal omitting `issuance` (`..`) and zero-initialized
    // `mutable plan: AccessPlan;` followed by reader rules both admit no issuer,
    // while existing qualified values still forward through a call.
    let record_literal = "|layout|::AccessPlan { schema: schema, .. }";
    let zeroed_with_readers = r#"mutable plan: |layout|::AccessPlan;
        plan.schema = schema;
        |plans|::allow_readers(@mutable plan, |reflection|::field(Ticket::number), [|reflection|::callable(read_it)]);
        plan"#;
    let empty_only = "|plans|::new_plan(@schema, |layout|::Issuance::Only { routes: [] })";

    for (label, body) in [
        ("record-literal-omitting-issuance", record_literal),
        ("zeroed-plan-with-reader-rules", zeroed_with_readers),
        ("empty-only-issuance", empty_only),
    ] {
        // Forwarding an existing qualified value compiles and runs cleanly.
        let forwarding_only = format!(
            "{}\nmachine main() {{}}\n",
            header.replace("PLAN_BODY", body)
        );
        std::fs::write(project.path().join("main.omg"), &forwarding_only).unwrap();
        let (succeeded, report) = invoke(&["--check"], project.path(), &arguments);
        assert!(succeeded, "{label}: forwarding must compile: {report}");

        // Trying to cast `as +Stamped` anywhere is refused.
        let minting = format!(
            "{}\nmachine stamp() -> Ticket in Stamped {{ (Ticket {{ number: 7u64 }}) as +Stamped }}\nmachine main() {{ let _t: Ticket in Stamped = forward(stamp()); }}\n",
            header.replace("PLAN_BODY", body)
        );
        std::fs::write(project.path().join("main.omg"), &minting).unwrap();
        let (succeeded, report) = invoke(&["--check"], project.path(), &arguments);
        assert!(!succeeded, "{label}: minting must be rejected: {report}");
        assert_denied_cast(&report, &minting, "Ticket::Stamped");
    }
}

#[test]
fn child_domain_of_restricted_parent_stays_restricted_under_unrestricted_child_policy() {
    let build = include_str!("../../../fixtures/domains/run/access_plan_issuer/build.omg");
    let project = project::stage(
        "restricted-parent-unrestricted-child",
        &[("build.omg", build)],
    );
    let arguments = [
        "--build-input",
        "main.omg",
        "--build-input",
        "build.omg",
        "build.omg",
    ];
    let base = r#"use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/memory/access.omg as plans;
use {omega}/language/core/types/reflect.omg as reflection;
data Ticket [copy] { number: u64; }
domain Ticket::Parent access ParentAccess;
domain Ticket::Parent::Child requires self.number > 0u64 access OpenAccess;
ParentAccess satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflection|::TypeSchema) -> |layout|::AccessPlan {
        |plans|::new_plan(@schema, |layout|::Issuance::Only { routes: [|reflection|::callable(mint_parent)] })
    }
}
OpenAccess satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflection|::TypeSchema) -> |layout|::AccessPlan {
        |plans|::new_plan(@schema, |layout|::Issuance::Unrestricted)
    }
}
machine mint_parent() -> Ticket in Parent { (Ticket { number: 5u64 }) as +Parent }
"#;

    // Positive: `mint_parent` issues `Parent`, and `Child`'s unrestricted policy
    // adds no further issuer restriction once `Parent` is held and predicate holds.
    let positive = format!(
        r#"{base}
machine promote(t: Ticket in Parent) -> Ticket in Parent::Child
requires t.number > 0u64
{{
    t as =Parent +Parent::Child
}}
machine main() crashes? Trap {{
    let p: Ticket in Parent = mint_parent();
    transition p.number > 0u64 {{
        true -> ok(p),
        false -> bad()
    }}
    machine ok(p: Ticket in Parent) requires p.number > 0u64 crashes? Trap {{
        let c: Ticket in Parent::Child = promote(p);
        transition c.number == 5u64 {{ true -> done(), false -> bad() }}
    }}
    machine done() {{}}
    machine bad() crashes? Trap {{ crash Trap; }}
}}
"#
    );
    std::fs::write(project.path().join("main.omg"), &positive).unwrap();
    let (succeeded, report) = invoke(&["run"], project.path(), &arguments);
    assert!(
        succeeded,
        "authorized parent + unrestricted child must run: {report}"
    );

    // Negative: forging `Parent::Child` from an unissued `Ticket` outside
    // `mint_parent` is rejected even though `Child`'s own policy is `Unrestricted`.
    let negative = format!(
        r#"{base}
machine rogue() -> Ticket in Parent::Child {{
    (Ticket {{ number: 5u64 }}) as +Parent::Child
}}
machine main() {{
    let _c: Ticket in Parent::Child = rogue();
}}
"#
    );
    std::fs::write(project.path().join("main.omg"), &negative).unwrap();
    let (succeeded, report) = invoke(&["--check"], project.path(), &arguments);
    assert!(
        !succeeded,
        "child of restricted parent must stay restricted: {report}"
    );
    assert!(
        report.contains("Ticket::Parent")
            && report.contains("not one of the domain's establishment routes"),
        "{report}"
    );
}

#[test]
fn issued_by_and_issued_by_any_accept_machines_and_requirements_and_reject_invalid_routes() {
    let build = include_str!("../../../fixtures/domains/run/access_plan_issuer/build.omg");
    let project = project::stage("core-issued-by-policies", &[("build.omg", build)]);
    let arguments = [
        "--build-input",
        "main.omg",
        "--build-input",
        "build.omg",
        "build.omg",
    ];

    // Positive: IssuedBy with machine, IssuedBy with requirement (checked and boundary),
    // IssuedByAny with both machine and requirement descriptors, and IssuedByAny<0, []>
    // allowing existing qualified values to forward.
    let positive = r#"use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/types/reflect.omg as reflect;
public data Ticket [copy] { number: u64; }
public trait Grants {
    machine grant(n: u64) -> Ticket in Req reaches none;
}
public boundary trait BoundaryGrants {
    machine grant(n: u64) -> Ticket in BoundaryReq reaches none;
}
public domain Ticket::One access |layout|::IssuedBy<|reflect|::callable(mint_one)>;
public domain Ticket::Req access |layout|::IssuedBy<|reflect|::callable(Grants::grant)>;
public domain Ticket::BoundaryReq access |layout|::IssuedBy<|reflect|::callable(BoundaryGrants::grant)>;
public domain Ticket::Either access |layout|::IssuedByAny<2, [|reflect|::callable(mint_either), |reflect|::callable(Grants::grant)]>;
public domain Ticket::EitherBoundary access |layout|::IssuedByAny<2, [|reflect|::callable(mint_either_boundary), |reflect|::callable(BoundaryGrants::grant)]>;
domain Ticket::Nobody access |layout|::IssuedByAny<0, []>;

machine mint_one() -> Ticket in One ensures result.number == 1u64 { (Ticket { number: 1u64 }) as +One }
machine mint_either() -> Ticket in Either ensures result.number == 2u64 { (Ticket { number: 2u64 }) as +Either }
machine mint_either_boundary() -> Ticket in EitherBoundary ensures result.number == 3u64 { (Ticket { number: 3u64 }) as +EitherBoundary }
machine forward_req(t: Ticket in Req) -> Ticket in Req { t }
machine forward_boundary(t: Ticket in BoundaryReq) -> Ticket in BoundaryReq { t }
machine forward_nobody(t: Ticket in Nobody) -> Ticket in Nobody { t }

machine main() crashes? Trap {
    let a: Ticket in One = mint_one();
    let b: Ticket in Either = mint_either();
    let c: Ticket in EitherBoundary = mint_either_boundary();
    transition a.number + b.number + c.number == 6u64 {
        true -> done(),
        false -> wrong()
    }
    machine done() {}
    machine wrong() crashes? Trap { crash Trap; }
}
"#;
    std::fs::write(project.path().join("main.omg"), positive).unwrap();
    for command in ["run", "build"] {
        let (succeeded, report) = invoke(&[command], project.path(), &arguments);
        assert!(
            succeeded,
            "{command} failed for IssuedBy/IssuedByAny: {report}"
        );
    }

    // Negative 1: unauthorized machine calling `as +One` under `IssuedBy` is rejected.
    let unauthorized_one = r#"use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/types/reflect.omg as reflect;
data Ticket [copy] { number: u64; }
domain Ticket::One access |layout|::IssuedBy<|reflect|::callable(mint_one)>;
machine mint_one() -> Ticket in One { (Ticket { number: 1u64 }) as +One }
machine rogue() -> Ticket in One { (Ticket { number: 9u64 }) as +One }
machine main() { let _t: Ticket in One = rogue(); }
"#;
    std::fs::write(project.path().join("main.omg"), unauthorized_one).unwrap();
    let (succeeded, report) = invoke(&["--check"], project.path(), &arguments);
    assert!(!succeeded, "rogue under IssuedBy must fail: {report}");
    assert!(
        report.contains("Ticket::One")
            && report.contains("not one of the domain's establishment routes"),
        "{report}"
    );

    // Negative 2: unauthorized machine under `IssuedByAny<2, [...]>` is rejected.
    let unauthorized_any = r#"use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/types/reflect.omg as reflect;
data Ticket [copy] { number: u64; }
trait Grants {
    machine grant(n: u64) -> Ticket in Either;
}
domain Ticket::Either access |layout|::IssuedByAny<2, [|reflect|::callable(mint_either), |reflect|::callable(Grants::grant)]>;
machine mint_either() -> Ticket in Either { (Ticket { number: 2u64 }) as +Either }
machine rogue() -> Ticket in Either { (Ticket { number: 9u64 }) as +Either }
machine main() { let _t: Ticket in Either = rogue(); }
"#;
    std::fs::write(project.path().join("main.omg"), unauthorized_any).unwrap();
    let (succeeded, report) = invoke(&["--check"], project.path(), &arguments);
    assert!(!succeeded, "rogue under IssuedByAny must fail: {report}");
    assert!(
        report.contains("Ticket::Either")
            && report.contains("not one of the domain's establishment routes"),
        "{report}"
    );

    // Negative 3: invalid routes rejected by existing route validation
    // (non-callable data type, forged CallableInfo literal, mismatched length).
    for (label, bad_policy) in [
        (
            "non-callable-data-type",
            "|layout|::IssuedBy<|reflect|::callable(Ticket)>",
        ),
        (
            "forged-callable-info",
            "|layout|::IssuedBy<|reflect|::CallableInfo::Machine { declaration_identity: \"a\", callable_identity: \"b\", source_revision: \"c\" }>",
        ),
        (
            "mismatched-route-count",
            "|layout|::IssuedByAny<2, [|reflect|::callable(mint)]>",
        ),
    ] {
        let invalid = format!(
            r#"use {{omega}}/language/core/memory/layout.omg as layout;
use {{omega}}/language/core/types/reflect.omg as reflect;
data Ticket [copy] {{ number: u64; }}
domain Ticket::Bad access {bad_policy};
machine mint() -> Ticket in Bad {{ (Ticket {{ number: 1u64 }}) as +Bad }}
machine main() {{ let _t: Ticket in Bad = mint(); }}
"#
        );
        std::fs::write(project.path().join("main.omg"), &invalid).unwrap();
        let (succeeded, report) = invoke(&["--check"], project.path(), &arguments);
        assert!(
            !succeeded,
            "{label}: invalid route must be rejected: {report}"
        );
    }
}

#[test]
fn an_inline_provider_may_restore_the_domain_its_requirement_issues() {
    let build = r#"use main.omg as app;
machine build(b: @mutable BuildPlan) {
    b.product = BuildProduct::Application { name: "routed_write" };
    Build::bind(b, linux_x86_64::ProgramEntry, |app|::main);
    Build::select_provider::<|app|::Writer, |app|::Selected>(b, linux_x86_64);
}"#;
    let source = r#"use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/types/reflect.omg as reflect;
data Cell { value: i32; }
domain Cell::Issued access |layout|::IssuedByAny<2, [|reflect|::callable(issue), |reflect|::callable(Writer::write)]>;
domain Cell::Other access |layout|::IssuedBy<|reflect|::callable(other)>;
machine issue() -> Cell in Issued { Cell { value: 0 } as +Issued }
machine other() -> Cell in Other { Cell { value: 0 } as +Other }
boundary trait Writer { machine write(dst: @write Cell in Issued) reaches none; }
Selected satisfies Writer {
    machine write(dst: @write Cell in Issued) {
        let target: @write Cell = dst as -Issued;
        target.value = 73;
    }
}
machine main() crashes? Trap {
    mutable cell: Cell in Issued = issue();
    Writer::write(@write cell);
    transition cell.value == 73 { true -> done(), false -> wrong() }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}"#;
    let project = project::stage(
        "inline-domain-writer",
        &[("build.omg", build), ("main.omg", source)],
    );
    let args = ["--target", "linux_x86_64", "build.omg"];
    let (runs, report) = invoke(&["run"], project.path(), &args);
    assert!(runs, "{report}");
    let forbidden = source.replace(
        "@write Cell = dst as -Issued",
        "@write Cell in Other = dst as -Issued +Other",
    );
    project::write(project.path(), &[("main.omg", &forbidden)]);
    let (accepted, report) = invoke(&["--check"], project.path(), &args);
    assert!(
        !accepted
            && report.contains("this cast adds `Cell::Other`")
            && report.contains("no retained membership to forward"),
        "{report}"
    );
}

#[test]
fn a_write_only_reference_field_cannot_issue_its_own_domain() {
    let family =
        support::repository_root().join("samples/spec/resources/non_owning_reference_erasure");
    let build = std::fs::read_to_string(family.join("build.omg")).unwrap();
    let program = std::fs::read_to_string(family.join("main.omg")).unwrap();
    let project = project::stage(
        "reference-field-issuer",
        &[("build.omg", &build), ("main.omg", &program)],
    );
    let args = ["--target", "linux_x86_64", "build.omg"];
    let (runs, report) = invoke(&["run"], project.path(), &args);
    assert!(runs, "{report}");

    // The archived field control has two independent errors. First keep its
    // unqualified destination. Then match the field to the cast so that the
    // checker can decide whether the writer may establish Reissued.
    let unauthorized = format!("{program}\ndomain Storage::Reissued access |layout|::IssuedBy<|reflect|::callable(issue)>;\n")
        .replace("storage as -Issued", "storage as -Issued +Reissued");
    project::write(project.path(), &[("main.omg", &unauthorized)]);
    let (accepted, report) = invoke(&["--check"], project.path(), &args);
    assert!(
        !accepted
            && report.contains(
                "carries `Storage::Reissued` and the field it initializes declares no domain"
            ),
        "{report}"
    );

    let matched = unauthorized.replace(
        "storage: @'view write Storage;",
        "storage: @'view write Storage in Reissued;",
    );
    project::write(project.path(), &[("main.omg", &matched)]);
    let (accepted, report) = invoke(&["--check"], project.path(), &args);
    assert!(
        !accepted
            && report.contains("this cast adds `Storage::Reissued`")
            && report.contains("no retained membership to forward"),
        "{report}"
    );

    let authorized = matched.replace(
        "Storage::Reissued access |layout|::IssuedBy<|reflect|::callable(issue)>",
        "Storage::Reissued access |layout|::IssuedBy<|reflect|::callable(write)>",
    );
    project::write(project.path(), &[("main.omg", &authorized)]);
    let (runs, report) = invoke(&["run"], project.path(), &args);
    assert!(runs, "{report}");
}
