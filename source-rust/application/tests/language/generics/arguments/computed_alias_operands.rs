// We verify that computed const-index arguments in type aliases resolve against their defining vs. supplying scopes, check unused alias carriers and callbacks, and preserve open scalar formals.

#[path = "../../../support/observations.rs"]
mod observations;

#[test]
fn computed_alias_arguments_select_their_defining_and_supplying_machines() {
    let aliases = r#"
        public data Tagged<const N: u64> { value: u8 }
        public machine id(value: u64) -> u64 { value }
        public data Word = u64;
        public machine choose<T>(value: T) -> T { value }
        public machine size() -> u64 { 7u64 }
        public data Seven = Tagged<size()>;
        public data At<const N: u64> = Tagged<id(choose::<Word>(N))>;
    "#;
    let source = r#"
        use types.omg;
        data Word = bool8;
        public machine choose<T>(value: T, extra: u64) -> T { value }
        public machine id(value: u64) -> u64 { 9u64 }
        machine size() -> u64 { 8u64 }
        machine defined(value: |types|::Seven) -> u8 { value.value }
        machine supplied(value: |types|::At<size()>) -> u8 { value.value }
        machine main() {
            let seven: |types|::Tagged<7u64> = |types|::Tagged::<7u64> { value: 3u8 };
            let eight: |types|::Tagged<8u64> = |types|::Tagged::<8u64> { value: 4u8 };
            let first: u8 = defined(seven);
            let second: u8 = supplied(eight);
        }
    "#;
    let files = [("types.omg", aliases), ("main.omg", source)];
    observations::assert_silent_return(
        || observations::project::stage("computed-alias", &files),
        &["main.omg"],
    );

    let wrong = source.replace("8u64>", "7u64>");
    let (accepted, report) = observations::project::check(
        "wrong-alias-index",
        &[("types.omg", aliases), ("main.omg", &wrong)],
        &["--check", "main.omg"],
    );
    assert!(!accepted, "{report}");
    assert!(
        report.contains("cannot prove same-family record indices are equal")
            || (report.contains("requires `Tagged` with `N = 8`") && report.contains("supplies 7")),
        "{report}"
    );
}

#[test]
fn an_unused_alias_checks_its_computed_index_against_the_declared_carrier() {
    let source = r#"
        data Tagged<const N: u64> { value: u8 }
        machine helper(value: u64) -> bool8 { true }
        data At<const N: u64> = Tagged<helper(N)>;
        machine main() {}
    "#;
    let (accepted, report) = observations::project::check(
        "wrong-open-alias-carrier",
        &[("main.omg", source)],
        &["--check", "main.omg"],
    );
    assert!(!accepted, "{report}");
    assert!(report.contains("another scalar carrier"), "{report}");
}

#[test]
fn a_static_call_in_an_unused_alias_checks_its_selected_parameter_type() {
    let source = r#"
        data Tagged<const N: u64> { value: u8 }
        machine identity<T>(value: T) -> T { value }
        data Broken<const N: u64> = Tagged<identity::<bool8>(N)>;
        machine main() {}
    "#;
    let (accepted, report) = observations::project::check(
        "wrong-static-alias-call",
        &[("main.omg", source)],
        &["--check", "main.omg"],
    );
    assert!(!accepted, "{report}");
    assert!(
        report.contains("requires `bool8`") && report.contains("alias expansion of `Broken`"),
        "{report}"
    );
}

#[test]
fn an_alias_keeps_the_callback_selected_in_its_declaring_file() {
    let definitions = r#"
        public data Pick = machine(value: u64) -> u64 reaches none;
        public machine seven(value: u64) -> u64 reaches none { 7u64 }
        public machine eight(value: u64) -> u64 reaches none { 8u64 }
        public machine keep<T>(value: T) -> T reaches none { value }
        public machine apply<const F: Pick, const G: Pick>(value: u64) -> u64 { G(F(value)) }
        public data Tagged<const N: u64> { value: u8 }
        public data Seven = Tagged<apply::<keep::<u64>, seven>(8u64)>;
        public data Nested = Seven;
    "#;
    let consuming = r#"
        use types.omg;
        public machine seven(value: u64) -> u64 reaches none { 8u64 }
        machine read(value: |types|::Nested) -> u8 { value.value }
        machine main() {
            let value: |types|::Tagged<7u64> = |types|::Tagged::<7u64> { value: 3u8 };
            let result: u8 = read(value);
        }
    "#;
    observations::assert_silent_return(
        || {
            observations::project::stage(
                "selected-alias-callback",
                &[("types.omg", definitions), ("main.omg", consuming)],
            )
        },
        &["main.omg"],
    );
    for (name, changed, reason) in [
        (
            "different-alias-callback",
            definitions.replace(", seven>", ", eight>"),
            "supplies 7",
        ),
        (
            "private-public-alias-callback",
            definitions.replace("public machine seven", "machine seven"),
            "a public interface cannot select a private machine",
        ),
    ] {
        let (accepted, report) = observations::project::check(
            name,
            &[("types.omg", &changed), ("main.omg", consuming)],
            &["--check", "main.omg"],
        );
        assert!(!accepted && report.contains(reason), "{report}");
    }
}

#[test]
fn scalar_helper_applications_keep_their_formals_in_types_and_contracts() {
    let source = r#"
        data Tagged<const Index: u64> { value: u8 }
        machine pick<const First: u64, const Second: u64>() -> u64 { Second }
        machine selected<const Index: u64>() -> u64 { pick::<8u64, Index>() }
        data At<const Index: u64> = Tagged<selected::<Index>()>;
        public data Storage<const Index: u64> { value: Tagged<selected::<Index>()> }
        machine positive<const Index: u64>() -> u64 requires Index > 0u64 { Index }
        machine checked<const Index: u64>() -> u64
            requires Index > 0u64 ensures result == positive::<Index>()
        { Index }
        machine read(value: At<7u64>) -> u8 { value.value }
        machine main() {
            let value: Tagged<7u64> = Tagged::<7u64> { value: 3u8 };
            let result: u8 = read(value);
            let index: u64 = checked::<7u64>();
        }
    "#;
    observations::assert_silent_return(
        || observations::project::stage("open-scalar-applications", &[("main.omg", source)]),
        &["main.omg"],
    );
    for (name, changed, reason) in [
        (
            "different-scalar-index",
            source.replace("pick::<8u64, Index>()", "pick::<Index, 8u64>()"),
            "supplies 7",
        ),
        (
            "missing-scalar-precondition",
            source.replace(
                "Tagged<selected::<Index>()>;",
                "Tagged<positive::<Index>()>;",
            ),
            "unproved precondition",
        ),
        (
            "false-scalar-guarantee",
            source.replace(
                "{ Index }\n        machine read",
                "{ 8u64 }\n        machine read",
            ),
            "cannot prove ensures contract",
        ),
    ] {
        let (accepted, report) =
            observations::project::check(name, &[("main.omg", &changed)], &["--check", "main.omg"]);
        assert!(!accepted && report.contains(reason), "{report}");
    }
}
