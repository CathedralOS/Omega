#[path = "support/observations.rs"]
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
        data Word = bool;
        machine choose<T>(value: T, extra: u64) -> T { value }
        machine id(value: u64) -> u64 { 9u64 }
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
        report.contains("N = 8") && report.contains("supplies 7"),
        "{report}"
    );
}

#[test]
fn an_unused_alias_checks_its_computed_index_against_the_declared_carrier() {
    let source = r#"
        data Tagged<const N: u64> { value: u8 }
        machine helper(value: u64) -> bool { true }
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
        data Broken<const N: u64> = Tagged<identity::<bool>(N)>;
        machine main() {}
    "#;
    let (accepted, report) = observations::project::check(
        "wrong-static-alias-call",
        &[("main.omg", source)],
        &["--check", "main.omg"],
    );
    assert!(!accepted, "{report}");
    assert!(
        report.contains("requires `bool`") && report.contains("alias expansion of `Broken`"),
        "{report}"
    );
}
