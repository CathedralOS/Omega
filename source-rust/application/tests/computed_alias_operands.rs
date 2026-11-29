#[path = "support/observations.rs"]
mod observations;

#[test]
fn computed_alias_arguments_select_their_defining_and_supplying_machines() {
    let aliases = r#"
        public data Tagged<const N: u64> { value: u8 }
        public machine id(value: u64) -> u64 { value }
        public machine size() -> u64 { 7u64 }
        public data Seven = Tagged<size()>;
        public data At<const N: u64> = Tagged<id(N)>;
    "#;
    let source = r#"
        use types.omg;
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
