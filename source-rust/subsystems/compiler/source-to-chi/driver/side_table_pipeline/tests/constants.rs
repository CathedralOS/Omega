// Tests for compile-time constant initializer settlement, layout queries, crash coverage, and scalar range diagnostics in the side-table pipeline.

use super::{
    assert_artifact_returns_true, assert_diagnostics_contain, assert_pipeline_accepts,
    assert_pipeline_refuses, publish_additive_sample_entry_for_parity, publish_sample, repo_root,
};

#[test]
fn product_lookups_publish_the_table_without_its_initializer() {
    let compile = |source: &str| {
        let mut files = crate::source_inputs::SourceMap::default();
        let root = files
            .add_checked_instance(
                "generated_lookup/main.omg".into(),
                source,
                "generated_lookup".into(),
                None,
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        let parsed = crate::ParsedStageSources::parse(files.into(), vec![root], Vec::new())
            .expect("parse a table lookup");
        let mut stage = crate::StageSource {
            parsed: std::sync::Arc::new(parsed),
            product: super::standalone_product_inputs(),
        };
        crate::compile_product::compile_product_via_side_tables_with_entry_mut(
            &mut stage,
            crate::compile_product::ProductEntry::Inspection("main"),
            None,
            &mut crate::CompileTimings::default(),
        )
        .map(|product| product.psi)
    };
    let source =
        include_str!("../../../tests/fixtures/constant_initializers/run/generated_lookup/main.omg");
    let generated = compile(source).expect("settle the initializer");
    let literal = compile(&source.replace(
        "build_table(7u64)",
        "[0xffffffffffffffffu64, 6u64, 5u64, 4u64, 3u64, 2u64, 1u64, 0x8000000000000000u64]",
    ))
    .expect("publish a literal table");
    // Primary-file helpers remain checked even if the constant was their
    // only caller. Compare executable calls instead of counting declarations.
    let runtime_calls = |artifact: &crate::PublishedPsi| {
        artifact
            .semantic_module()
            .machines
            .iter()
            .map(|machine| machine.module_invocations().count())
            .sum::<usize>()
    };
    assert_eq!(runtime_calls(&generated), runtime_calls(&literal));
    for artifact in [generated, literal] {
        assert_artifact_returns_true(&artifact);
    }
    let errors = compile(&source.replace("build_table(7u64)", "build_table(8u64)"))
        .expect_err("retain the initializer's precondition");
    assert!(
        errors
            .iter()
            .any(|error| error.message.contains("TABLE") && error.message.contains("requires")),
        "{errors:?}"
    );
}

#[test]
fn imported_constant_initializers_keep_their_distinct_applications() {
    let root = repo_root();
    let inputs =
        "source-rust/subsystems/compiler/source-to-chi/tests/fixtures/constant_initializers";
    let publish = |case: &str| {
        publish_additive_sample_entry_for_parity(
            &root,
            &format!("{inputs}/{case}/main.omg"),
            &root.join("source/library"),
            true,
            "main",
        )
    };
    for case in ["run/distinct_calls", "run/nested_calls"] {
        let artifact = publish(case).expect("publish both constant applications");
        assert_artifact_returns_true(&artifact);
    }
    for case in ["fail/precondition", "fail/nested_precondition"] {
        let errors = publish(case).expect_err("retain the initializer's precondition");
        assert_diagnostics_contain(&errors, "requires");
    }
}

#[test]
fn constant_results_keep_the_declared_carrier_and_native_layout_boundary() {
    for (initializer, reason) in [
        (
            "const WIDTH: u8 = size_of::<u64>() + 1u64;",
            "this value has scalar carrier `u64` but the machine's result requires `u8`",
        ),
        (
            "const WIDTH: u64 = code_layout::<main>();",
            "late native code-layout metadata is unavailable",
        ),
    ] {
        let source = format!("{initializer} machine main() {{}}");
        let errors = super::publish_additive_portable(&source, true)
            .expect_err("reject even an unused constant");
        assert!(
            errors.iter().any(|error| error.source_span.is_some()
                && error.message.contains("constant `WIDTH` evaluation")
                && error.message.contains(reason)),
            "{errors:?}"
        );
    }
}

#[test]
fn constant_crash_coverage_tracks_only_demanded_calls() {
    let source = "machine fail() -> u64 crashes? Trap { crash Trap; }
        const WIDTH: u64 = match true { true -> fail(), _ -> 4u64 };
        machine main() -> bool8 { WIDTH == 4u64 }";
    let errors = super::publish_additive_portable_for_entry(source, "main", false)
        .expect_err("reject a reachable crash");
    assert!(
        errors.iter().any(|error| error.refusal_kind
            == Some(diagnostics::CheckingRefusalKind::UnprovedCrashCoverage.into())
            && error.message.contains(
                "constant evaluation requires proof that no crash route can occur before execution"
            )
            && error.message.contains("fail")),
        "{errors:?}"
    );
    let artifact = super::publish_additive_portable_for_entry(
        &source.replace("match true", "match false"),
        "main",
        false,
    )
    .expect("the skipped call cannot crash");
    assert_artifact_returns_true(&artifact);
}

#[test]
fn scalar_range_failure_reports_closed_layout_arithmetic() {
    let program = r#"
        data Row { word: u64; }
        public machine main() -> u64 {
            let size: u64 = size_of::<Row>();
            let alignment: u64 = align_of::<Row>();
            size - (alignment * 2u64)
        }
    "#;
    assert_pipeline_accepts(&program.replace("word: u64;", "tag: u8; word: u64;"));
    let errors = super::check_additive_pipeline(program)
        .err()
        .expect("the smaller row must underflow");
    assert!(
        errors.iter().any(|error| {
            error.refusal_kind
                == Some(diagnostics::CheckingRefusalKind::UnprovedOperationSafety.into())
                && error.message.contains(
                    "scalar range condition: bounds [-8, -8] lie outside [0, 18446744073709551615]",
                )
        }),
        "{errors:?}"
    );
}

#[test]
fn scalar_range_failure_distinguishes_overflow_from_unknown_operands() {
    for (expression, expected) in [
        ("255u8 + 1u8", Some("[256, 256]")),
        ("128u8 * 3u8", Some("[384, 384]")),
        ("value + 1u8", None),
    ] {
        let program = format!("public machine main(value: u8) -> u8 {{ {expression} }}");
        let errors = super::check_additive_pipeline(&program)
            .err()
            .expect("unproved arithmetic must fail");
        let refusal = errors
            .iter()
            .find(|error| {
                error.refusal_kind
                    == Some(diagnostics::CheckingRefusalKind::UnprovedOperationSafety.into())
            })
            .unwrap_or_else(|| panic!("{expression}: {errors:?}"));
        if let Some(bounds) = expected {
            assert!(
                refusal
                    .message
                    .contains("this anonymous calculation has the exact value"),
                "{refusal:?}"
            );
            let range = format!("scalar range condition: bounds {bounds} lie outside [0, 255]");
            assert!(refusal.message.contains(&range), "{refusal:?}");
        } else {
            assert!(
                !refusal.message.contains("scalar range condition")
                    && !refusal.message.contains("exact value"),
                "{refusal:?}"
            );
        }
    }
}

#[test]
fn layout_initializers_check_each_intermediate_and_dependency() {
    let program = "data Row { word: u64; }
        const LIMIT: u64 = 18446744073709551615u64;
        const TOTAL: u64 = size_of::<Row>() + (LIMIT - 8u64);
        public machine main() -> u64 { TOTAL }";
    assert_pipeline_accepts(program);
    for (invalid, reason) in [
        (
            program.replace("(LIMIT - 8u64)", "LIMIT - 8u64"),
            "bounds [18446744073709551623, 18446744073709551623] lie outside [0, 18446744073709551615]",
        ),
        (
            program.replace("18446744073709551615u64", "TOTAL"),
            "none of them can be evaluated first",
        ),
    ] {
        assert_pipeline_refuses(&invalid, reason);
    }
}

#[test]
fn atomic_exchange_identifies_the_incompatible_operand_carrier() {
    let errors =
        publish_sample("samples/spec/language/atomic_operand_carrier_once/invalid_local/main.omg")
            .expect_err("reject a u64 replacement for an atomic u32");
    assert!(
        errors
            .iter()
            .any(|error| error.message.contains("scalar carrier `u64`")
                && error.message.contains("requires `u32`")
                && error.message.contains("no implicit scalar conversion")),
        "{errors:?}"
    );
}

#[test]
fn const_standing_data_requires_prefilter_checks_required_consts_and_skips_unrelated() {
    // Positive twin 1: unrelated `Data` with standing `requires` + scalar primary `const`
    // takes the fast pre-filter skip cleanly without lowering whole-program const forms.
    assert_pipeline_accepts(
        r#"
data NonZero requires value > 0u32 {
    value: u32;
}
const PLAIN_LIMIT: u32 = 42u32;
public machine main() -> u32 { PLAIN_LIMIT }
"#,
    );

    // Positive twin 2: primary `const` whose `Data` type has standing `requires` and satisfies it.
    assert_pipeline_accepts(
        r#"
data NonZero requires value > 0u32 {
    value: u32;
}
const GOOD: NonZero = NonZero { value: 7u32 };
public machine main() -> u32 { GOOD.value }
"#,
    );

    // Negative twin 1: primary `const` whose `Data` type has standing `requires` and violates it
    // must still lower its const checking form and be refused.
    assert_pipeline_refuses(
        r#"
data NonZero requires value > 0u32 {
    value: u32;
}
const BAD: NonZero = NonZero { value: 0u32 };
public machine main() -> u32 { BAD.value }
"#,
        "requires",
    );

    // Negative twin 2: primary `const` whose wrapper `Data` transitively contains a field
    // with standing `requires` and violates it must still lower and be refused.
    assert_pipeline_refuses(
        r#"
data NonZero requires value > 0u32 {
    value: u32;
}
data Wrapper {
    inner: NonZero;
}
const BAD_NESTED: Wrapper = Wrapper { inner: NonZero { value: 0u32 } };
public machine main() -> u32 { BAD_NESTED.inner.value }
"#,
        "requires",
    );
}
