use super::representations::*;
use super::*;
use std::fs;
mod subsystems;

pub(super) fn pkg(name: &str, rel: &str, deps: &[(&str, &str, Option<&str>)]) -> Package {
    Package {
        name: name.to_owned(),
        manifest_path: format!("/repo/{rel}/Cargo.toml"),
        dependencies: deps
            .iter()
            .map(|(dep_name, dep_rel, kind)| Dependency {
                name: (*dep_name).to_owned(),
                kind: kind.map(str::to_owned),
                path: Some(format!("/repo/{dep_rel}")),
                features: Vec::new(),
            })
            .collect(),
    }
}

#[test]
fn facade_boundaries_follow_dependency_paths_not_source_or_alias_spelling() {
    for (owner, stage, facade) in [
        (CLI_APPLICATION, FRONTEND_OPERATIONS[0], BUILD_COORDINATOR),
        (
            BUILD_COORDINATOR,
            linear_pipeline::NATIVE_STAGES[0],
            PRODUCT_COORDINATOR,
        ),
        (PRODUCT_COORDINATOR, FRONTEND_OPERATIONS[0], PSI_FACADE),
        (
            "samples/scientific-driver",
            linear_pipeline::NATIVE_STAGES[0],
            BUILD_COORDINATOR,
        ),
    ] {
        for (dependency, kind, permitted) in [
            (stage, None, false),
            (stage, Some("build"), false),
            (stage, Some("dev"), true),
            (facade, None, true),
        ] {
            let metadata = Metadata {
                workspace_root: "/repo".to_owned(),
                packages: vec![pkg(
                    "arbitrary_consumer_name",
                    owner,
                    &[("innocent_alias", dependency, kind)],
                )],
            };
            let violations =
                forbidden_dependency_violations(&metadata, &forbidden_rules()).unwrap();
            assert_eq!(
                violations.is_empty(),
                permitted,
                "{owner} -> {dependency}: {violations:?}"
            );
        }
    }
}

#[test]
fn an_external_source_reader_only_receives_its_own_named_api() {
    let stages = linear_pipeline::PSI_STAGES;
    let metadata = Metadata {
        workspace_root: "/repo".into(),
        packages: vec![
            pkg(
                "package-manager",
                PACKAGE_MANAGER,
                &[
                    ("read-text", linear_pipeline::TEXT_READER, None),
                    ("run-parser", stages[1], None),
                ],
            ),
            pkg(
                "omega",
                CLI_APPLICATION,
                &[
                    ("source", SOURCE_OPERATIONS, None),
                    ("bypass-source", linear_pipeline::TEXT_READER, None),
                    ("run-parser", stages[1], None),
                ],
            ),
            pkg(
                "omega-source",
                SOURCE_OPERATIONS,
                &[
                    ("parse-file", linear_pipeline::TEXT_READER, None),
                    ("run-parser", stages[1], None),
                ],
            ),
            pkg(
                "source-syntax",
                linear_pipeline::TEXT_READER,
                &[
                    ("run-lexer", stages[0], None),
                    ("run-parser", stages[1], None),
                    ("run-checker", stages[6], None),
                ],
            ),
            pkg(
                "neighbor",
                "source-rust/subsystems/package-manager/helper",
                &[("read-text", linear_pipeline::TEXT_READER, Some("build"))],
            ),
            pkg(
                "source-driver",
                linear_pipeline::SOURCE_DRIVER,
                &[("lower", stages[5], None)],
            ),
            pkg(
                "source-record",
                linear_pipeline::FRONTEND[3],
                &[("lower", stages[5], None)],
            ),
        ],
    };
    let rules: Vec<_> = forbidden_rules()
        .into_iter()
        .filter(|rule| rule.reason.starts_with("source stages are consumed"))
        .collect();
    let violations = forbidden_dependency_violations(&metadata, &rules).unwrap();
    assert_eq!(violations.len(), 7, "{violations:?}");
    for blocked in [
        "omega -> source-syntax",
        "omega -> 01_tokens-to-syntax-trees",
        "omega-source -> 01_tokens-to-syntax-trees",
    ] {
        assert!(
            violations.iter().any(|error| error.contains(blocked)),
            "{blocked}"
        );
    }
    assert!(
        violations
            .iter()
            .any(|error| error.contains("package-manager -> 01_tokens-to-syntax-trees"))
    );
    assert!(
        violations
            .iter()
            .any(|error| error.contains("neighbor -> source-syntax"))
    );
    assert!(
        violations
            .iter()
            .any(|error| error.contains("source-syntax -> 06_lowered-program-to-checked-program"))
    );
    assert!(violations.iter().any(|error| {
        error.contains("source-record -> 05_prepared-typed-trees-to-lowered-program")
    }));
}

#[test]
fn only_the_native_driver_runs_omega_stages() {
    let library = native_stages::ENCODING_AND_LAYOUT;
    let stages = linear_pipeline::NATIVE_STAGES;
    for (owner, dependency, kind, permitted) in [
        (native_stages::DRIVER, stages[3], None, true),
        (
            native_stages::IMAGE_EMISSION,
            native_stages::ENCODING_AND_LAYOUT,
            None,
            false,
        ),
        (native_stages::ENCODING_AND_LAYOUT, stages[3], None, false),
        (
            linear_pipeline::PSI_STAGES[7],
            SOURCE_PROVIDER_PUBLICATION,
            None,
            true,
        ),
        (
            NATIVE_PROVIDER_DEMAND,
            SOURCE_PROVIDER_PUBLICATION,
            None,
            true,
        ),
        (PACKAGE_MANAGER, SOURCE_PROVIDER_PUBLICATION, None, false),
        (stages[0], SOURCE_PROVIDER_PUBLICATION, None, false),
        (
            "source-rust/subsystems/compiler/psi/execution-inputs/providers",
            "source-rust/subsystems/compiler/build/evaluation/receipts",
            None,
            false,
        ),
        (
            "source-rust/subsystems/compiler/build/inputs",
            linear_pipeline::PSI_STAGES[7],
            None,
            false,
        ),
        (
            "source-rust/subsystems/compiler/build/inputs",
            stages[0],
            None,
            false,
        ),
        (library, stages[1], None, false),
        (library, stages[1], Some("build"), false),
        (library, stages[1], Some("dev"), true),
        (PACKAGE_MANAGER, stages[0], None, false),
        (PACKAGE_MANAGER, PRODUCT_COORDINATOR, None, false),
        (PACKAGE_MANAGER, native_stages::DRIVER, None, false),
        (PACKAGE_MANAGER, linear_pipeline::SOURCE_DRIVER, None, false),
        (PACKAGE_MANAGER, linear_pipeline::TEXT_READER, None, true),
        (library, stages[0], None, false),
        (library, stages[3], None, false),
        (native_stages::IMAGE_EMISSION, stages[1], None, false),
        (
            native_stages::PRODUCT_PUBLICATION,
            native_stages::NATIVE_ARTIFACT,
            None,
            true,
        ),
        (
            native_stages::PRODUCT_PUBLICATION,
            native_stages::IMAGE_EMISSION,
            None,
            false,
        ),
        (
            "source-rust/subsystems/compiler/psi-to-code/other-driver",
            stages[0],
            None,
            false,
        ),
    ] {
        let metadata = Metadata {
            workspace_root: "/repo".to_owned(),
            packages: vec![pkg("consumer", owner, &[("stage", dependency, kind)])],
        };
        let violations = forbidden_dependency_violations(&metadata, &forbidden_rules())
            .expect("fixture paths belong to the test workspace");
        assert_eq!(
            violations.is_empty(),
            permitted,
            "{owner} -> {dependency}: {violations:?}"
        );
    }
}

#[test]
fn shared_receipt_consumers_preserve_stage_boundaries() {
    for (owner, dependency, permitted) in [
        (
            native_stages::TARGET_LOWERING,
            linear_pipeline::NATIVE_STAGES[0],
            false,
        ),
        (
            native_stages::INSTRUCTION_SELECTION,
            linear_pipeline::NATIVE_STAGES[0],
            false,
        ),
        (
            native_stages::INSTRUCTION_SELECTION,
            native_stages::TARGET_LOWERING,
            false,
        ),
        (
            linear_pipeline::NATIVE_STAGES[2],
            linear_pipeline::NATIVE_STAGES[0],
            false,
        ),
    ] {
        let metadata = Metadata {
            workspace_root: "/repo".to_owned(),
            packages: vec![pkg("consumer", owner, &[("producer", dependency, None)])],
        };
        let violations = forbidden_dependency_violations(&metadata, &forbidden_rules())
            .expect("fixture paths belong to the test workspace");
        assert_eq!(
            violations.is_empty(),
            permitted,
            "{owner} -> {dependency}: {violations:?}"
        );
    }
}

#[test]
fn selection_representations_cannot_reach_earlier_forms_through_any_crate() {
    let plan = "source-rust/subsystems/compiler/psi-to-code/representations/target-operations/legalized-operations";
    let helper = "omega-rust/omega/compilation/backend/helper";
    let unit = "source-rust/subsystems/compiler/psi-to-code/representations/abstract-operations/optimization-unit";
    let reaches = |kind: Option<&str>| Metadata {
        workspace_root: "/repo".to_owned(),
        packages: vec![
            pkg("legalized-operations", plan, &[("helper", helper, None)]),
            pkg("helper", helper, &[("optimization-unit", unit, kind)]),
            pkg("optimization-unit", unit, &[]),
        ],
    };
    let violations =
        transitive_forbidden_violations(&reaches(None), &[plan], EARLIER_PROGRAM_FORMS, "no")
            .unwrap();
    assert_eq!(
        violations,
        vec!["legalized-operations -> helper -> optimization-unit: no".to_owned()]
    );
    assert!(
        transitive_forbidden_violations(
            &reaches(Some("dev")),
            &[plan],
            EARLIER_PROGRAM_FORMS,
            "no"
        )
        .unwrap()
        .is_empty(),
        "a test-only edge is not a production path"
    );
}

#[test]
fn transitive_audit_reports_a_missing_production_package() {
    let metadata = |kind| Metadata {
        workspace_root: "/repo".to_owned(),
        packages: vec![
            pkg("entry", "entry", &[("helper", "helper", None)]),
            pkg("helper", "helper", &[("leaf", "leaf", kind)]),
        ],
    };
    let check = |metadata: &Metadata, forbidden| {
        transitive_exact_violations(metadata, &["entry"], forbidden, "forbidden")
    };
    assert_eq!(
        check(&metadata(None), "unrelated").unwrap_err(),
        "entry -> helper -> leaf: path dependency is not a workspace member: leaf"
    );
    assert_eq!(
        check(&metadata(None), "leaf").unwrap(),
        ["entry -> helper -> leaf: forbidden"]
    );
    assert!(
        check(&metadata(Some("dev")), "unrelated")
            .unwrap()
            .is_empty()
    );
    let mut complete = metadata(None);
    complete.packages.push(pkg("leaf", "leaf", &[]));
    assert!(check(&complete, "unrelated").unwrap().is_empty());
}

#[test]
fn a_nested_package_is_not_the_crate_it_sits_in() {
    let form = "source-rust/subsystems/compiler/psi-to-code/representations/machine-code";
    let working = STAGE_02_WORKING_FORM;
    let vocabulary = "source-rust/subsystems/compiler/psi-to-code/representations/target-operations/target-vocabulary";
    let metadata = |dependency: &str| Metadata {
        workspace_root: "/repo".to_owned(),
        packages: vec![
            pkg("machine-code", form, &[("dependency", dependency, None)]),
            pkg("target-operations", working, &[]),
            pkg("target-vocabulary", vocabulary, &[]),
        ],
    };
    assert!(
        transitive_exact_violations(&metadata(vocabulary), &[form], working, "no")
            .unwrap()
            .is_empty(),
        "the vocabulary nested under target-operations is its own package"
    );
    assert_eq!(
        transitive_exact_violations(&metadata(working), &[form], working, "no").unwrap(),
        vec!["machine-code -> target-operations: no".to_owned()]
    );
}

#[test]
fn every_later_form_refuses_an_indirect_prepared_graph_dependency() {
    let helper = "omega-rust/omega/compilation/backend/helper";
    for &form in AFTER_SELECTION {
        let metadata = |kind| Metadata {
            workspace_root: "/repo".to_owned(),
            packages: vec![
                pkg("later-form", form, &[("helper", helper, None)]),
                pkg(
                    "helper",
                    helper,
                    &[("legalized-operations", PREPARED_EXECUTION_PLAN, kind)],
                ),
                pkg("legalized-operations", PREPARED_EXECUTION_PLAN, &[]),
            ],
        };
        for kind in [None, Some("build")] {
            assert_eq!(
                transitive_exact_violations(
                    &metadata(kind),
                    &[form],
                    PREPARED_EXECUTION_PLAN,
                    "no"
                )
                .unwrap(),
                vec!["later-form -> helper -> legalized-operations: no".to_owned()],
                "{form}"
            );
        }
        assert!(
            transitive_exact_violations(
                &metadata(Some("dev")),
                &[form],
                PREPARED_EXECUTION_PLAN,
                "no"
            )
            .unwrap()
            .is_empty()
        );
    }
}

#[test]
fn single_form_entries_count_parameters_at_the_top_level() {
    let text = "pub fn stage<Source: Into<(u8, u8)>>(\n    source: Source,\n) -> Result<(), ()> {}\n\
                pub fn joined(a: &[u8], b: Map<K, (V, W)>, c: impl Fn(u8, u8),) {}";
    assert_eq!(
        public_function_parameters(text, "stage"),
        Some(vec!["source: Source".to_owned()])
    );
    assert_eq!(
        public_function_parameters(text, "joined").map(|parameters| parameters.len()),
        Some(3)
    );
    assert_eq!(public_function_parameters(text, "absent"), None);
    assert_eq!(public_function_parameters(text, "stag"), None);
}

#[test]
fn native_forms_reach_vocabulary_encoders_but_not_the_sealed_module() {
    let plan = "source-rust/subsystems/compiler/psi-to-code/representations/target-operations/legalized-operations";
    let helper = "omega-rust/omega/compilation/backend/helper";
    let wire = "source-rust/subsystems/compiler/psi/artifact/wire";
    assert!(native_forms().contains(&plan));
    let metadata = |dependency: &str, kind: Option<&str>| Metadata {
        workspace_root: "/repo".to_owned(),
        packages: vec![
            pkg("legalized-operations", plan, &[("helper", helper, None)]),
            pkg("helper", helper, &[("dependency", dependency, kind)]),
            pkg("terminal-wire", wire, &[]),
            pkg(
                "terminal-codec",
                SEALED_TERMINAL_MODULE,
                &[("terminal-wire", wire, None)],
            ),
        ],
    };
    let check = |dependency, kind| {
        transitive_exact_violations(
            &metadata(dependency, kind),
            &[plan],
            SEALED_TERMINAL_MODULE,
            "no",
        )
        .unwrap()
    };
    assert!(
        check(wire, None).is_empty(),
        "the encoders alone are allowed"
    );
    assert_eq!(
        check(SEALED_TERMINAL_MODULE, None),
        vec!["legalized-operations -> helper -> terminal-codec: no".to_owned()]
    );
    assert!(
        check(SEALED_TERMINAL_MODULE, Some("dev")).is_empty(),
        "a test-only edge is not a production path"
    );
}

#[test]
fn only_requests_and_tests_may_call_the_plan_validator() {
    assert!(line_calls_any(
        "    native_preparation::verify_execution_plan(plan, target)?;",
        PLAN_VALIDATOR_ENTRIES
    ));
    assert!(line_calls_any(
        "let _ = verify_target_operation_plan_with_closed_module(",
        PLAN_VALIDATOR_ENTRIES
    ));
    assert!(!line_calls_any(
        "    /// (`native_preparation::verify_execution_plan(...)`).",
        PLAN_VALIDATOR_ENTRIES
    ));
    assert!(!line_calls_any(
        "    native_preparation::prepare_execution_plan(target, evidence)?;",
        PLAN_VALIDATOR_ENTRIES
    ));
    assert!(is_test_source(
        "source-rust/subsystems/compiler/psi-to-code/tests/physical_publication/mod.rs"
    ));
    assert!(line_calls_any(
        "        .working_program_for_validation()",
        WORKING_PROGRAM_ACCESSORS
    ));
    assert!(!line_calls_any(
        "    /// `working_program_for_validation()` is for validators.",
        WORKING_PROGRAM_ACCESSORS
    ));
    assert!(is_test_source(
        "source-rust/subsystems/compiler/tests/executed_fixture_discovery.rs"
    ));
    assert!(!is_test_source(
        "source-rust/subsystems/compiler/psi-to-code/driver/driver.rs"
    ));
}

#[test]
fn prepared_output_installation_setters_stay_retired() {
    for code in [
        "let changed = target.with_installed_stack_requirements(rows)?;",
        "use legacy::with_installed_entry_execution as attach;",
        "pub fn with_installed_entry_execution(",
    ] {
        assert!(line_calls_any(code, RETIRED_INSTALLATION_SETTERS));
    }
    for code in [
        "let receipt = bind_installation_authority(program, cohort, callbacks, entry, stacks)?;",
        "receipt.installed_stack_requirements()",
        "// The driver binds installation authority after preparation.",
    ] {
        assert!(!line_calls_any(code, RETIRED_INSTALLATION_SETTERS));
    }
}

#[test]
fn image_production_cannot_import_or_call_replay_gateways() {
    let root = std::env::temp_dir().join(format!(
        "omega-image-replay-boundary-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let image = "source-rust/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/src";
    assert_eq!(
        backend_execution_plan_read_violations(&root),
        [
            "source-rust/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image: implementation directory is missing"
        ]
    );
    let files = [
        (
            format!("{image}/_recycling/parked.rs"),
            "crate::retained_working_program::target_operations(original);\noriginal.execution_plan();\n",
        ),
        (
            "source-rust/subsystems/package-manager/review/evidence/src/projection.rs".to_owned(),
            "let recalculate = AcceptedTerminalSource::publish_package_review_numeric_requirements;\n\
             let pair = SemanticEmissionFacts::retain_target_operations;\n\
             let read = RetainedTargetOperations::target_for_correspondence;\n\
             let retained = ObjectArtifact::retained_target_operations;\n",
        ),
        (
            "source-rust/subsystems/compiler/psi-to-code/verification/published-objects/src/verify_published_objects.rs".to_owned(),
            "current.working_program_for_validation();\ncurrent.execution_plan();\n",
        ),
        (
            "source-rust/subsystems/compiler/psi-to-code/driver/driver.rs".to_owned(),
            "let pair = SemanticEmissionFacts::retain_target_operations;\n\
             use source_provider_publication::issue_target_provider_demand as forge;\n",
        ),
        (format!("{image}/lib.rs"), "mod retained_working_program;\n"),
        (
            format!("{image}/function_fragments/function_fragments.rs"),
            "pub(super) mod retained_source_validation;\n\
             fn produce() { crate::retained_working_program::target_operations(input); }\n",
        ),
        (
            format!("{image}/function_fragments/production.rs"),
            "use crate::retained_working_program as old;\n\
             use super::source::{retained_source_validation as audit};\n\
             let read = TargetStageOutput::working_program_for_validation;\n\
             let plan = TargetStageOutput::execution_plan;\n",
        ),
        (
            format!("{image}/function_fragments/another_producer.rs"),
            "mod retained_working_program;\n",
        ),
        (
            format!("{image}/function_fragments/replay/validation.rs"),
            "crate::retained_working_program::target_operations(input);\n\
             current.execution_plan();\n",
        ),
        (
            format!("{image}/function_fragments/source/retained_source_validation.rs"),
            "use crate::retained_working_program as retained;\n",
        ),
        (
            format!("{image}/function_fragments/validation/validation.rs"),
            "source::retained_source_validation::admit(input)?;\n",
        ),
        (
            format!("{image}/function_fragments/replay/validation.rs_extra.rs"),
            "crate::retained_working_program::target_operations(input);\n\
             current.execution_plan();\n",
        ),
    ];
    for (relative, text) in files {
        let path = root.join(relative);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, text).unwrap();
    }
    let violations = image_replay_read_violations(&root);
    let raw_accessor_violations = working_program_read_violations(&root);
    let publication_violations = retained_publication_violations(&root);
    let execution_plan_violations = backend_execution_plan_read_violations(&root);
    std::fs::remove_dir_all(&root).unwrap();
    // The deleted gateways' own files and module declarations are no
    // longer exempt, so recreating either is refused too.
    assert_eq!(violations.len(), 9, "{violations:?}");
    for site in [
        "image-emission/src/lib.rs:1:",
        "function_fragments.rs:1:",
        "retained_source_validation.rs:1:",
    ] {
        assert!(
            violations.iter().any(|row| row.contains(site)),
            "{site}: {violations:?}"
        );
    }
    assert_eq!(
        publication_violations.len(),
        6,
        "{publication_violations:?}"
    );
    assert!(publication_violations.iter().any(|row| {
        row.contains("psi-to-code/driver/driver.rs:2:") && row.contains("target provider demand")
    }));
    assert_eq!(
        execution_plan_violations.len(),
        3,
        "{execution_plan_violations:?}"
    );
    assert!(
        violations
            .iter()
            .any(|row| row.contains("function_fragments.rs:2:"))
    );
    assert_eq!(
        violations
            .iter()
            .filter(|row| row.contains("production.rs:"))
            .count(),
        2
    );
    assert!(
        violations
            .iter()
            .any(|row| row.contains("another_producer.rs:1:"))
    );
    assert!(
        violations
            .iter()
            .any(|row| row.contains("validation.rs_extra.rs:1:"))
    );
    assert_eq!(
        raw_accessor_violations.len(),
        1,
        "{raw_accessor_violations:?}"
    );
    assert!(
        violations
            .iter()
            .any(|row| row.contains("function_fragments/replay/validation.rs:1:"))
    );
    assert!(raw_accessor_violations[0].contains("production.rs:3:"));
}

#[test]
fn selection_cannot_reach_the_forms_its_plan_was_prepared_from() {
    const ABSTRACT: &str =
        "source-rust/subsystems/compiler/psi-to-code/representations/abstract-operations";
    for (dependency, kind, permitted) in [
        (ABSTRACT, None, false),
        (
            "source-rust/subsystems/compiler/psi-to-code/representations/abstract-operations/optimization-unit",
            None,
            false,
        ),
        (
            "source-rust/subsystems/compiler/psi-to-code/representations/abstract-operations/optimization-unit-semantics",
            None,
            false,
        ),
        (
            "source-rust/subsystems/compiler/psi/artifact/codec",
            None,
            false,
        ),
        // Tests may build a plan the way stage 02 does.
        (ABSTRACT, Some("dev"), true),
        (
            "source-rust/subsystems/compiler/psi-to-code/representations/target-operations/legalized-operations",
            None,
            true,
        ),
        (
            "source-rust/subsystems/compiler/psi-to-code/representations/operation-operands",
            None,
            true,
        ),
    ] {
        let metadata = Metadata {
            workspace_root: "/repo".to_owned(),
            packages: vec![pkg(
                "selection",
                native_stages::INSTRUCTION_SELECTION,
                &[("dependency", dependency, kind)],
            )],
        };
        let violations = forbidden_dependency_violations(&metadata, &forbidden_rules())
            .expect("fixture paths belong to the test workspace");
        assert_eq!(
            violations.is_empty(),
            permitted,
            "selection -> {dependency} ({kind:?}): {violations:?}"
        );
    }
}

#[test]
fn streams_tokens_without_importing_the_other_operation() {
    for (owner, input, forbidden) in [
        (
            FRONTEND_OPERATIONS[0],
            linear_pipeline::FRONTEND[2],
            FRONTEND_OPERATIONS[1],
        ),
        (
            FRONTEND_OPERATIONS[1],
            linear_pipeline::FRONTEND[2],
            FRONTEND_OPERATIONS[0],
        ),
        (
            "source-rust/subsystems/compiler/source-to-psi/representations/lowered-program",
            "source-rust/subsystems/compiler/foundation/semantic-records",
            PSI_FACADE,
        ),
    ] {
        for (dependency, kind, permitted) in [
            (input, None, true),
            (forbidden, None, false),
            (forbidden, Some("dev"), true),
        ] {
            let metadata = Metadata {
                workspace_root: "/repo".into(),
                packages: vec![pkg("consumer", owner, &[("input", dependency, kind)])],
            };
            let violations =
                forbidden_dependency_violations(&metadata, &forbidden_rules()).unwrap();
            assert_eq!(
                violations.is_empty(),
                permitted,
                "{owner} -> {dependency}: {violations:?}"
            );
        }
    }
}

#[test]
fn native_consumers_can_read_build_accounting_but_cannot_run_the_project_build() {
    let evaluation = "source-rust/subsystems/compiler/build/evaluation";
    assert!(under(
        "source-rust/subsystems/compiler/build/model",
        PERMITTED_OWNERS
    ));
    assert!(!under(evaluation, PERMITTED_OWNERS));
    assert!(!under(&format!("{evaluation}/result"), PERMITTED_OWNERS));
}

#[test]
fn rejects_source_tree_dependency_behind_native_compiler() {
    let metadata = Metadata {
        workspace_root: "/repo".to_owned(),
        packages: vec![
            pkg(
                "native-compiler",
                NATIVE_ROOT,
                &[(
                    "effects",
                    "source-rust/subsystems/compiler/psi-to-code/representations/operation-evidence",
                    None,
                )],
            ),
            pkg(
                "effects",
                "source-rust/subsystems/compiler/psi-to-code/representations/operation-evidence",
                &[(
                    "typed-trees",
                    "source-rust/subsystems/compiler/source-to-psi/representations/typed-trees",
                    None,
                )],
            ),
            pkg(
                "typed-trees",
                "source-rust/subsystems/compiler/source-to-psi/representations/typed-trees",
                &[],
            ),
        ],
    };
    let violations = dependency_violations(&metadata, NATIVE_ROOT, PERMITTED_OWNERS).unwrap();
    assert_eq!(violations.len(), 1);
    assert!(violations[0].contains("native-compiler -> effects -> typed-trees"));
}

#[test]
fn neither_pipeline_can_reenter_the_other_through_shared_dependencies() {
    let source = "source-rust/subsystems/compiler/source-to-psi";
    let psi = "source-rust/subsystems/compiler/psi";
    let native = native_stages::DRIVER;
    let metadata = Metadata {
        workspace_root: "/repo".into(),
        packages: vec![
            pkg(
                "source",
                source,
                &[("shared", "shared/source", Some("build"))],
            ),
            pkg(
                "psi",
                psi,
                &[
                    ("shared", "shared/psi", None),
                    ("native", native, Some("dev")),
                ],
            ),
            pkg(
                "native",
                native,
                &[
                    ("shared", "shared/native", None),
                    ("source", source, Some("dev")),
                ],
            ),
            pkg("from-source", "shared/source", &[("native", native, None)]),
            pkg("from-psi", "shared/psi", &[("source", source, None)]),
            pkg("from-native", "shared/native", &[("source", source, None)]),
        ],
    };
    let violations = pipeline_dependency_violations(&metadata).unwrap();
    for chain in [
        "source -> from-source -> native",
        "psi -> from-psi -> source",
        "native -> from-native -> source",
        "psi -> native: a source or Psi test",
    ] {
        assert!(
            violations.iter().any(|message| message.contains(chain)),
            "{violations:?}"
        );
    }
    assert_eq!(violations.len(), 4);
}

#[test]
fn published_target_providers_cannot_reenter_source_compilation() {
    let mut metadata = Metadata {
        workspace_root: "/repo".into(),
        packages: vec![
            pkg("source", SOURCE_COMPILER, &[]),
            pkg("psi", "source-rust/subsystems/compiler/psi", &[]),
            pkg(
                "demand",
                NATIVE_PROVIDER_DEMAND,
                &[("published", SOURCE_PROVIDER_PUBLICATION, None)],
            ),
            pkg("published", SOURCE_PROVIDER_PUBLICATION, &[]),
        ],
    };
    assert!(
        pipeline_dependency_violations(&metadata)
            .unwrap()
            .is_empty()
    );
    metadata.packages[3] = pkg(
        "published",
        SOURCE_PROVIDER_PUBLICATION,
        &[("source", SOURCE_COMPILER, None)],
    );
    let violations = pipeline_dependency_violations(&metadata).unwrap();
    assert_eq!(violations.len(), 1, "{violations:?}");
    assert!(violations[0].contains("demand -> published -> source"));
}

#[test]
fn psi_record_readers_do_not_reach_project_build_or_the_compiler_facade() {
    let build = "source-rust/subsystems/compiler/build/model";
    let native = native_stages::DRIVER;
    let codec = format!("{PSI_ARTIFACT}/codec");
    let providers = format!("{PSI_EXECUTION_INPUTS}/providers");
    let predicates = format!("{PSI_SEMANTICS}/closed-predicates");
    let helper = "shared/helper";
    for owner in [
        codec.as_str(),
        providers.as_str(),
        predicates.as_str(),
        NUMERICS,
    ] {
        let metadata = Metadata {
            workspace_root: "/repo".into(),
            packages: vec![
                pkg("psi", PSI_RECORDS, &[]),
                pkg(
                    "reader",
                    owner,
                    &[("helper", helper, None), ("native", native, Some("dev"))],
                ),
                pkg(
                    "helper",
                    helper,
                    &[
                        ("facade", PRODUCT_COORDINATOR, None),
                        ("receipts", build, Some("build")),
                        ("source", SOURCE_COMPILER, None),
                    ],
                ),
                pkg("facade", PRODUCT_COORDINATOR, &[]),
                pkg("receipts", build, &[]),
                pkg("source", SOURCE_COMPILER, &[]),
                pkg("native", native, &[]),
            ],
        };
        let violations = pipeline_dependency_violations(&metadata).unwrap();
        for chain in [
            "reader -> helper -> facade",
            "reader -> helper -> receipts",
            "reader -> helper -> source",
            "reader -> native: a source or Psi test",
        ] {
            assert!(
                violations.iter().any(|row| row.contains(chain)),
                "{owner}: {violations:?}"
            );
        }
        assert_eq!(violations.len(), 4, "{owner}: {violations:?}");
    }
}

#[test]
fn psi_program_records_cannot_import_their_readers() {
    let codec = format!("{PSI_ARTIFACT}/codec");
    let entry = format!("{PSI_EXECUTION_INPUTS}/entry-memory");
    let mut metadata = Metadata {
        workspace_root: "/repo".into(),
        packages: vec![
            pkg("psi", PSI_RECORDS, &[]),
            pkg("codec", &codec, &[("psi", PSI_RECORDS, None)]),
            pkg(
                "entry-memory",
                &entry,
                &[("psi", PSI_RECORDS, None), ("codec", &codec, None)],
            ),
            pkg("source", SOURCE_COMPILER, &[]),
            pkg("native", native_stages::DRIVER, &[]),
            pkg("helper", "shared/helper", &[("codec", &codec, None)]),
        ],
    };
    assert!(
        pipeline_dependency_violations(&metadata)
            .unwrap()
            .is_empty()
    );
    metadata.packages[0] = pkg(
        "psi",
        PSI_RECORDS,
        &[
            ("helper", "shared/helper", None),
            ("entry-memory", &entry, Some("dev")),
        ],
    );
    let violations = pipeline_dependency_violations(&metadata).unwrap();
    assert_eq!(violations.len(), 2, "{violations:?}");
    assert!(
        violations
            .iter()
            .any(|row| row.contains("psi -> helper -> codec"))
    );
    assert!(
        violations
            .iter()
            .any(|row| row.contains("psi -> entry-memory"))
    );

    let records = format!("{PSI_RECORDS}/types/reflection");
    metadata.packages[0] = pkg("psi", PSI_RECORDS, &[]);
    let predicates = format!("{PSI_SEMANTICS}/closed-predicates");
    metadata.packages.push(pkg(
        "predicates",
        &predicates,
        &[("psi", PSI_RECORDS, None)],
    ));
    metadata.packages.push(pkg(
        "reflection",
        &records,
        &[("codec", &codec, None), ("predicates", &predicates, None)],
    ));
    let violations = pipeline_dependency_violations(&metadata).unwrap();
    assert_eq!(violations.len(), 2, "{violations:?}");
    assert!(
        violations
            .iter()
            .any(|row| row.contains("reflection -> codec"))
    );
    assert!(
        violations
            .iter()
            .any(|row| row.contains("reflection -> predicates"))
    );
}

#[test]
fn unreadable_production_source_is_reported_by_both_source_audits() {
    let root = std::env::temp_dir().join(format!(
        "omega-boundary-reads-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos()
    ));
    let compiler = root.join("source-rust/subsystems/compiler");
    let interpreter = root.join("source-rust/subsystems/interpreter");
    fs::create_dir_all(&compiler).unwrap();
    fs::create_dir_all(&interpreter).unwrap();
    let inspect_calls = || call_violations(&root, &["retired"], &[], &[], "retired call");
    let name = "source-rust/subsystems/compiler/input.rs";
    fs::write(root.join(name), "fn ok() {}").unwrap();
    assert!(inspect_calls().is_empty());
    assert!(representation_spelling_violations(&root).is_empty());

    fs::write(root.join(name), [0xff]).unwrap();
    fs::write(interpreter.join("other.rs"), "fn other() { retired(); }").unwrap();
    let calls = inspect_calls();
    let spellings = representation_spelling_violations(&root);
    fs::rename(&interpreter, root.join("outside-audit")).unwrap();
    let missing_owner = representation_spelling_violations(&root);
    fs::remove_dir_all(&root).unwrap();
    assert!(calls.iter().any(|error| error.contains(name)), "{calls:?}");
    assert!(
        calls
            .iter()
            .any(|error| error.contains("other.rs:1: retired call")),
        "{calls:?}"
    );
    assert!(
        spellings.iter().any(|error| error.contains(name)),
        "{spellings:?}"
    );
    assert!(
        missing_owner
            .iter()
            .any(|error| error.starts_with(interpreter.to_string_lossy().as_ref())),
        "{missing_owner:?}"
    );
}

#[test]
fn detects_retired_string_representation_spelling() {
    assert!(line_has_retired_string_representation_spelling(
        r#"if symbol.as_str() == "string" {"#
    ));
    assert!(line_has_retired_string_representation_spelling(
        r#"if name == "string" {"#
    ));
    assert!(line_has_retired_string_representation_spelling(
        r#"matches!(ty.as_str(table), "u8" | "string")"#
    ));
    assert!(!line_has_retired_string_representation_spelling(
        r#"let label = "string";"#
    ));
}

#[test]
fn verified_optimization_input_stays_a_stage_01_to_04_handoff() {
    let rules = forbidden_rules();
    for (owner, permitted) in [
        (linear_pipeline::NATIVE_STAGES[0], true),
        (native_stages::TARGET_LOWERING, true),
        (native_stages::OBJECT_REPLAY, false),
        (native_stages::INSTRUCTION_SELECTION, false),
        (PUBLISHED_RUNTIME_INPUT, false),
        (native_stages::IMAGE_EMISSION, false),
        (native_stages::NATIVE_ARTIFACT, false),
        (native_stages::PRODUCT_PUBLICATION, false),
        (native_stages::DRIVER, false),
    ] {
        let metadata = Metadata {
            workspace_root: "/repo".into(),
            packages: vec![pkg(
                "reader",
                owner,
                &[(
                    "verified-optimization-input",
                    VERIFIED_OPTIMIZATION_INPUT,
                    None,
                )],
            )],
        };
        let violations = forbidden_dependency_violations(&metadata, &rules).unwrap();
        assert_eq!(
            violations.is_empty(),
            permitted,
            "{owner} -> {VERIFIED_OPTIMIZATION_INPUT}: {violations:?}"
        );
    }
}
