use super::*;
#[test]
fn portable_psi_package_edges_are_directional_for_imports_and_build_paths() {
    let root = std::env::temp_dir().join(format!("omega-artifact-edges-{}", std::process::id()));
    let _ = fs::remove_dir_all(&root);
    let compiler = root.join("source/subsystems/compiler");
    let check = |owner: &str, dependency: &str, location: &str, permitted: bool| {
        let package = compiler.join(owner);
        fs::create_dir_all(&package).unwrap();
        let source = package.join("reader.omg");
        let build = package.join("build.omg");
        fs::write(&source, format!("use {{{dependency}}}/records.omg;\n")).unwrap();
        fs::write(&build, build_fixture("consumer", &[location])).unwrap();
        let findings = source_subsystem_violations(&root);
        fs::remove_file(source).unwrap();
        fs::remove_file(build).unwrap();
        if permitted {
            assert!(findings.is_empty(), "{owner} -> {dependency}: {findings:?}");
        } else {
            for file in ["reader.omg:1", "build.omg:1"] {
                assert!(
                    findings
                        .iter()
                        .any(|entry| entry.contains(file) && entry.contains(dependency)),
                    "missing {owner}/{file} -> {dependency}: {findings:?}"
                );
            }
        }
    };
    let linear = "psi/semantics/storage/synchronization/linear";
    check(linear, "sync_model", "../model", true);
    check(
        linear,
        "compiler_foundation",
        "../../../../../foundation",
        false,
    );
    check(
        "psi/semantics/storage/synchronization/unrelated",
        "sync_model",
        "../model",
        false,
    );
    for (consumer, name) in [
        ("descriptors/lifetimes/regions", "descriptor_regions"),
        ("references/views", "psi_semantics_reference_views"),
        (
            "references/resident-references",
            "psi_semantics_resident_references",
        ),
        (
            "structural/projections",
            "psi_semantics_structural_projections",
        ),
    ] {
        let psi = "../".repeat(consumer.split('/').count() + 1);
        let owner = format!("psi/semantics/{consumer}");
        check(
            &owner,
            "psi_access_capabilities",
            &format!("{psi}access/capabilities"),
            true,
        );
        check(
            &owner,
            "compiler_source_to_psi",
            &format!("{psi}../source-to-psi"),
            false,
        );
        check(
            "psi/access/capabilities",
            name,
            &format!("../../semantics/{consumer}"),
            false,
        );
    }
    check(
        "psi/semantics/structural/projections",
        "compiler_foundation",
        "../../../../foundation",
        true,
    );
    check(
        "psi/semantics/structural/projections",
        "psi_semantics_reference_views",
        "../../references/views",
        false,
    );
    check(
        "psi/semantics/descriptors/lifetimes/regions",
        "psi_semantics_reference_views",
        "../../../references/views",
        false,
    );
    check(
        "psi/semantics/references/views",
        "descriptor_regions",
        "../../descriptors/lifetimes/regions",
        false,
    );
    check(
        "psi/semantics/access/ram",
        "psi_access_capabilities",
        "../../../access/capabilities",
        false,
    );
    for (consumer, name) in [
        ("access/ram", "psi_semantics_access_ram"),
        ("descriptors/results-core", "descriptor_results_core"),
    ] {
        let owner = format!("psi/semantics/{consumer}");
        check(&owner, "psi_machine_calls", "../../../machines/calls", true);
        check(
            &owner,
            "compiler_source_to_psi",
            "../../../../source-to-psi",
            false,
        );
        check(
            "psi/machines/calls",
            name,
            &format!("../../semantics/{consumer}"),
            false,
        );
    }
    check(
        "psi/semantics/access/ram",
        "descriptor_results_core",
        "../../descriptors/results-core",
        false,
    );
    check(
        "psi/semantics/descriptors/results-core",
        "psi_semantics_access_ram",
        "../../access/ram",
        false,
    );
    let alpha = "psi-to-code/targets/isa-alpha";
    check(
        alpha,
        "bound_framed_machine",
        "../../representations/bound-framed-machine",
        true,
    );
    check(
        alpha,
        "native_selected_instructions",
        "../../representations/selected-instructions",
        true,
    );
    check(
        alpha,
        "compiler_source_to_psi",
        "../../../source-to-psi",
        false,
    );
    let emitter = "psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/emit_pipeline";
    check(
        emitter,
        "backend_isa_alpha",
        "../../../../targets/isa-alpha",
        true,
    );
    check(
        emitter,
        "native_stage03_frame_protocol",
        "../../../02_allocate/03_selected-instructions-to-bound-framed-machine/frame_planning/frame-protocol",
        false,
    );
    let wire = "psi/artifact/wire";
    let codec = "psi/artifact/codec";
    for owner in [wire, codec] {
        check(
            owner,
            "psi_declaration_encoding",
            "../declaration-encoding",
            true,
        );
        check(owner, "psi_callable_encoding", "../callable-encoding", true);
        check(
            owner,
            "compiler_source_to_psi",
            "../../../source-to-psi",
            false,
        );
        check(owner, "compiler_psi_to_code", "../../../psi-to-code", false);
    }
    check(
        wire,
        "psi_optimization_selections",
        "../optimization-selections",
        true,
    );
    check(codec, "psi_publication_records", "../publication", true);
    for (package, name) in [
        ("identities/applications", "psi_application_identity"),
        ("machines/effect-contracts", "psi_effect_contracts"),
    ] {
        let location = format!("../../{package}");
        check(codec, name, &location, true);
        check(wire, name, &location, false);
        check(
            &format!("psi/{package}"),
            "psi_artifact_codec",
            "../../artifact/codec",
            false,
        );
    }
    check(codec, "psi_artifact_wire", "../wire", true);
    check(wire, "psi_artifact_codec", "../codec", false);
    check(
        codec,
        "psi_optimization_selections",
        "../optimization-selections",
        false,
    );
    check(wire, "psi_publication_records", "../publication", false);
    check(
        "psi/artifact/declaration-encoding",
        "psi_artifact_wire",
        "../wire",
        false,
    );
    check(
        "psi/artifact/publication",
        "psi_callable_encoding",
        "../callable-encoding",
        false,
    );
    let publisher = "source-to-psi/pipeline/03_check/07_checked-program-to-psi";
    let lowering = "source-to-psi/pipeline/02_lower";
    let build = compiler.join("source-to-psi/build.omg");
    fs::create_dir_all(build.parent().unwrap()).unwrap();
    fs::write(
        &build,
        format!(
            "use {{psi_artifact_wire}}/semantic_prefix.omg;\n{}",
            build_fixture(
                "consumer",
                &[
                    "../psi/artifact/wire",
                    "../psi/artifact/codec",
                    "../psi/artifact/callable-encoding"
                ]
            )
        ),
    )
    .unwrap();
    let findings = source_subsystem_violations(&root);
    assert_eq!(findings.len(), 2, "{findings:?}");
    assert!(findings[1].contains("build.omg:4") && findings[1].contains("psi_callable_encoding"));
    assert!(findings[0].contains("build.omg:1") && findings[0].contains("psi_artifact_wire"));
    fs::remove_file(build).unwrap();
    for (package, directory) in [
        ("psi_artifact_wire", "wire"),
        ("psi_artifact_codec", "codec"),
    ] {
        check(
            publisher,
            package,
            &format!("../../../../psi/artifact/{directory}"),
            true,
        );
        check(
            lowering,
            package,
            &format!("../../../psi/artifact/{directory}"),
            false,
        );
    }
    check(
        publisher,
        "psi_declaration_encoding",
        "../../../../psi/artifact/declaration-encoding",
        false,
    );
    let _ = fs::remove_dir_all(&root);
}

#[test]
fn source_subsystem_boundary_rejects_cross_layer_imports_and_accepts_clean_ones() {
    let dir =
        std::env::temp_dir().join(format!("omega-source-boundary-test-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);

    let psi_to_native = dir.join("source/subsystems/compiler/psi-to-code");
    let interpreter = dir.join("source/subsystems/interpreter");
    fs::create_dir_all(&psi_to_native).unwrap();
    fs::create_dir_all(&interpreter).unwrap();

    // Clean imports are accepted.
    fs::write(
        psi_to_native.join("clean.omg"),
        "use {omega}/language/core/numeric/numeric_policy.omg;\n\
         use {compiler_foundation}/check_state.omg as chk;\n",
    )
    .unwrap();
    fs::write(
        interpreter.join("clean.omg"),
        "use {compiler_foundation}/check_state.omg as chk;\n",
    )
    .unwrap();
    let adapter =
        dir.join("source/subsystems/compiler/psi/semantics/storage/synchronization/adapter");
    fs::create_dir_all(&adapter).unwrap();
    fs::write(
        adapter.join("kernel.omg"),
        "use {sync_model}/sync_model.omg as sm;\n",
    )
    .unwrap();
    fs::write(
        adapter.join("build.omg"),
        build_fixture("consumer", &["../model"]),
    )
    .unwrap();
    let source_to_psi = dir.join("source/subsystems/compiler/source-to-psi");
    let parse_batch = source_to_psi.join("driver/parse_source_batch");
    fs::create_dir_all(&parse_batch).unwrap();
    fs::write(
        parse_batch.join("import_advisories.omg"),
        "use {compiler_driver_advisories}/advisories.omg;\n",
    )
    .unwrap();
    fs::write(
        parse_batch.join("batch_paging.omg"),
        "use {omega_diagnostics}/diagnostic.omg;\n",
    )
    .unwrap();
    fs::write(
        parse_batch.join("build.omg"),
        build_fixture(
            "consumer",
            &["../advisories", "../../../../../foundation/diagnostics"],
        ),
    )
    .unwrap();
    let representations = source_to_psi.join("representations");
    fs::create_dir_all(&representations).unwrap();
    fs::write(
        representations.join("layout_fields.omg"),
        "use {compiler_compile_time_fixed_layouts_reflection}/reflection.omg;\n\
         use {compiler_compile_time_fixed_layouts_schema}/schema.omg;\n",
    )
    .unwrap();
    fs::write(
        source_to_psi.join("parser.omg"),
        "use {psi_tokens}/compact.omg as compact;\n\
         use {syntax_trees_text}/storage/relocation.omg;\n",
    )
    .unwrap();
    fs::write(
        source_to_psi.join("clean_sync.omg"),
        "use {sync_model}/sync_model.omg as sm;\n",
    )
    .unwrap();
    fs::write(
        source_to_psi.join("build.omg"),
        build_fixture(
            "consumer",
            &["../psi/semantics/storage/synchronization/model"],
        ),
    )
    .unwrap();
    fs::write(
        source_to_psi.join("arithmetic.omg"),
        "use {stage06_proof_arithmetic}/bounds_and_images.omg as images;\n",
    )
    .unwrap();
    let clean = source_subsystem_violations(&dir);
    assert!(
        clean.is_empty(),
        "expected clean imports to pass: {clean:?}"
    );

    // Forbidden cross-layer import inside psi-to-code is rejected.
    fs::write(
        psi_to_native.join("bad_emit.omg"),
        "use {compiler_source_to_psi}/check.omg as chk;\n\
         use {omega_source}/lexer.omg as lex;\n",
    )
    .unwrap();
    // Forbidden build.omg dependency inside psi-to-code is rejected.
    fs::write(
        psi_to_native.join("build.omg"),
        build_fixture("consumer", &["../source-to-psi"]),
    )
    .unwrap();
    // Forbidden cross-layer import inside interpreter is rejected.
    fs::write(
        interpreter.join("bad_interp.omg"),
        "use {compiler_source_to_psi}/check.omg as chk;\n",
    )
    .unwrap();

    fs::write(
        adapter.join("bad_protocol.omg"),
        "use {omega_source}/lexer.omg as lex;\n",
    )
    .unwrap();
    fs::write(
        interpreter.join("build.omg"),
        build_fixture(
            "consumer",
            &[
                "../compiler/psi/semantics/storage/synchronization/model",
                "../compiler/source-to-psi/representations/tokens",
                "../compiler/source-to-psi/representations/syntax-trees",
                "../compiler/source-to-psi/driver/advisories",
            ],
        ),
    )
    .unwrap();
    fs::write(
        representations.join("bad_driver_import.omg"),
        "use {compiler_driver_advisories}/advisories.omg;\n\
         use {omega_diagnostics}/diagnostic.omg;\n",
    )
    .unwrap();
    let violations = source_subsystem_violations(&dir);
    let _ = fs::remove_dir_all(&dir);

    assert!(
        violations
            .iter()
            .any(|v| v.contains("bad_protocol.omg:1") && v.contains("{omega_source}")),
        "the protocol adapter imported a source layer: {violations:?}"
    );
    assert!(
        violations
            .iter()
            .any(|v| v.contains("interpreter/build.omg:1") && v.contains("sync_model")),
        "the interpreter bypassed the protocol adapter: {violations:?}"
    );
    assert!(
        violations
            .iter()
            .any(|v| v.contains("interpreter/build.omg:2") && v.contains("psi_tokens")),
        "the interpreter imported source tokens: {violations:?}"
    );
    assert!(
        violations.iter().any(|violation| {
            violation.contains("interpreter/build.omg:3") && violation.contains("syntax_trees_text")
        }),
        "the interpreter imported syntax trees: {violations:?}"
    );
    for path in ["interpreter/build.omg:4", "bad_driver_import.omg:1"] {
        assert!(
            violations.iter().any(|violation| {
                violation.contains(path) && violation.contains("compiler_driver_advisories")
            }),
            "expected a forbidden driver advisory dependency at {path} in {violations:?}"
        );
    }
    assert!(
        violations.iter().any(|violation| {
            violation.contains("bad_driver_import.omg:2") && violation.contains("omega_diagnostics")
        }),
        "parse driver diagnostics leaked into representations: {violations:?}"
    );
    assert!(
        violations
            .iter()
            .any(|v| v.contains("bad_emit.omg:1") && v.contains("{compiler_source_to_psi}")),
        "expected psi-to-code -> source-to-psi violation: {violations:?}"
    );
    assert!(
        violations
            .iter()
            .any(|v| v.contains("bad_emit.omg:2") && v.contains("{omega_source}")),
        "expected psi-to-code -> omega_source violation: {violations:?}"
    );
    assert!(
        violations
            .iter()
            .any(|v| v.contains("build.omg:1") && v.contains("compiler_source_to_psi")),
        "expected psi-to-code build.omg violation: {violations:?}"
    );
    assert!(
        violations
            .iter()
            .any(|v| v.contains("bad_interp.omg:1") && v.contains("{compiler_source_to_psi}")),
        "expected interpreter -> source-to-psi violation: {violations:?}"
    );
}

#[test]
fn compiler_cli_and_runtime_boundaries_are_enforced_by_metadata() {
    let rules = forbidden_rules();
    for (owner, dependency, kind, permitted) in [
        (CLI_APPLICATION, INTERPRETER, None, false),
        (CLI_APPLICATION, INTERPRETER, Some("dev"), true),
        (CLI_APPLICATION, RUNTIME_ROOT, None, true),
        (RUNTIME_ROOT, PRODUCT_COORDINATOR, None, false),
        (RUNTIME_ROOT, PROVIDER_ADMISSION, None, false),
    ] {
        let metadata = Metadata {
            workspace_root: "/repo".to_owned(),
            packages: vec![pkg("owner", owner, &[("dep", dependency, kind)])],
        };
        let violations = forbidden_dependency_violations(&metadata, &rules).unwrap();
        assert_eq!(
            violations.is_empty(),
            permitted,
            "{owner} -> {dependency} ({kind:?}): {violations:?}"
        );
    }

    let compiler_with_runtime = Metadata {
        workspace_root: "/repo".to_owned(),
        packages: vec![
            pkg(
                "compiler",
                PRODUCT_COORDINATOR,
                &[
                    ("terminal-interpreter", INTERPRETER, None),
                    ("terminal-runtime", RUNTIME_ROOT, None),
                ],
            ),
            pkg(
                "subcrate",
                "source-rust/subsystems/compiler/source-to-psi",
                &[("terminal-interpreter", INTERPRETER, None)],
            ),
        ],
    };
    let violations = exact_package_forbidden_dependencies(
        &compiler_with_runtime,
        PRODUCT_COORDINATOR,
        &[INTERPRETER, RUNTIME_ROOT],
        "compiler facade does not own runtime",
    )
    .unwrap();
    assert_eq!(
        violations.len(),
        2,
        "expected exact facade violations: {violations:?}"
    );
}

#[test]
fn compiler_psi_allows_default_integer_layouts_and_source_text_only() {
    let dir = std::env::temp_dir().join(format!(
        "omega-boundary-psi-consolidation-{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    let psi_dir = dir.join("source/subsystems/compiler/psi");
    fs::create_dir_all(&psi_dir).unwrap();
    fs::write(
        psi_dir.join("build.omg"),
        build_fixture(
            "consumer",
            &[
                "../../../foundation/source-text",
                "semantics/default-integer-layouts",
                "semantics/module-analyses",
            ],
        ),
    )
    .unwrap();
    fs::write(
        psi_dir.join("clean_psi.omg"),
        "use {omega_source_text}/source_text.omg as st;\n\
         use {psi_default_integer_layouts}/default_integer_layouts.omg as dil;\n\
         use {psi_semantics_module_analyses}/module_analyses.omg as ma;\n",
    )
    .unwrap();
    let clean = source_subsystem_violations(&dir);
    assert!(
        clean.is_empty(),
        "expected clean compiler_psi canonical imports to pass: {clean:?}"
    );

    fs::write(
        psi_dir.join("bad_psi.omg"),
        "use {compiler_source_to_psi}/check.omg as chk;\n\
         use {omega_source}/lexer.omg as lex;\n",
    )
    .unwrap();
    let violations = source_subsystem_violations(&dir);
    let _ = fs::remove_dir_all(&dir);
    assert!(
        violations
            .iter()
            .any(|v| v.contains("bad_psi.omg:1") && v.contains("{compiler_source_to_psi}")),
        "expected compiler_psi -> source-to-psi violation: {violations:?}"
    );
    assert!(
        violations
            .iter()
            .any(|v| v.contains("bad_psi.omg:2") && v.contains("{omega_source}")),
        "expected compiler_psi -> omega_source violation: {violations:?}"
    );
}

#[test]
fn omega_source_allows_foundation_packages_and_rejects_compiler_subsystems() {
    let dir = std::env::temp_dir().join(format!(
        "omega-boundary-source-foundation-test-{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    let source_dir = dir.join("source/subsystems/source");
    fs::create_dir_all(&source_dir).unwrap();
    fs::write(
        source_dir.join("build.omg"),
        build_fixture(
            "consumer",
            &["../../foundation/source-text", "../../foundation/wire"],
        ),
    )
    .unwrap();
    fs::write(
        source_dir.join("clean_source.omg"),
        "use {omega_source_text}/source_text.omg as st;\n\
         use {wire}/codec_bytes.omg as cb;\n",
    )
    .unwrap();
    let clean = source_subsystem_violations(&dir);
    assert!(
        clean.is_empty(),
        "expected clean omega_source foundation imports to pass: {clean:?}"
    );

    fs::write(
        source_dir.join("bad_source.omg"),
        "use {compiler_psi}/psi.omg;\n\
         use {omega_interpreter}/psi_wire.omg;\n",
    )
    .unwrap();
    let violations = source_subsystem_violations(&dir);
    let _ = fs::remove_dir_all(&dir);
    assert!(
        violations
            .iter()
            .any(|v| v.contains("bad_source.omg:1") && v.contains("{compiler_psi}")),
        "expected omega_source -> compiler_psi violation: {violations:?}"
    );
    assert!(
        violations
            .iter()
            .any(|v| v.contains("bad_source.omg:2") && v.contains("{omega_interpreter}")),
        "expected omega_source -> omega_interpreter violation: {violations:?}"
    );
}

#[test]
fn compiler_facade_allows_canonical_orchestration_and_forbids_interpreter_and_pm() {
    let dir = std::env::temp_dir().join(format!(
        "omega-boundary-compiler-facade-test-{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    let facade_dir = dir.join("source/subsystems/compiler/facade");
    let planner_dir = dir.join("source/subsystems/compiler/build/manifest-planner");
    let codec_dir = dir.join("source/subsystems/compiler/psi/artifact/codec");
    let target_dir = dir.join("source/subsystems/compiler/psi-to-code/targets/target");
    let saved_native_dir =
        dir.join("source/subsystems/compiler/psi-to-code/driver/saved_psi_to_native");
    for directory in [
        &facade_dir,
        &planner_dir,
        &codec_dir,
        &target_dir,
        &saved_native_dir,
    ] {
        fs::create_dir_all(directory).unwrap();
    }
    fs::write(
        planner_dir.join("build.omg"),
        build_fixture("compiler_build_manifest_planner", &[]),
    )
    .unwrap();
    fs::write(planner_dir.join("manifest_planner.omg"), "").unwrap();
    fs::write(
        codec_dir.join("build.omg"),
        build_fixture("psi_artifact_codec", &[]),
    )
    .unwrap();
    fs::write(codec_dir.join("closed_module.omg"), "").unwrap();
    fs::write(
        target_dir.join("build.omg"),
        build_fixture("backend_target", &[]),
    )
    .unwrap();
    fs::write(target_dir.join("target_profile.omg"), "").unwrap();
    fs::write(
        saved_native_dir.join("build.omg"),
        build_fixture("native_driver_saved_psi_to_native", &[]),
    )
    .unwrap();
    fs::write(saved_native_dir.join("saved_psi_to_native.omg"), "").unwrap();

    fs::write(
        facade_dir.join("build.omg"),
        build_fixture(
            "compiler_facade",
            &[
                "../build/manifest-planner",
                "../psi/artifact/codec",
                "../psi-to-code/targets/target",
                "../psi-to-code/driver/saved_psi_to_native",
            ],
        ),
    )
    .unwrap();
    fs::write(
        facade_dir.join("compiler.omg"),
        "use {compiler_build_manifest_planner}/manifest_planner.omg;\n\
         use {psi_artifact_codec}/closed_module.omg;\n\
         use {backend_target}/target_profile.omg;\n\
         use {native_driver_saved_psi_to_native}/saved_psi_to_native.omg;\n",
    )
    .unwrap();
    let clean = source_subsystem_violations(&dir);
    assert!(
        clean.is_empty(),
        "expected clean compiler/facade canonical orchestration imports to pass: {clean:?}"
    );

    fs::write(
        facade_dir.join("bad_facade.omg"),
        "use {omega_interpreter}/engine.omg;\n\
         use {omega_package_manager}/package_manager_envelope.omg;\n",
    )
    .unwrap();
    let violations = source_subsystem_violations(&dir);
    let _ = fs::remove_dir_all(&dir);
    assert!(
        violations
            .iter()
            .any(|v| v.contains("bad_facade.omg:1") && v.contains("{omega_interpreter}")),
        "expected compiler/facade -> omega_interpreter violation: {violations:?}"
    );
    assert!(
        violations
            .iter()
            .any(|v| v.contains("bad_facade.omg:2") && v.contains("{omega_package_manager}")),
        "expected compiler/facade -> omega_package_manager violation: {violations:?}"
    );
}

#[test]
fn interpreter_facade_allows_canonical_subpackages_and_forbids_compiler_and_source() {
    let dir = std::env::temp_dir().join(format!(
        "omega-boundary-interpreter-facade-test-{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    let facade_dir = dir.join("source/subsystems/interpreter/facade");
    let funding_dir =
        dir.join("source/subsystems/interpreter/instructions/execution/activation-funding");
    let vm_dir = dir.join("source/subsystems/interpreter/instructions/execution/vm-and-processor");
    let embed_dir = dir.join("source/subsystems/interpreter/embedding/instance-and-program");
    for directory in [&facade_dir, &funding_dir, &vm_dir, &embed_dir] {
        fs::create_dir_all(directory).unwrap();
    }
    fs::write(
        funding_dir.join("build.omg"),
        build_fixture("interpreter_activation_funding", &[]),
    )
    .unwrap();
    fs::write(funding_dir.join("activation_funding.omg"), "").unwrap();
    fs::write(
        vm_dir.join("build.omg"),
        build_fixture("interpreter_vm_and_processor", &[]),
    )
    .unwrap();
    fs::write(vm_dir.join("vm_dispatch.omg"), "").unwrap();
    fs::write(
        embed_dir.join("build.omg"),
        build_fixture("interpreter_embedding_instance_and_program", &[]),
    )
    .unwrap();
    fs::write(embed_dir.join("program_facade.omg"), "").unwrap();

    fs::write(
        facade_dir.join("build.omg"),
        build_fixture(
            "interpreter_facade",
            &[
                "../instructions/execution/activation-funding",
                "../instructions/execution/vm-and-processor",
                "../embedding/instance-and-program",
            ],
        ),
    )
    .unwrap();
    fs::write(
        facade_dir.join("interpreter.omg"),
        "use {interpreter_activation_funding}/activation_funding.omg;\n\
         use {interpreter_vm_and_processor}/vm_dispatch.omg;\n\
         use {interpreter_embedding_instance_and_program}/program_facade.omg;\n",
    )
    .unwrap();
    let clean = source_subsystem_violations(&dir);
    assert!(
        clean.is_empty(),
        "expected clean interpreter/facade canonical subpackage imports to pass: {clean:?}"
    );

    fs::write(
        facade_dir.join("bad_facade.omg"),
        "use {omega_source}/lexer.omg;\n\
         use {compiler_psi_to_code}/psi_to_code_envelope.omg;\n",
    )
    .unwrap();
    let violations = source_subsystem_violations(&dir);
    let _ = fs::remove_dir_all(&dir);
    assert!(
        violations
            .iter()
            .any(|v| v.contains("bad_facade.omg:1") && v.contains("{omega_source}")),
        "expected interpreter/facade -> omega_source violation: {violations:?}"
    );
    assert!(
        violations
            .iter()
            .any(|v| v.contains("bad_facade.omg:2") && v.contains("{compiler_psi_to_code}")),
        "expected interpreter/facade -> compiler_psi_to_code violation: {violations:?}"
    );
}

#[test]
fn psi_dataflow_and_cells_verifier_allows_canonical_semantics_and_forbids_external() {
    let dir = std::env::temp_dir().join(format!(
        "omega-boundary-psi-dataflow-cells-verifier-test-{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    let verifier_dir =
        dir.join("source/subsystems/compiler/psi/semantics/verifiers/dataflow_and_cells_verifier");
    let dataflow_dir =
        dir.join("source/subsystems/compiler/psi/semantics/descriptors/dataflow/engine");
    let cells_dir = dir.join(
        "source/subsystems/compiler/psi/semantics/storage/synchronization/private_cells/engine",
    );
    let spin_dir = dir
        .join("source/subsystems/compiler/psi/semantics/storage/synchronization/spin/conditions");
    for directory in [&verifier_dir, &dataflow_dir, &cells_dir, &spin_dir] {
        fs::create_dir_all(directory).unwrap();
    }
    fs::write(
        dataflow_dir.join("build.omg"),
        build_fixture("psi_descriptor_dataflow_engine", &[]),
    )
    .unwrap();
    fs::write(dataflow_dir.join("engine_dispatch.omg"), "").unwrap();
    fs::write(
        cells_dir.join("build.omg"),
        build_fixture("private_cells_engine", &[]),
    )
    .unwrap();
    fs::write(cells_dir.join("private_cells_engine.omg"), "").unwrap();
    fs::write(
        spin_dir.join("build.omg"),
        build_fixture("spin_conditions", &[]),
    )
    .unwrap();
    fs::write(spin_dir.join("spin_conditions.omg"), "").unwrap();

    fs::write(
        verifier_dir.join("build.omg"),
        build_fixture(
            "psi_dataflow_and_cells_verifier",
            &[
                "../../descriptors/dataflow/engine",
                "../../storage/synchronization/private_cells/engine",
                "../../storage/synchronization/spin/conditions",
            ],
        ),
    )
    .unwrap();
    fs::write(
        verifier_dir.join("dataflow_and_cells_verifier.omg"),
        "use {psi_descriptor_dataflow_engine}/engine_dispatch.omg;\n\
         use {private_cells_engine}/private_cells_engine.omg;\n\
         use {spin_conditions}/spin_conditions.omg;\n",
    )
    .unwrap();
    let clean = source_subsystem_violations(&dir);
    assert!(
        clean.is_empty(),
        "expected clean psi/semantics/dataflow_and_cells_verifier canonical imports to pass: {clean:?}"
    );

    fs::write(
        verifier_dir.join("bad_verifier.omg"),
        "use {omega_source}/lexer.omg;\n\
         use {omega_interpreter}/interpreter.omg;\n",
    )
    .unwrap();
    let violations = source_subsystem_violations(&dir);
    let _ = fs::remove_dir_all(&dir);
    assert!(
        violations
            .iter()
            .any(|v| v.contains("bad_verifier.omg:1") && v.contains("{omega_source}")),
        "expected dataflow_and_cells_verifier -> omega_source violation: {violations:?}"
    );
    assert!(
        violations
            .iter()
            .any(|v| v.contains("bad_verifier.omg:2") && v.contains("{omega_interpreter}")),
        "expected dataflow_and_cells_verifier -> omega_interpreter violation: {violations:?}"
    );
}

#[test]
fn psi_callables_packages_and_content_verifier_composes_semantics_and_forbids_umbrella_or_other_subsystems()
 {
    let dir = std::env::temp_dir().join(format!(
        "omega-boundary-psi-callables-packages-content-verifier-test-{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    let verifier_dir = dir.join(
        "source/subsystems/compiler/psi/semantics/verifiers/callables_packages_and_content_verifier",
    );
    let envelopes_dir =
        dir.join("source/subsystems/compiler/psi/semantics/invocations/callable-envelopes");
    let packages_dir = dir.join("source/subsystems/compiler/psi/semantics/supply/packages");
    let closed_reach_dir =
        dir.join("source/subsystems/compiler/psi/semantics/proofs/claims/closed-reach");
    for directory in [
        &verifier_dir,
        &envelopes_dir,
        &packages_dir,
        &closed_reach_dir,
    ] {
        fs::create_dir_all(directory).unwrap();
    }
    fs::write(
        envelopes_dir.join("build.omg"),
        build_fixture("callable_envelopes", &[]),
    )
    .unwrap();
    fs::write(envelopes_dir.join("callable_envelopes.omg"), "").unwrap();
    fs::write(
        packages_dir.join("build.omg"),
        build_fixture("packages", &[]),
    )
    .unwrap();
    fs::write(packages_dir.join("packages.omg"), "").unwrap();
    fs::write(
        closed_reach_dir.join("build.omg"),
        build_fixture("closed_reach", &[]),
    )
    .unwrap();
    fs::write(closed_reach_dir.join("closed_reach.omg"), "").unwrap();

    fs::write(
        verifier_dir.join("build.omg"),
        build_fixture(
            "psi_callables_packages_and_content_verifier",
            &[
                "../../invocations/callable-envelopes",
                "../../supply/packages",
                "../../proofs/claims/closed-reach",
            ],
        ),
    )
    .unwrap();
    fs::write(
        verifier_dir.join("callables_packages_and_content_verifier.omg"),
        "use {callable_envelopes}/callable_envelopes.omg;\n\
         use {packages}/packages.omg;\n\
         use {closed_reach}/closed_reach.omg;\n",
    )
    .unwrap();
    let clean = source_subsystem_violations(&dir);
    assert!(
        clean.is_empty(),
        "expected clean psi semantics verifier canonical subpackage imports to pass: {clean:?}"
    );

    fs::write(
        verifier_dir.join("bad_verifier.omg"),
        "use {compiler_psi_to_code}/psi_to_code_envelope.omg;\n\
         use {omega_interpreter}/interpreter.omg;\n",
    )
    .unwrap();
    let violations = source_subsystem_violations(&dir);
    let _ = fs::remove_dir_all(&dir);
    assert!(
        violations
            .iter()
            .any(|v| v.contains("bad_verifier.omg:1") && v.contains("{compiler_psi_to_code}")),
        "expected psi verifier -> compiler_psi_to_code violation: {violations:?}"
    );
    assert!(
        violations
            .iter()
            .any(|v| v.contains("bad_verifier.omg:2") && v.contains("{omega_interpreter}")),
        "expected psi verifier -> omega_interpreter violation: {violations:?}"
    );
}
