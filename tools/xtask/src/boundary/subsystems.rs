use super::{source_graph, source_packages, source_pipeline, under};
use std::path::Path;
/// Allowed package dependencies for each Omega-written subsystem under `source/subsystems/`.
/// Keeps `source/`'s layered DAG acyclic and enforces the same Psi/source firewall as `source-rust/`.
pub(super) const SOURCE_SUBSYSTEM_RULES: &[(&str, &[&str], &str)] = &[
    (
        "source/subsystems/compiler/facade",
        &[
            "omega",
            "wire",
            "compiler_build_manifest_planner",
            "build_inputs",
            "psi_artifact_codec",
            "psi_artifact_wire",
            "psi_publication_records",
            "backend_target",
            "native_driver_saved_psi_to_native",
        ],
        "the compiler facade orchestrates build planning, Psi inspection, and native compilation without depending on the interpreter or package manager",
    ),
    (
        "source/subsystems/compiler/build",
        &[
            "omega",
            "wire",
            "omega_record_storage",
            "omega_source_text",
            "compiler_foundation",
        ],
        "Build may depend on Build packages, foundation data and declared input contracts",
    ),
    (
        "source/subsystems/source",
        &["omega", "omega_source_text", "wire"],
        "omega_source must not depend on compiler, interpreter, or package-manager subsystems",
    ),
    (
        "source/subsystems/compiler/foundation",
        &[
            "omega",
            "wire",
            "compiler_checked_output",
            "compiler_hash_table",
        ],
        "compiler_foundation must not depend on omega_source, source-to-psi, psi-to-code, or interpreter",
    ),
    (
        "source/subsystems/compiler/math-kernel",
        &["omega", "compiler_foundation"],
        "compiler_math_kernel may only depend on omega and compiler_foundation",
    ),
    // The hosted wire package consumes declaration codecs and optimization
    // selections. Only the enclosing artifact codec consumes publication
    // records and wire together. Neither layer can depend on its callers.
    (
        "source/subsystems/compiler/psi/artifact/wire",
        &[
            "omega",
            "wire",
            "psi_optimization_selections",
            "psi_callable_encoding",
            "psi_declaration_encoding",
        ],
        "artifact wire may only read portable wire, selection, encoding and registered schema inputs",
    ),
    (
        "source/subsystems/compiler/psi/artifact/codec",
        &[
            "omega",
            "wire",
            "omega_source_text",
            "omega_record_storage",
            "psi_application_identity",
            "psi_effect_contracts",
            "psi_publication_records",
            "psi_callable_encoding",
            "psi_declaration_encoding",
            "psi_artifact_wire",
        ],
        "the artifact codec must stay below its source and execution consumers",
    ),
    // Analyses consume the same loan policy independently. Structural
    // projections also use the foundation integer carriers for index bounds.
    (
        "source/subsystems/compiler/psi/access/capabilities",
        &["omega"],
        "access capabilities must remain independent of their analysis consumers",
    ),
    (
        "source/subsystems/compiler/psi/semantics/descriptors/lifetimes/regions",
        &["omega", "psi_access_capabilities"],
        "descriptor regions may only depend on omega and access capabilities",
    ),
    (
        "source/subsystems/compiler/psi/semantics/references/views",
        &["omega", "psi_access_capabilities"],
        "reference views may only depend on omega and access capabilities",
    ),
    (
        "source/subsystems/compiler/psi/semantics/references/resident-references",
        &["omega", "psi_access_capabilities"],
        "resident references may only depend on omega and access capabilities",
    ),
    (
        "source/subsystems/compiler/psi/semantics/structural/projections",
        &["omega", "compiler_foundation", "psi_access_capabilities"],
        "structural projections may only depend on omega, compiler foundation and access capabilities",
    ),
    // Invocation owners belong to machines. Descriptor and access analyses
    // consume them independently and cannot depend on one another.
    (
        "source/subsystems/compiler/psi/machines/calls",
        &["omega"],
        "machine calls must remain independent of their analysis consumers",
    ),
    (
        "source/subsystems/compiler/psi/semantics/descriptors/results-core",
        &["omega", "psi_machine_calls"],
        "descriptor results may only depend on omega and machine calls",
    ),
    (
        "source/subsystems/compiler/psi/semantics/access/ram",
        &["omega", "psi_machine_calls"],
        "access RAM may only depend on omega and machine calls",
    ),
    // Only these two Psi packages consume the portable protocol model.
    // Match them before the enclosing Psi subsystem.
    (
        "source/subsystems/compiler/psi/semantics/storage/synchronization/adapter",
        &["omega", "sync_model"],
        "the synchronization adapter may only depend on omega and the portable protocol model",
    ),
    (
        "source/subsystems/compiler/psi/semantics/storage/synchronization/linear",
        &["omega", "sync_model"],
        "the linear synchronization verifier may only depend on omega and the portable protocol model",
    ),
    (
        "source/subsystems/compiler/psi/artifact/callable-encoding",
        &[
            "omega",
            "wire",
            "psi_callable_encoding_catalogs",
            "psi_callable_encoding_evidence_signatures",
            "psi_callable_encoding_reach_and_proof_declarations",
        ],
        "callable-encoding may only depend on omega, wire, and its own child subpackages",
    ),
    (
        "source/subsystems/compiler/psi/artifact/declaration-encoding",
        &[
            "omega",
            "wire",
            "psi_declaration_encoding_order_and_domains",
            "psi_declaration_encoding_term_tables_and_access",
        ],
        "declaration-encoding may only depend on omega, wire, and its own child subpackages",
    ),
    (
        "source/subsystems/compiler/psi/identities/applications",
        &[
            "omega",
            "wire",
            "psi_application_identity_const_and_framing",
            "psi_application_identity_display_and_package_apps",
            "psi_application_identity_type_identity_grammar",
            "psi_application_identity_type_identity_index",
        ],
        "application identities may only depend on omega, wire, and its own child subpackages",
    ),
    (
        "source/subsystems/compiler/psi",
        &[
            "omega",
            "wire",
            "omega_arena",
            "omega_bignum",
            "omega_source_text",
            "omega_record_storage",
            "omega_diagnostics",
            "compiler_foundation",
            "psi_default_integer_layouts",
            "psi_semantics_module_analyses",
        ],
        "portable Psi packages must not depend on omega_source, source-to-psi, psi-to-code, or interpreter",
    ),
    // The parse driver also encodes the keys of its captured source inputs.
    (
        "source/subsystems/compiler/source-to-psi/driver/parse_source_batch",
        &[
            "omega",
            "compiler_driver_advisories",
            "compiler_driver_parsed_files",
            "omega_diagnostics",
            "syntax_trees_text",
            "wire",
        ],
        "the parse batch driver requires its declared source inputs, syntax trees, store, wire, advisories or diagnostics",
    ),
    // Only checked publication imports the artifact writer in source-to-psi.
    (
        "source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi",
        &[
            "omega",
            "compiler_foundation",
            "compiler_psi",
            "source_admission",
            "psi_artifact_wire",
            "psi_artifact_codec",
        ],
        "checked publication consumes checked Psi and the portable artifact writer",
    ),
    (
        "source/subsystems/compiler/source-to-psi",
        &[
            "omega",
            "system",
            "hardware",
            "wire",
            "omega_source_text",
            "omega_source",
            "compiler_foundation",
            "compiler_math_kernel",
            "compiler_compile_time_fixed_layouts_reflection",
            "compiler_compile_time_fixed_layouts_schema",
            "compiler_psi",
            "sync_model",
            "stage06_proof_arithmetic",
            "omega_bignum",
            "source_admission",
            "source_declarations",
            "psi_tokens",
            "syntax_trees_text",
        ],
        "compiler_source_to_psi must not depend on psi-to-code or interpreter",
    ),
    (
        "source/subsystems/compiler/psi-to-code",
        &[
            "omega",
            "wire",
            "omega_arena",
            "omega_bignum",
            "omega_source_text",
            "omega_record_storage",
            "omega_diagnostics",
            "compiler_foundation",
            "compiler_psi",
            "psi_program_identity",
            "backend_target",
            "backend_register_model",
            "backend_calling_conventions",
            "backend_target_x86_64",
            "backend_target_aarch64",
            "backend_x86_64_encoding",
            "backend_isa_x86_64",
            "backend_isa_aarch64",
            "backend_isa_alpha",
            "native_selected_instructions",
            "bound_framed_machine",
            "selected_instruction_operations",
            "selected_aegraph_dp_extract",
            "allocate_ipra",
            "frame_admission",
            "native_encoding_admission",
            "backend_target_abi_driver",
            "backend_target_layout",
            "native_intrinsics",
            "optimization_core",
            "operation_evidence",
            "image_macho",
            "image_pe",
            "native_image",
            "native_image_elf",
            "backend_wasm",
        ],
        "compiler_psi_to_code must not depend on omega_source, compiler_source_to_psi, or interpreter",
    ),
    (
        "source/subsystems/interpreter",
        &[
            "omega",
            "wire",
            "compiler_foundation",
            "compiler_psi",
            "omega_bignum",
            "interpreter_byte_sequences",
            "interpreter_memory_extents",
            "interpreter_storage_access",
            "interpreter_host_numerics",
            "interpreter_numeric_imports",
            "interpreter_atomics_and_call_args",
        ],
        "omega_interpreter must not depend on omega_source, compiler_source_to_psi, or compiler_psi_to_code",
    ),
    (
        "source/subsystems/package-manager",
        &[
            "omega",
            "wire",
            "compiler_foundation",
            "omega_source",
            "package_manager_local_capture_policy_and_identity",
            "package_manager_lockfile_primitives",
            "package_manager_review_build_session",
            "package_manager_review_compare",
            "package_manager_review_inspect",
            "package_manager_subject_text_framing",
            "package_manager_transaction_review_and_state",
            "package_review_decision",
            "pm_dependency_declarations_edit",
            "pm_dependency_graph_reconcile",
            "pm_lockfile_compilation_text",
            "pm_lockfile_decisions",
            "pm_lockfile_target_and_acceptance",
            "pm_lockfile_text_and_framing",
            "pm_project_services_and_command_state",
            "pm_publication_transaction",
            "source_acquisition_selection",
        ],
        "omega_package_manager must not depend on compiler pipelines or interpreter",
    ),
];

// A build root can register these exact input paths for its consumers.
// A registration grants no import to the root or other stages.
const BUILD_ONLY_REGISTRATIONS: &[(&str, &[&str])] = &[
    (
        "source/subsystems/compiler/source-to-psi/build.omg",
        &[
            "source/subsystems/compiler/psi/artifact/wire",
            "source/subsystems/compiler/psi/artifact/codec",
            "source/subsystems/source/lexer-literals",
            "source/subsystems/compiler/psi/semantics/proofs/bounded/integer_rules/arithmetic/integer_bounds_and_open_terms",
        ],
    ),
    // The provider fixture reads WriteResult::next_pos from the target
    // spelling writer. No stage module imports foundation/wire.
    (
        "source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/build.omg",
        &["source/foundation/wire"],
    ),
];

// The source driver shares a package with its implementation. A package-wide
// grant would also expose the parser and every numbered source stage.
fn facade_driver(owner: &str, provider: &str, name: &str, imported: Option<&str>) -> bool {
    if owner != "source/subsystems/compiler/facade" {
        return false;
    }
    match (provider, name) {
        ("source/subsystems/compiler/source-to-psi", "compiler_source_to_psi") => imported
            .is_none_or(|path| {
                matches!(
                    path,
                    "driver/source_batch/inspection.omg"
                        | "driver/source_batch/complexity.omg"
                        | "driver/source_batch/machine_selection.omg"
                        | "driver/source_batch/parse_diagnostics.omg"
                        | "driver/source_batch/source_declarations.omg"
                        | "driver/source_batch/source_imports.omg"
                        | "driver/source_batch/build_edit.omg"
                        | "driver/source_batch/entry/installed_publication.omg"
                        | "driver/source_batch/entry/build_publication.omg"
                        | "driver/source_batch/entry/test_entry.omg"
                        | "driver/source_batch/multi_file_compile.omg"
                )
            }),
        (
            "source/subsystems/compiler/psi-to-code/driver/alpha_native_pipeline",
            "alpha_native_pipeline",
        ) => imported.is_none_or(|path| path == "alpha_native_pipeline.omg"),
        _ => false,
    }
}

#[test]
fn facade_driver_grants_require_the_public_file_and_its_owning_package() {
    let facade = "source/subsystems/compiler/facade";
    let source = "source/subsystems/compiler/source-to-psi";
    let native = "source/subsystems/compiler/psi-to-code/driver/alpha_native_pipeline";
    let name = "compiler_source_to_psi";
    assert!(facade_driver(facade, source, name, None));
    assert!(facade_driver(
        facade,
        source,
        name,
        Some("driver/source_batch/inspection.omg")
    ));
    assert!(facade_driver(
        facade,
        native,
        "alpha_native_pipeline",
        Some("alpha_native_pipeline.omg")
    ));
    for path in [
        "pipeline/00_ingest/01_tokens-to-syntax-trees/parser.omg",
        "source_to_psi_envelope.omg",
        "driver/source_batch/lower_source_batch.omg",
    ] {
        assert!(!facade_driver(facade, source, name, Some(path)));
    }
    assert!(!facade_driver(facade, native, name, None));
    assert!(!facade_driver("source/application", source, name, None));
    assert!(!facade_driver(
        facade,
        native,
        "alpha_native_pipeline",
        Some("internal.omg")
    ));
}

pub(super) fn check_subsystems<'source>(
    modules: impl IntoIterator<Item = &'source source_graph::Module>,
    packages: &source_packages::Packages<'_>,
    violations: &mut Vec<String>,
) {
    for module in modules {
        let file = module.file.as_str();
        let Some(&(owner, allowed, reason)) = SOURCE_SUBSYSTEM_RULES
            .iter()
            .find(|(owner, _, _)| under(file, &[*owner]))
        else {
            violations.push(format!("{file}: no subsystem ownership rule"));
            continue;
        };
        for import in &module.imports {
            let Some(name) = import.package.as_deref() else {
                continue;
            };
            let provider = packages.provider(file, name);
            if (!allowed.contains(&name)
                && !provider.is_some_and(|path| {
                    facade_driver(owner, path, name, Some(&import.path))
                        || packages.permits_dependency(file, path, Some(&import.path))
                }))
                || provider.is_some_and(|path| source_pipeline::forbidden_stage_edge(file, path))
            {
                violations.push(format!(
                    "{file}:{}: forbidden import `{{{name}}}` in `{owner}`: {reason}",
                    import.line
                ));
            }
        }
        for dependency in &module.paths {
            let directory = dependency.directory.as_str();
            if let Some(name) = packages.name(directory)
                && (source_pipeline::forbidden_stage_edge(file, directory)
                    || (!allowed.contains(&name)
                        && !facade_driver(owner, directory, name, None)
                        && !source_pipeline::root_registration(file, directory)
                        && !packages.permits_dependency(file, directory, None)
                        && !BUILD_ONLY_REGISTRATIONS
                            .iter()
                            .any(|(build, paths)| *build == file && paths.contains(&directory))))
            {
                violations.push(format!("{file}:{}: forbidden build.omg path dependency `{directory}` (`{name}`) in `{owner}`: {reason}",dependency.site));
            }
        }
    }
}

pub(super) fn source_violations(root: &Path) -> Vec<String> {
    let mut violations = Vec::new();
    let modules = source_graph::read(root, &mut violations);
    let manifests = modules
        .iter()
        .filter(|module| module.file.ends_with("/build.omg"))
        .count();
    if modules.is_empty() || manifests == 0 {
        violations.push("source/subsystems: no auditable Omega packages found".to_owned());
    }
    let imports: usize = modules.iter().map(|module| module.imports.len()).sum();
    let dependencies: usize = modules.iter().map(|module| module.paths.len()).sum();
    println!(
        "Omega subsystem coverage: {} parsed files, {manifests} manifests, {imports} imports, {dependencies} dependency registrations",
        modules.len()
    );
    let packages = source_packages::Packages::collect(&modules);
    packages.validate(&modules, &mut violations);
    check_subsystems(&modules, &packages, &mut violations);
    source_pipeline::check(root, &modules, &mut violations);
    application_boundaries(root, &modules, &mut violations);
    violations.sort();
    violations
}

#[cfg(test)]
pub(super) fn build_fixture(name: &str, paths: &[&str]) -> String {
    let mut source = format!(
        r#"use {{omega}}/build/dependency.omg; machine build(builder: @mutable BuildPlan) {{ builder.product = BuildProduct::Package {{ name: "{name}" }}; "#
    );
    for (index, path) in paths.iter().enumerate() {
        if index != 0 {
            source.push('\n');
        }
        source.push_str(&format!(r#"_ = Build::dependency(builder, |dependency|::from_source(Source::Path {{ location: "{path}" }}));"#));
    }
    source.push('}');
    source
}

#[cfg(test)]
pub(super) fn source_subsystem_violations(root: &Path) -> Vec<String> {
    let mut violations = Vec::new();
    let modules = source_graph::read(root, &mut violations);
    let packages = source_packages::Packages::collect(&modules);
    check_subsystems(&modules, &packages, &mut violations);
    violations.sort();
    violations
}

#[test]
fn compiler_facade_and_build_follow_package_contracts() {
    let root = crate::repo_root().expect("repository root");
    let findings: Vec<_> = source_violations(&root)
        .into_iter()
        .filter(|finding| {
            finding.contains("source/subsystems/compiler/facade/")
                || finding.contains("source/subsystems/compiler/build/")
        })
        .collect();
    assert!(findings.is_empty(), "{}", findings.join("\n"));
}

// The application is an interpreted Build. Its dependency registrations
// live in product.omg as well as in ordinary nested package manifests.
fn application_boundaries(
    root: &Path,
    subsystems: &[source_graph::Module],
    violations: &mut Vec<String>,
) {
    const COMPILER: &str = "source/subsystems/compiler/";
    let internal = |directory: &str| {
        directory.strip_prefix(COMPILER).is_some_and(|relative| {
            under(
                relative,
                &[
                    "source-to-psi/pipeline",
                    "psi-to-code/pipeline",
                    "psi-to-code/driver/canonical_native_pipeline",
                ],
            ) || (under(relative, &["source-to-psi/representations"])
                && !under(relative, &["source-to-psi/representations/source-files"]))
        })
    };
    let providers: Vec<_> = subsystems
        .iter()
        .filter_map(|module| {
            let directory = module.file.strip_suffix("/build.omg")?;
            let name = module.product.as_deref()?;
            Some((name, directory))
        })
        .collect();
    for module in source_graph::read_tree(root, "source/application", violations) {
        let file = &module.file;
        let facade_only = under(
            file,
            &[
                "source/application/commands/rewrite",
                "source/application/commands/complexity",
                "source/application/project_build/source_to_native",
            ],
        );
        // `project_build/entry` still routes published build requests through
        // `07_checked-program-to-psi` while PR #25850 completes facade migration;
        // every other application directory must route through `facade/`.
        let pending_stage07_entry = under(file, &["source/application/project_build/entry"]);
        let private_package = |directory: &str| {
            under(
                directory,
                &[
                    "source/subsystems/compiler/source-to-psi/pipeline/00_ingest",
                    "source/subsystems/compiler/source-to-psi/pipeline/01_analyze",
                    "source/subsystems/compiler/source-to-psi/pipeline/02_lower",
                    "source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program",
                    "source/subsystems/compiler/source-to-psi/representations/tokens",
                    "source/subsystems/compiler/psi-to-code/pipeline",
                    "source/subsystems/compiler/psi-to-code/driver/canonical_native_pipeline",
                ],
            ) || (!pending_stage07_entry
                && under(
                    directory,
                    &[
                        "source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi",
                    ],
                ))
                || (facade_only && internal(directory))
        };
        for dependency in &module.paths {
            if private_package(&dependency.directory) {
                violations.push(format!(
                    "{file}:{}: application registers private compiler package '{}' directly",
                    dependency.site, dependency.directory
                ));
            }
        }
        for import in &module.imports {
            let Some(name) = import.package.as_deref() else {
                continue;
            };
            if providers.iter().any(|(provider, directory)| {
                *provider == name
                    && (private_package(directory)
                        || (facade_only && internal(&format!("{directory}/{}", import.path))))
            }) {
                violations.push(format!("{file}:{}: application imports private compiler module '{{{name}}}/{}' directly", import.line, import.path));
            }
        }
    }
}

#[test]
fn application_forbids_numbered_pipeline_stages_and_psi_forbids_native_targets() {
    let root = std::env::temp_dir().join(format!(
        "omega_app_pipeline_and_psi_test_{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&root);
    let write = |rel: &str, content: &str| {
        let path = root.join(rel);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, content).unwrap();
    };
    write(
        "source/subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/build.omg",
        &build_fixture("tokens_to_syntax_trees", &[]),
    );
    write(
        "source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/build.omg",
        &build_fixture("syntax_trees_to_symbol_resolved_trees", &[]),
    );
    write(
        "source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/build.omg",
        &build_fixture("checked_program_to_psi", &[]),
    );
    write(
        "source/subsystems/compiler/psi-to-code/targets/calling-conventions/build.omg",
        &build_fixture("backend_calling_conventions", &[]),
    );
    write(
        "source/subsystems/compiler/psi/build.omg",
        &build_fixture(
            "compiler_psi",
            &["../psi-to-code/targets/calling-conventions"],
        ),
    );
    write(
        "source/application/commands/build.omg",
        &build_fixture(
            "app_commands",
            &[
                "../../subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees",
                "../../subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees",
                "../../subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi",
            ],
        ),
    );

    let mut violations = Vec::new();
    let modules = source_graph::read(&root, &mut violations);
    let packages = source_packages::Packages::collect(&modules);
    check_subsystems(&modules, &packages, &mut violations);
    application_boundaries(&root, &modules, &mut violations);
    let _ = std::fs::remove_dir_all(&root);

    assert!(
        violations
            .iter()
            .any(|v| v.contains("source/subsystems/compiler/psi/build.omg")
                && v.contains("backend_calling_conventions")),
        "expected psi -> calling-conventions rejection: {violations:?}"
    );
    for stage in [
        "01_tokens-to-syntax-trees",
        "02_syntax-trees-to-symbol-resolved-trees",
        "07_checked-program-to-psi",
    ] {
        assert!(
            violations
                .iter()
                .any(|v| v.contains("source/application/commands/build.omg") && v.contains(stage)),
            "expected application -> {stage} rejection: {violations:?}"
        );
    }
}
