/*
Support submodule of `boundary` that enforces the two-level
`pipeline/<NN_phase>/<NN_stage>/` directory layout, Rust-aligned bucket
allowlists, stage DAG isolation, and retired monolith/cloned-AST bans for the
Omega-written compiler (`wiki/drafts/designs/compiler_pipeline_architecture.md`).
*/

use super::{
    normalize_lexical,
    source_graph::{Module, Site},
};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

const TYPED_TREES: &str = "source/subsystems/compiler/source-to-psi/representations/typed-trees";

// Keep the seven live side-table packages explicit even when a Rust-aligned
// directory contains several of them. A new folder must not hide a cloned AST.
const TYPED_TREE_PACKAGES: &[&str] = &[
    "definitions/boundary_and_numeric_declarations",
    "expressions/native_locators_and_expression_spans",
    "expressions/operands/static_operand_binding",
    "expressions/operators/primitive_operators_and_visibility",
    "selection/selection_and_scoped_occurrences",
    "storage/region_scopes_and_projection",
    "type_records/type_system_indices",
];

const SOURCE_TO_PSI_ROOT: &str = "source/subsystems/compiler/source-to-psi";
const PSI_TO_NATIVE_ROOT: &str = "source/subsystems/compiler/psi-to-code";

// The port uses the Rust stage directories verbatim, including their ordinal
// and phase. Keep one source of truth for both boundary checks.
fn stage_parts(path: &str) -> (&str, &str) {
    let (parent, stage) = path.rsplit_once('/').expect("stage directory");
    let (_, phase) = parent.rsplit_once('/').expect("phase directory");
    (phase, stage)
}

/// Retired root monolith entry names that pipeline stages and representations
/// must never import.
const LEGACY_MONOLITHS: &[&str] = &[
    "check.omg",
    "emit.omg",
    "emit_arm64.omg",
    "index.omg",
    "lower.omg",
    "mono.omg",
    "psi_opt.omg",
];

struct CompilerHalfSpec {
    root: &'static str,
    package_name: &'static str,
    envelope: &'static str, // Only non-test root `.omg` file allowed beside `build.omg`.
    stages: &'static [&'static str], // Borrowed from `linear_pipeline` so Rust and Omega share one stage list.
    source_free_phase: Option<&'static str>, // Phase forbidden from importing `{omega_source}` or `source/subsystems/source`.
    allowed_subdirs: &'static [&'static str],
}

const COMPILER_HALVES: &[CompilerHalfSpec] = &[
    CompilerHalfSpec {
        root: SOURCE_TO_PSI_ROOT,
        package_name: "compiler_source_to_psi",
        envelope: "source_to_psi_envelope.omg",
        stages: &super::linear_pipeline::PSI_STAGES,
        source_free_phase: Some("03_check"),
        allowed_subdirs: &[
            "compile_time_invocations",
            "source-syntax",
            "driver",
            "pipeline",
            "representations",
        ],
    },
    CompilerHalfSpec {
        root: PSI_TO_NATIVE_ROOT,
        package_name: "compiler_psi_to_code",
        envelope: "psi_to_code_envelope.omg",
        stages: &super::linear_pipeline::NATIVE_STAGES,
        source_free_phase: None,
        allowed_subdirs: &[
            "driver",
            "pipeline",
            "representations",
            "targets",
            "verification",
        ],
    },
];

fn stage_index_of(relative_path: &str, spec: &CompilerHalfSpec) -> Option<usize> {
    let prefix = format!("{}/pipeline/", spec.root);
    let pipeline_path = relative_path.strip_prefix(&prefix)?;
    let mut path_components = pipeline_path.split('/');
    let phase = path_components.next()?;
    let stage = path_components.next()?;
    spec.stages
        .iter()
        .position(|path| stage_parts(path) == (phase, stage))
}

pub(super) fn forbidden_stage_edge(file: &str, dependency: &str) -> bool {
    COMPILER_HALVES.iter().any(|spec| {
        stage_index_of(dependency, spec).is_some_and(|target| {
            stage_index_of(file, spec).is_some_and(|stage| stage != target)
                || is_under_subdir(file, spec.root, "representations")
                || (is_under_subdir(file, spec.root, "source-syntax") && target > 1)
        })
    })
}

/// The compiler build roots register the stages and supporting packages for
/// their drivers. That does not grant code in build.omg an import.
pub(super) fn root_registration(file: &str, dependency: &str) -> bool {
    COMPILER_HALVES.iter().any(|spec| {
        file.strip_prefix(spec.root) == Some("/build.omg")
            && spec
                .allowed_subdirs
                .iter()
                .any(|area| is_under_subdir(dependency, spec.root, area))
    })
}

/// Resolve a directly registered helper by its owning directory. Only the
/// driver, package envelope and single-file syntax reader compose stages. A representation cannot
/// acquire a stage or driver dependency by using its package name.
pub(super) fn local_dependency(file: &str, dependency: &str) -> bool {
    for spec in COMPILER_HALVES {
        let Some(relative) = file
            .strip_prefix(spec.root)
            .and_then(|tail| tail.strip_prefix('/'))
        else {
            continue;
        };
        let Some(provider) = dependency
            .strip_prefix(spec.root)
            .and_then(|tail| tail.strip_prefix('/'))
        else {
            return false;
        };
        fn area(path: &str) -> Option<&str> {
            path.split('/').next()
        }
        if relative == spec.envelope {
            return area(provider)
                .is_some_and(|directory| spec.allowed_subdirs.contains(&directory));
        }
        if relative.starts_with("driver/parse_source_batch/parsed_files/") {
            return provider == "representations/syntax-trees";
        }
        if relative.starts_with("driver/parse_source_batch/") {
            return provider == "representations/source-files";
        }
        return match (area(relative), area(provider)) {
            (Some("source-syntax"), Some("pipeline")) => {
                spec.root == SOURCE_TO_PSI_ROOT
                    && matches!(stage_index_of(dependency, spec), Some(0 | 1))
            }
            // Stage 00 binds checked provider rows to the logical bodies
            // captured for the entry. Match its Rust target-provider-admission
            // dependency without exposing selection to downstream stages.
            (Some("pipeline"), Some("verification")) => {
                spec.root == PSI_TO_NATIVE_ROOT
                    && stage_index_of(file, spec) == Some(0)
                    && provider == "verification/target-providers"
            }
            (Some("verification"), Some("verification")) => spec.root == PSI_TO_NATIVE_ROOT,
            (Some("pipeline"), Some("pipeline")) => stage_index_of(file, spec)
                .is_some_and(|owner| stage_index_of(dependency, spec) == Some(owner)),
            (Some("driver"), Some("driver" | "pipeline" | "representations"))
            | (Some("pipeline" | "representations"), Some("representations"))
            | (Some("compile_time_invocations"), Some("compile_time_invocations")) => true,
            (Some("targets"), Some("targets")) => {
                (relative.starts_with("targets/wasm/") && provider.starts_with("targets/wasm/"))
                    || (relative.starts_with("targets/target_abi_driver/")
                        && !provider.starts_with("targets/wasm/"))
            }
            _ => false,
        };
    }
    false
}

fn check_half_layout(root: &Path, spec: &CompilerHalfSpec, violations: &mut Vec<String>) {
    let half_dir = root.join(spec.root);
    if !half_dir.is_dir() {
        return;
    }
    let Ok(entries) = std::fs::read_dir(&half_dir) else {
        violations.push(format!("{}: could not read directory", spec.root));
        return;
    };
    for entry in entries.flatten() {
        let Ok(kind) = entry.file_type() else {
            continue;
        };
        let name = entry.file_name().to_string_lossy().into_owned();
        if kind.is_dir() {
            if !spec.allowed_subdirs.contains(&name.as_str()) {
                violations.push(format!(
                    "{}/{}: unexpected directory in Omega compiler half (expected one of: {})",
                    spec.root,
                    name,
                    spec.allowed_subdirs.join(", ")
                ));
            }
            continue;
        }
        if kind.is_file()
            && name.ends_with(".omg")
            && name != "build.omg"
            && name != spec.envelope
            && !name.ends_with("_test.omg")
        {
            violations.push(format!(
                "{}/{}: root .omg file is forbidden; place stage code under {}/pipeline/<NN_phase>/<NN_stage>/ or driver/",
                spec.root, name, spec.root
            ));
        }
    }

    let pipeline_dir = half_dir.join("pipeline");
    if !pipeline_dir.is_dir() {
        return;
    }
    let mut allowed_phases: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for path in spec.stages {
        let (phase, stage) = stage_parts(path);
        allowed_phases.entry(phase).or_default().insert(stage);
    }
    let Ok(phase_entries) = std::fs::read_dir(&pipeline_dir) else {
        violations.push(format!("{}/pipeline: could not read directory", spec.root));
        return;
    };
    for entry in phase_entries.flatten() {
        let Ok(kind) = entry.file_type() else {
            continue;
        };
        let phase_name = entry.file_name().to_string_lossy().into_owned();
        let phase_rel = format!("{}/pipeline/{phase_name}", spec.root);
        if kind.is_file() && phase_name == "README.md" {
            continue;
        }
        let Some(allowed_stages) = allowed_phases.get(phase_name.as_str()) else {
            violations.push(format!(
                "{phase_rel}: undeclared pipeline phase directory (see compiler_pipeline_architecture.md)"
            ));
            continue;
        };
        if !kind.is_dir() {
            violations.push(format!(
                "{phase_rel}: expected a phase directory or README.md"
            ));
            continue;
        }
        let Ok(stage_entries) = std::fs::read_dir(entry.path()) else {
            violations.push(format!("{phase_rel}: could not read directory"));
            continue;
        };
        for stage_entry in stage_entries.flatten() {
            let Ok(stage_kind) = stage_entry.file_type() else {
                continue;
            };
            let stage_name = stage_entry.file_name().to_string_lossy().into_owned();
            let stage_rel = format!("{phase_rel}/{stage_name}");
            if stage_kind.is_file() && stage_name == "README.md" {
                continue;
            }
            if !stage_kind.is_dir() || !allowed_stages.contains(stage_name.as_str()) {
                violations.push(format!(
                    "{stage_rel}: undeclared stage directory under phase `{phase_name}` (see compiler_pipeline_architecture.md)"
                ));
            }
        }
    }
}

fn is_under_subdir(resolved: &str, root: &str, subdir: &str) -> bool {
    let prefix = format!("{root}/{subdir}");
    resolved == prefix || resolved.starts_with(&format!("{prefix}/"))
}

fn check_module(module: &Module, spec: &CompilerHalfSpec, violations: &mut Vec<String>) {
    let file = module.file.as_str();
    let stage = stage_index_of(file, spec);
    let source_free = stage
        .is_some_and(|index| spec.source_free_phase == Some(stage_parts(spec.stages[index]).0));
    let check = |line, resolved: &str, violations: &mut Vec<String>| {
        if let Some(index) = stage {
            let (phase, name) = stage_parts(spec.stages[index]);
            check_stage_target(file, line, index, phase, name, resolved, spec, violations);
        } else if is_under_subdir(file, spec.root, "representations") {
            check_representation_target(file, line, resolved, spec, violations);
        } else if spec.root == SOURCE_TO_PSI_ROOT
            && is_under_subdir(file, spec.root, "source-syntax")
        {
            check_reader_target(file, line, resolved, spec, violations);
        }
    };
    for import in &module.imports {
        let line = Site::Line(import.line);
        if source_free && import.package.as_deref() == Some("omega_source") {
            violations.push(format!(
                "{file}:{line}: source-free phase `03_check` must not import `{{omega_source}}`"
            ));
        }
        if import
            .package
            .as_deref()
            .is_some_and(|name| name != spec.package_name)
        {
            continue;
        }
        let target = format!("{}/{}", spec.root, import.path);
        check(line, &target, violations);
        if import.package.is_none() {
            let parent = Path::new(file).parent().expect("subsystem file parent");
            let relative = normalize_lexical(&parent.join(&import.path));
            if relative != target {
                check(line, &relative, violations);
            }
        }
    }
    for dependency in &module.paths {
        if source_free && dependency.directory == "source/subsystems/source" {
            violations.push(format!("{file}:{}: source-free phase `03_check` must not depend on `source/subsystems/source`",dependency.site));
        }
        check(dependency.site, &dependency.directory, violations);
    }
}

fn check_stage_target(
    rel: &str,
    line_no: Site,
    owner_idx: usize,
    owner_phase: &str,
    owner_stage: &str,
    resolved: &str,
    spec: &CompilerHalfSpec,
    violations: &mut Vec<String>,
) {
    if let Some(dep_idx) = stage_index_of(resolved, spec) {
        if dep_idx != owner_idx {
            let (dep_phase, dep_stage) = stage_parts(spec.stages[dep_idx]);
            violations.push(format!(
                "{rel}:{line_no}: stage `{owner_phase}/{owner_stage}` must not depend on stage `{dep_phase}/{dep_stage}`; exchange data through representations and let driver orchestrate stages"
            ));
        }
        return;
    }
    for area in ["driver", "source-syntax"] {
        if is_under_subdir(resolved, spec.root, area) {
            violations.push(format!(
                "{rel}:{line_no}: stage `{owner_phase}/{owner_stage}` must not depend on `{area}/`; let driver orchestrate stages"
            ));
            return;
        }
    }
    if let Some(root_file) = resolved.strip_prefix(&format!("{}/", spec.root))
        && !root_file.contains('/')
        && LEGACY_MONOLITHS.contains(&root_file)
    {
        violations.push(format!(
            "{rel}:{line_no}: stage `{owner_phase}/{owner_stage}` must not reach back into legacy monolith `{root_file}`"
        ));
        return;
    }
    check_stage_representation_boundaries(
        rel,
        line_no,
        owner_idx,
        owner_phase,
        owner_stage,
        resolved,
        spec,
        violations,
    );
}

fn check_stage_representation_boundaries(
    rel: &str,
    line_no: Site,
    owner_idx: usize,
    owner_phase: &str,
    owner_stage: &str,
    resolved: &str,
    spec: &CompilerHalfSpec,
    violations: &mut Vec<String>,
) {
    if spec.root == SOURCE_TO_PSI_ROOT && owner_idx >= 6 {
        for retired in [
            "representations/syntax-trees",
            "representations/symbol-resolved-trees/symbol-table",
            "representations/typed-trees",
            "representations/tokens",
        ] {
            if is_under_subdir(resolved, SOURCE_TO_PSI_ROOT, retired) {
                violations.push(format!(
                    "{rel}:{line_no}: stage `{owner_phase}/{owner_stage}` must not depend on `{retired}`; source-free checking and publication consume lowered/checked representations"
                ));
                return;
            }
        }
    }
    if spec.root == PSI_TO_NATIVE_ROOT {
        if owner_idx == 2 && super::under(resolved, &["source/subsystems/compiler/psi"]) {
            violations.push(format!(
                "{rel}:{line_no}: stage `{owner_phase}/{owner_stage}` must not depend on `source/subsystems/compiler/psi`; selected-instruction optimization reads selected representations"
            ));
            return;
        }
        if owner_idx == 4 {
            for retired in [
                "representations/selected-instructions",
                "representations/target-vocabulary",
            ] {
                if is_under_subdir(resolved, PSI_TO_NATIVE_ROOT, retired) {
                    violations.push(format!(
                        "{rel}:{line_no}: stage `{owner_phase}/{owner_stage}` must not depend on `{retired}`; image emission reads bound-framed-machine and object-file representations"
                    ));
                    return;
                }
            }
        }
    }
}

// Like Rust's source-syntax reader, this facade composes only the lexer and
// parser. Its integration tests use the same two stages.
fn check_reader_target(
    rel: &str,
    line_no: Site,
    resolved: &str,
    spec: &CompilerHalfSpec,
    violations: &mut Vec<String>,
) {
    if is_under_subdir(resolved, spec.root, "source-syntax") || local_dependency(rel, resolved) {
        return;
    }
    violations.push(format!(
        "{rel}:{line_no}: source-syntax can only compose lexer and parser stages, found `{resolved}`"
    ));
}

/// Enforce `source-syntax` reader boundaries and per-stage representation
/// boundaries on `{package}/...` imports too, closing the loophole where
/// cross-package imports bypassed same-package stage checks.
pub(super) fn check_package_import(
    file: &str,
    line: usize,
    provider_directory: &str,
    violations: &mut Vec<String>,
) {
    for spec in COMPILER_HALVES {
        if let Some(owner_idx) = stage_index_of(file, spec) {
            let (owner_phase, owner_stage) = stage_parts(spec.stages[owner_idx]);
            check_stage_representation_boundaries(
                file,
                Site::Line(line),
                owner_idx,
                owner_phase,
                owner_stage,
                provider_directory,
                spec,
                violations,
            );
        }
    }
    if !is_under_subdir(file, SOURCE_TO_PSI_ROOT, "source-syntax") {
        return;
    }
    let allowed = provider_directory.starts_with("source/foundation/")
        || provider_directory == "source/subsystems/compiler/foundation"
        || provider_directory == "source/subsystems/source"
        || provider_directory == "source/subsystems/source/lexer-literals"
        || is_under_subdir(provider_directory, SOURCE_TO_PSI_ROOT, "source-syntax")
        || is_under_subdir(
            provider_directory,
            SOURCE_TO_PSI_ROOT,
            "pipeline/00_ingest/00_source-files-to-tokens",
        )
        || is_under_subdir(
            provider_directory,
            SOURCE_TO_PSI_ROOT,
            "pipeline/00_ingest/01_tokens-to-syntax-trees",
        )
        || is_under_subdir(
            provider_directory,
            SOURCE_TO_PSI_ROOT,
            "representations/source-files",
        )
        || is_under_subdir(
            provider_directory,
            SOURCE_TO_PSI_ROOT,
            "representations/tokens",
        )
        || is_under_subdir(
            provider_directory,
            SOURCE_TO_PSI_ROOT,
            "representations/syntax-trees",
        );
    if !allowed {
        violations.push(format!(
            "{file}:{line}: source-syntax can only compose lexer and parser stages, found `{provider_directory}`"
        ));
    }
}

fn check_representation_target(
    rel: &str,
    line_no: Site,
    resolved: &str,
    spec: &CompilerHalfSpec,
    violations: &mut Vec<String>,
) {
    if is_under_subdir(resolved, spec.root, "pipeline") {
        violations.push(format!(
            "{rel}:{line_no}: representation must not depend on `pipeline/`; representations are stage-independent handoff contracts"
        ));
        return;
    }
    for area in ["driver", "source-syntax"] {
        if is_under_subdir(resolved, spec.root, area) {
            violations.push(format!(
                "{rel}:{line_no}: representation must not depend on `{area}/`"
            ));
            return;
        }
    }
    if let Some(root_file) = resolved.strip_prefix(&format!("{}/", spec.root))
        && !root_file.contains('/')
        && LEGACY_MONOLITHS.contains(&root_file)
    {
        violations.push(format!(
            "{rel}:{line_no}: representation must not reach back into legacy monolith `{root_file}`"
        ));
    }
}

/// Retired Psi IR files that must live under `source/subsystems/compiler/psi/`,
/// never under `source/subsystems/compiler/foundation/`.
const RETIRED_FOUNDATION_PSI_FILES: &[&str] =
    &["flat_ir.omg", "flat_ir_domains.omg", "constant_bytes.omg"];

fn check_retired_foundation_psi_files(root: &Path, violations: &mut Vec<String>) {
    let foundation_dir = root.join("source/subsystems/compiler/foundation");
    for file_name in RETIRED_FOUNDATION_PSI_FILES {
        if foundation_dir.join(file_name).exists() {
            violations.push(format!(
                "source/subsystems/compiler/foundation/{file_name}: Psi machine IR belongs under source/subsystems/compiler/psi/ (`compiler_psi`), not compiler_foundation"
            ));
        }
    }
}

/// Aligned `source/` roots whose immediate subdirectories mirror `source-rust/`
/// buckets. New subpackages belong inside one of the declared buckets instead of
/// creating flat sibling directories at the root.
const ALIGNED_BUCKET_ALLOWLIST: &[(&str, &[&str])] = &[
    (
        "source/application",
        &[
            "arguments",
            "project_build",
            "commands",
            "execution",
            "inspection",
            "saved_program",
        ],
    ),
    (
        "source/subsystems/package-manager",
        &[
            "dependencies",
            "driver",
            "facade",
            "lockfile",
            "project",
            "review",
            "source-acquisition",
            "transaction",
        ],
    ),
    (
        "source/subsystems/interpreter",
        &[
            "embedding",
            "facade",
            "host",
            "instructions",
            "memory",
            "numeric-imports",
        ],
    ),
    (
        "source/subsystems/compiler/build/inputs",
        &[
            "build_execution",
            "declarations",
            "package",
            "source",
            "trees",
        ],
    ),
    (
        "source/subsystems/compiler/psi/artifact/wire",
        &[
            "codecs",
            "contract_forms",
            "foundation_validation",
            "semantic_module",
            "verification",
        ],
    ),
    (
        "source/subsystems/compiler/psi/semantics",
        &[
            "access",
            "closed-predicates",
            "default-integer-layouts",
            "descriptors",
            "execution",
            "invocations",
            "proofs",
            "references",
            "scalars",
            "storage",
            "storage-bounds",
            "structural",
            "supply",
            "verifiers",
            "work",
        ],
    ),
    (
        "source/subsystems/compiler/source-to-psi/compile_time_invocations",
        &[
            "calls",
            "candidates_and_scopes",
            "constants",
            "demand_order",
            "demanded_values",
            "demands_and_frontier",
            "domain_access_plans",
            "fixed_layouts",
            "orchestration",
        ],
    ),
    (
        "source/subsystems/compiler/source-to-psi/driver",
        &[
            "advisories",
            "compile_build",
            "compile_product",
            "core_store",
            "declaration_usage_and_native_exports",
            "judge_lowered_source",
            "parse_source_batch",
            "registered_tests_and_package_handoff",
            "resolve_and_type",
            "rewrite_analysis",
            "source_batch",
        ],
    ),
    (
        "source/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees",
        &[
            "declarations",
            "lookup_and_source_queries",
            "source_inputs",
            "symbol-table",
        ],
    ),
    (
        TYPED_TREES,
        &[
            "callables",
            "definitions",
            "expressions",
            "proofs",
            "selection",
            "services",
            "storage",
            "type_records",
        ],
    ),
    (
        "source/subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees",
        &[
            "assembly",
            "contracts",
            "declarations",
            "errors",
            "expressions",
            "literals",
            "parameters",
            "patterns",
            "statements",
            "token_input",
            "transitions",
            "types",
        ],
    ),
    (
        "source/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees",
        &[
            "constants",
            "declarations",
            "deferred_bodies",
            "lowering",
            "names",
            "selections",
        ],
    ),
    (
        "source/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees",
        &[
            "declarations",
            "expressions",
            "lowerer",
            "patterns",
            "statements",
            "types",
        ],
    ),
    (
        "source/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees",
        &["passes"],
    ),
    (
        "source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program",
        &[
            "body",
            "callables",
            "compilation",
            "components",
            "core",
            "declare",
            "elaboration",
            "lower",
            "publication",
            "read",
            "references",
        ],
    ),
    (
        "source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program",
        &[
            "calls",
            "control_flow",
            "discharge",
            "effects",
            "obligations",
            "proofs",
            "publication",
            "reports",
            "storage",
            "verdict",
        ],
    ),
    (
        "source/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi",
        &["build", "production", "provider_supply", "source"],
    ),
    (
        "source/subsystems/compiler/psi-to-code/driver",
        &[
            "alpha_native_pipeline",
            "canonical_native_pipeline",
            "compile_body_and_observations",
            "front_half_pipeline",
            "image",
            "inputs",
            "psiart_to_admitted_input",
            "runtime",
            "saved_psi_to_native",
        ],
    ),
    (
        "source/subsystems/compiler/psi-to-code/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations",
        &[
            "abstract_lowering",
            "admit_pipeline",
            "calling_policy_plans",
            "execution-scope",
            "native_bindings",
            "native_execution",
            "program_entry",
            "providers",
            "published_application",
            "scalar-applications",
            "target_supply",
        ],
    ),
    (
        "source/subsystems/compiler/psi-to-code/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection",
        &[
            "bytes",
            "call_abi",
            "construction",
            "edge_transfers",
            "inputs",
            "passes",
            "scalar_graph",
            "structural",
            "transport",
        ],
    ),
    (
        "source/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions",
        &[
            "aegraph",
            "pressure_order",
            "rewrite_pipeline",
            "selected_rewrites",
        ],
    ),
    (
        "source/subsystems/compiler/psi-to-code/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine",
        &[
            "allocate_pipeline",
            "allocation",
            "entry-planning",
            "frame_planning",
            "post_allocation",
            "traffic",
        ],
    ),
    (
        "source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image",
        &[
            "emit_pipeline",
            "encoding-and-layout",
            "image",
            "image-elf",
            "image-emission",
            "image-macho",
            "image-pe",
            "native-artifact",
        ],
    ),
    (
        "source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission",
        &[
            "entries",
            "function_fragments",
            "image",
            "object",
            "object_artifact",
            "published_entry_bytes",
        ],
    ),
    (
        "source/subsystems/compiler/psi-to-code/verification/provider-admission",
        &[
            "authority",
            "bindings",
            "cohorts",
            "entries",
            "installation",
            "same-stack",
        ],
    ),
];

fn check_aligned_bucket_layout(root: &Path, violations: &mut Vec<String>) {
    for &(relative_root, allowed_buckets) in ALIGNED_BUCKET_ALLOWLIST {
        let directory = root.join(relative_root);
        if !directory.is_dir() {
            continue;
        }
        let Ok(entries) = std::fs::read_dir(&directory) else {
            violations.push(format!("{relative_root}: could not read directory"));
            continue;
        };
        for entry in entries.flatten() {
            let Ok(kind) = entry.file_type() else {
                continue;
            };
            if !kind.is_dir() {
                continue;
            }
            let name = entry.file_name().to_string_lossy().into_owned();
            if !allowed_buckets.contains(&name.as_str()) {
                violations.push(format!(
                    "{relative_root}/{name}: unexpected top-level subdirectory; place subpackages under one of the Rust-aligned buckets ({})",
                    allowed_buckets.join(", ")
                ));
            }
        }
    }
}

/// Audit `source/subsystems/compiler/{source-to-psi,psi-to-code}` layout and
/// stage-to-stage DAG rules.
pub(super) fn check(root: &Path, modules: &[Module], violations: &mut Vec<String>) {
    check_retired_foundation_psi_files(root, violations);
    check_aligned_bucket_layout(root, violations);
    for module in modules {
        check_typed_tree_package(&module.file, violations);
    }
    for spec in COMPILER_HALVES {
        check_half_layout(root, spec, violations);
    }
    check_edges(modules, violations);
}

fn check_typed_tree_package(file: &str, violations: &mut Vec<String>) {
    let Some(package) = file
        .strip_prefix(TYPED_TREES)
        .and_then(|path| path.strip_prefix('/'))
        .and_then(|path| path.strip_suffix("/build.omg"))
    else {
        return;
    };
    if !TYPED_TREE_PACKAGES.contains(&package) {
        violations.push(format!(
            "{file}: unexpected typed-tree package, extend the typed syntax side table instead"
        ));
    }
}

pub(super) fn check_edges(modules: &[Module], violations: &mut Vec<String>) {
    for spec in COMPILER_HALVES {
        for module in modules
            .iter()
            .filter(|module| super::under(&module.file, &[spec.root]))
        {
            check_module(module, spec, violations);
        }
    }
}

#[cfg(test)]
fn violations(root: &Path) -> Vec<String> {
    let mut violations = Vec::new();
    let modules = super::source_graph::read(root, &mut violations);
    check(root, &modules, &mut violations);
    violations.sort();
    violations
}

#[cfg(test)]
mod tests {
    use super::super::build_fixture;
    use super::*;
    use std::fs;
    use std::sync::atomic::{AtomicU64, Ordering};

    static TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

    #[test]
    fn registration_only_checks_the_path_and_does_not_authorize_imports() {
        let root = temp_root("registration");
        // The frontend registers wire for the publisher, but cannot read it itself.
        let compiler = root.join("source/subsystems/compiler");
        let frontend = compiler.join("source-to-psi");
        fs::create_dir_all(&frontend).unwrap();
        for provider in ["wire", "other"] {
            let package = compiler.join("psi/artifact").join(provider);
            fs::create_dir_all(&package).unwrap();
            fs::write(
                package.join("build.omg"),
                build_fixture("psi_artifact_wire", &[]),
            )
            .unwrap();
        }
        fs::write(
            frontend.join("build.omg"),
            format!(
                "use {{psi_artifact_wire}}/wire.omg as wire;\n{}",
                build_fixture(
                    "compiler_source_to_psi",
                    &["../psi/artifact/wire", "../psi/artifact/other"]
                )
            ),
        )
        .unwrap();
        let findings = super::super::source_subsystem_violations(&root);
        assert_eq!(findings.len(), 2, "{findings:?}");
        assert!(findings[0].contains("build.omg:1"));
        assert!(findings[1].contains("build.omg:3"));
        fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn syntax_reader_only_composes_lexer_and_parser() {
        let root = temp_root("syntax-reader");
        let compiler = root.join(SOURCE_TO_PSI_ROOT);
        let reader = compiler.join("source-syntax");
        let lexer = compiler.join("pipeline/00_ingest/00_source-files-to-tokens");
        fs::create_dir_all(&reader).unwrap();
        fs::create_dir_all(&lexer).unwrap();
        let facade = reader.join("source_syntax.omg");
        fs::write(&facade, "use pipeline/00_ingest/00_source-files-to-tokens/lexer.omg;\nuse pipeline/00_ingest/01_tokens-to-syntax-trees/parser.omg;").unwrap();
        let valid = violations(&root);
        assert!(valid.is_empty(), "{valid:?}");
        fs::write(&facade, "use driver/driver.omg;\nuse pipeline/03_check/06_lowered-program-to-checked-program/check.omg;").unwrap();
        fs::write(
            lexer.join("lexer.omg"),
            "use source-syntax/source_syntax.omg;",
        )
        .unwrap();
        let findings = violations(&root);
        assert_eq!(findings.len(), 3, "{findings:?}");
        assert!(findings.iter().any(|error| error.contains("lexer.omg:1:")
            && error.contains("must not depend on `source-syntax/`")));
        fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn named_helpers_require_a_direct_registration_in_the_owning_stage() {
        let root = temp_root("named_helpers");
        let compiler = root.join(PSI_TO_NATIVE_ROOT);
        let stage = "pipeline/01_select/02_selected-instructions-to-selected-instructions";
        let helper = compiler.join(stage).join("helper");
        let consumer = compiler.join(stage).join("consumer");
        let other =
            compiler.join("pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine");
        let representation = compiler.join("representations/example");
        for directory in [&helper, &consumer, &other, &representation] {
            fs::create_dir_all(directory).unwrap();
        }
        fs::write(helper.join("build.omg"), build_fixture("helper", &[])).unwrap();
        let import = "use {helper}/helper.omg;";
        let register = |location: &str| build_fixture("consumer", &[location]);
        fs::write(
            compiler.join("build.omg"),
            register(&format!("{stage}/helper")),
        )
        .unwrap();
        // This is a separate package. A file without its own build root
        // belongs to the enclosing package and shares its registrations.
        fs::write(consumer.join("build.omg"), "").unwrap();
        fs::write(consumer.join("use.omg"), import).unwrap();
        let findings = super::super::source_subsystem_violations(&root);
        assert_eq!(findings.len(), 1, "{findings:?}");
        assert!(findings[0].contains("consumer/use.omg"));
        fs::write(consumer.join("build.omg"), register("../helper")).unwrap();
        let findings = super::super::source_subsystem_violations(&root);
        assert!(findings.is_empty(), "{findings:?}");

        for (directory, path) in [
            (
                &other,
                "../../01_select/02_selected-instructions-to-selected-instructions/helper",
            ),
            (
                &representation,
                "../../pipeline/01_select/02_selected-instructions-to-selected-instructions/helper",
            ),
        ] {
            fs::write(directory.join("build.omg"), register(path)).unwrap();
            fs::write(directory.join("use.omg"), import).unwrap();
        }
        let findings = super::super::source_subsystem_violations(&root);
        for consumer in [
            "03_selected-instructions-to-bound-framed-machine",
            "representations/example",
        ] {
            for file in ["use.omg", "build.omg"] {
                assert!(
                    findings
                        .iter()
                        .any(|error| error.contains(&format!("{consumer}/{file}:1"))
                            && error.contains("helper")),
                    "{findings:?}"
                );
            }
        }
        fs::remove_dir_all(root).unwrap();
    }

    fn temp_root(label: &str) -> std::path::PathBuf {
        let id = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "omega-xtask-source-pipeline-{label}-{}-{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        dir
    }

    #[test]
    fn every_rust_stage_has_a_matching_omega_directory() {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        for half in COMPILER_HALVES {
            for stage in half.stages {
                let (phase, name) = stage_parts(stage);
                let port = root.join(half.root).join("pipeline").join(phase).join(name);
                assert!(root.join(stage).is_dir(), "missing Rust stage {stage}");
                assert!(port.is_dir(), "missing Omega stage {}", port.display());
            }
        }
    }

    #[test]
    fn allows_valid_two_level_stage_layout_and_representation_imports() {
        let root = temp_root("valid");
        let ingest = root.join(
            "source/subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees",
        );
        let check = root.join(
            "source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program",
        );
        fs::create_dir_all(&ingest).unwrap();
        fs::create_dir_all(&check).unwrap();
        fs::write(
            root.join("source/subsystems/compiler/source-to-psi/build.omg"),
            "",
        )
        .unwrap();
        fs::write(
            root.join("source/subsystems/compiler/source-to-psi/pipeline/README.md"),
            "",
        )
        .unwrap();
        fs::write(
            ingest.join("parse.omg"),
            "use {omega_source}/lexer.omg as lex;\nuse {compiler_foundation}/program.omg as prog;\n",
        )
        .unwrap();
        fs::write(
            check.join("check.omg"),
            "use {compiler_psi}/psi.omg;\nuse {compiler_math_kernel}/typing.omg as ty;\n",
        )
        .unwrap();

        let errs = violations(&root);
        let _ = fs::remove_dir_all(&root);
        assert!(errs.is_empty(), "unexpected violations: {errs:?}");
    }

    #[test]
    fn compile_time_invocations_belong_only_to_source_to_psi() {
        let root = temp_root("invocation-owner");
        let package = "compile_time_invocations/demands_and_frontier";
        let source = root.join(SOURCE_TO_PSI_ROOT).join(package);
        fs::create_dir_all(&source).unwrap();
        fs::write(source.join("build.omg"), "").unwrap();
        let valid = violations(&root);

        fs::create_dir_all(root.join(PSI_TO_NATIVE_ROOT).join(package)).unwrap();
        let invalid = violations(&root);
        let _ = fs::remove_dir_all(&root);
        assert!(valid.is_empty(), "unexpected violations: {valid:?}");
        assert!(
            invalid.iter().any(|message| message
                .contains("psi-to-code/compile_time_invocations: unexpected directory")),
            "expected native half to reject compile-time invocations: {invalid:?}"
        );
    }

    #[test]
    fn domain_access_plans_do_not_admit_other_source_directories() {
        let root = temp_root("domain-access-plans");
        let source = root.join(SOURCE_TO_PSI_ROOT);
        let package = source.join("compile_time_invocations/domain_access_plans");
        fs::create_dir_all(&package).unwrap();
        fs::write(package.join("build.omg"), "").unwrap();
        let valid = violations(&root);

        fs::create_dir_all(source.join("misc_scratch")).unwrap();
        let invalid = violations(&root);
        let _ = fs::remove_dir_all(&root);
        assert!(valid.is_empty(), "unexpected violations: {valid:?}");
        assert!(
            invalid.iter().any(|message| message.contains("source-to-psi/misc_scratch: unexpected directory")),
            "expected rejection of the unrelated directory: {invalid:?}"
        );
    }

    #[test]
    fn rejects_retired_flat_ir_files_in_compiler_foundation() {
        let root = temp_root("retired-flat-ir");
        let foundation = root.join("source/subsystems/compiler/foundation");
        fs::create_dir_all(&foundation).unwrap();
        fs::write(foundation.join("flat_ir.omg"), "").unwrap();

        let errs = violations(&root);
        let _ = fs::remove_dir_all(&root);
        assert!(
            errs.iter().any(|error| error.contains("flat_ir.omg")),
            "expected retired foundation flat_ir.omg rejection: {errs:?}"
        );
    }

    #[test]
    fn only_the_declared_envelope_can_assemble_registered_children() {
        for spec in COMPILER_HALVES {
            let envelope = format!("{}/{}", spec.root, spec.envelope);
            let stage = format!("{}/pipeline/{}", spec.root, spec.stages[0]);
            assert!(local_dependency(&envelope, &stage));
            assert!(!local_dependency(
                &format!("{}/another_envelope.omg", spec.root),
                &stage
            ));
            assert!(!local_dependency(
                &envelope,
                "source/subsystems/interpreter"
            ));
            assert!(!local_dependency(
                &envelope,
                &format!("{}/unknown", spec.root)
            ));
        }
    }

    #[test]
    fn rejects_new_root_monolith_and_undeclared_pipeline_dirs() {
        let root = temp_root("layout-bad");
        let half = root.join("source/subsystems/compiler/source-to-psi");
        let native_half = root.join("source/subsystems/compiler/psi-to-code");
        fs::create_dir_all(half.join("pipeline/99_rogue")).unwrap();
        fs::create_dir_all(half.join("pipeline/00_ingest/99_extra-stage")).unwrap();
        fs::create_dir_all(&native_half).unwrap();
        fs::write(half.join("new_monolith.omg"), "").unwrap();
        fs::write(half.join("index.omg"), "").unwrap();
        fs::write(native_half.join("emit.omg"), "").unwrap();

        let errs = violations(&root);
        let _ = fs::remove_dir_all(&root);
        assert!(
            errs.iter().any(|e| e.contains("new_monolith.omg")),
            "expected new root monolith rejection: {errs:?}"
        );
        assert!(
            errs.iter().any(|e| e.contains("source-to-psi/index.omg")),
            "expected retired root monolith index.omg rejection: {errs:?}"
        );
        assert!(
            errs.iter().any(|e| e.contains("psi-to-code/emit.omg")),
            "expected retired root monolith emit.omg rejection: {errs:?}"
        );
        assert!(
            errs.iter().any(|e| e.contains("99_rogue")),
            "expected undeclared phase rejection: {errs:?}"
        );
        assert!(
            errs.iter().any(|e| e.contains("99_extra-stage")),
            "expected undeclared stage rejection: {errs:?}"
        );
    }

    #[test]
    fn rejects_cross_stage_edges_legacy_back_edges_and_source_in_check() {
        let root = temp_root("edges-bad");
        let analyze = root.join(
            "source/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees",
        );
        let check = root.join(
            "source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program",
        );
        fs::create_dir_all(&analyze).unwrap();
        fs::create_dir_all(&check).unwrap();
        fs::write(
            analyze.join("typecheck.omg"),
            "use {compiler_source_to_psi}/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/lower.omg as low;\n\
             use {compiler_source_to_psi}/lower.omg as old_lower;\n",
        )
        .unwrap();
        fs::write(
            check.join("check.omg"),
            "use {omega_source}/lexer.omg as lex;\n",
        )
        .unwrap();

        let errs = violations(&root);
        let _ = fs::remove_dir_all(&root);
        assert!(
            errs.iter().any(|e| e.contains("must not depend on stage")),
            "expected cross-stage rejection: {errs:?}"
        );
        assert!(
            errs.iter()
                .any(|e| e.contains("legacy monolith `lower.omg`")),
            "expected legacy monolith rejection: {errs:?}"
        );
        assert!(
            errs.iter()
                .any(|e| e.contains("source-free phase `03_check`")),
            "expected source-free 03_check rejection: {errs:?}"
        );
    }

    #[test]
    fn rejects_unbraced_package_root_relative_cross_stage_legacy_and_driver_edges() {
        let ok_root = temp_root("unbraced-valid");
        let ok_half = ok_root.join("source/subsystems/compiler/psi-to-code");
        let ok_emit = ok_half.join("pipeline/03_emit/04_bound-framed-machine-to-image");
        fs::create_dir_all(ok_half.join("representations")).unwrap();
        fs::create_dir_all(&ok_emit).unwrap();
        fs::write(
            ok_half.join("representations/verified_image.omg"),
            "use representations/target_program.omg as tgt;\n",
        )
        .unwrap();
        fs::write(
            ok_emit.join("image_elf64.omg"),
            "use representations/verified_image.omg as vimg;\n\
             use pipeline/03_emit/04_bound-framed-machine-to-image/unwind_debug.omg as ud;\n",
        )
        .unwrap();
        let ok_errs = violations(&ok_root);
        let _ = fs::remove_dir_all(&ok_root);
        assert!(ok_errs.is_empty(), "unexpected violations: {ok_errs:?}");

        let bad_root = temp_root("unbraced-bad");
        let bad_half = bad_root.join("source/subsystems/compiler/psi-to-code");
        let bad_emit = bad_half.join("pipeline/03_emit/04_bound-framed-machine-to-image");
        let bad_reps = bad_half.join("representations");
        fs::create_dir_all(&bad_emit).unwrap();
        fs::create_dir_all(&bad_reps).unwrap();
        fs::write(
            bad_emit.join("image_elf64.omg"),
            "use pipeline/01_select/01_abstract-operations-to-selected-instructions/select_x64.omg as sel;\n\
             use emit.omg as old_emit;\n\
             use driver/driver.omg as drv;\n",
        )
        .unwrap();
        fs::write(
            bad_reps.join("machine_program.omg"),
            "use pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/admit_target.omg as admit;\n\
             use driver/driver.omg as drv;\n",
        )
        .unwrap();

        let errs = violations(&bad_root);
        let _ = fs::remove_dir_all(&bad_root);
        assert!(
            errs.iter().any(|e| {
                e.contains("image_elf64.omg:1:")
                    && e.contains(
                        "must not depend on stage `01_select/01_abstract-operations-to-selected-instructions`",
                    )
            }),
            "expected unbraced cross-stage rejection: {errs:?}"
        );
        assert!(
            errs.iter().any(|e| {
                e.contains("image_elf64.omg:2:") && e.contains("legacy monolith `emit.omg`")
            }),
            "expected unbraced legacy monolith rejection: {errs:?}"
        );
        assert!(
            errs.iter().any(|e| {
                e.contains("image_elf64.omg:3:") && e.contains("must not depend on `driver/`")
            }),
            "expected pipeline -> driver rejection: {errs:?}"
        );
        assert!(
            errs.iter().any(|e| {
                e.contains("machine_program.omg:1:")
                    && e.contains("representation must not depend on `pipeline/`")
            }),
            "expected representation -> pipeline rejection: {errs:?}"
        );
        assert!(
            errs.iter().any(|e| {
                e.contains("machine_program.omg:2:")
                    && e.contains("representation must not depend on `driver/`")
            }),
            "expected representation -> driver rejection: {errs:?}"
        );
    }

    #[test]
    fn only_native_admission_can_consume_checked_provider_rows_in_the_pipeline() {
        let providers = format!("{PSI_TO_NATIVE_ROOT}/verification/target-providers");
        let admission = format!("{PSI_TO_NATIVE_ROOT}/verification/provider-admission");
        for (index, stage) in super::super::linear_pipeline::NATIVE_STAGES
            .iter()
            .enumerate()
        {
            let (phase, name) = stage_parts(stage);
            let file = format!("{PSI_TO_NATIVE_ROOT}/pipeline/{phase}/{name}/worker.omg");
            assert_eq!(local_dependency(&file, &providers), index == 0);
            assert!(!local_dependency(&file, &admission));
        }
        assert!(!local_dependency(
            &format!("{PSI_TO_NATIVE_ROOT}/representations/example.omg"),
            &providers
        ));
    }

    #[test]
    fn target_abi_driver_composes_hosted_target_siblings_only() {
        let driver = format!("{PSI_TO_NATIVE_ROOT}/targets/target_abi_driver/build.omg");
        assert!(local_dependency(
            &driver,
            &format!("{PSI_TO_NATIVE_ROOT}/targets/runtime-abi")
        ));
        assert!(local_dependency(
            &driver,
            &format!("{PSI_TO_NATIVE_ROOT}/targets/register-environment")
        ));
        assert!(!local_dependency(
            &driver,
            &format!("{PSI_TO_NATIVE_ROOT}/targets/wasm/lower_ops")
        ));
        assert!(!local_dependency(
            &format!("{PSI_TO_NATIVE_ROOT}/targets/target/build.omg"),
            &format!("{PSI_TO_NATIVE_ROOT}/targets/runtime-abi")
        ));
    }

    #[test]
    fn typed_trees_reject_cloned_packages_inside_a_valid_bucket() {
        let mut violations = Vec::new();
        for path in [
            "build.omg",
            "type_records/type_system_indices/build.omg",
            "expressions/operators/primitive_operators_and_visibility/build.omg",
            "expressions/cloned_ast/build.omg",
        ] {
            check_typed_tree_package(&format!("{TYPED_TREES}/{path}"), &mut violations);
        }
        assert_eq!(violations.len(), 1);
        assert!(violations[0].contains("expressions/cloned_ast"));
    }

    #[test]
    fn aligned_bucket_layout_rejects_flat_sibling_directories() {
        let root =
            std::env::temp_dir().join(format!("omega_aligned_bucket_test_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(root.join("source/application/arguments")).unwrap();
        std::fs::create_dir_all(root.join("source/application/unexpected_flat_pkg")).unwrap();

        let mut violations = Vec::new();
        check_aligned_bucket_layout(&root, &mut violations);
        let _ = std::fs::remove_dir_all(&root);

        assert_eq!(violations.len(), 1, "expected 1 violation: {violations:?}");
        assert!(
            violations[0].contains("source/application/unexpected_flat_pkg"),
            "unexpected message: {:?}",
            violations[0]
        );
    }

    #[test]
    fn source_syntax_package_imports_reject_later_stages_and_driver() {
        let reader = format!("{SOURCE_TO_PSI_ROOT}/source-syntax/source_syntax.omg");
        let mut violations = Vec::new();
        check_package_import(
            &reader,
            1,
            &format!("{SOURCE_TO_PSI_ROOT}/representations/tokens"),
            &mut violations,
        );
        check_package_import(
            &reader,
            2,
            &format!(
                "{SOURCE_TO_PSI_ROOT}/pipeline/00_ingest/01_tokens-to-syntax-trees/expressions"
            ),
            &mut violations,
        );
        assert!(
            violations.is_empty(),
            "expected allowed imports: {violations:?}"
        );

        check_package_import(
            &reader,
            3,
            &format!("{SOURCE_TO_PSI_ROOT}/driver/parse_source_batch"),
            &mut violations,
        );
        check_package_import(
            &reader,
            4,
            &format!(
                "{SOURCE_TO_PSI_ROOT}/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program"
            ),
            &mut violations,
        );
        assert_eq!(violations.len(), 2, "expected 2 rejections: {violations:?}");
        assert!(violations[0].contains("driver/parse_source_batch"));
        assert!(violations[1].contains("05_prepared-typed-trees-to-lowered-program"));
    }

    #[test]
    fn stage_representation_boundaries_lock_source_and_native_stages() {
        let stage06 = format!(
            "{SOURCE_TO_PSI_ROOT}/pipeline/03_check/06_lowered-program-to-checked-program/check.omg"
        );
        let stage07 =
            format!("{SOURCE_TO_PSI_ROOT}/pipeline/03_check/07_checked-program-to-psi/publish.omg");
        let native_stage02 = format!(
            "{PSI_TO_NATIVE_ROOT}/pipeline/01_select/02_selected-instructions-to-selected-instructions/opt.omg"
        );
        let native_stage04 = format!(
            "{PSI_TO_NATIVE_ROOT}/pipeline/03_emit/04_bound-framed-machine-to-image/emit.omg"
        );

        let mut violations = Vec::new();
        for file in [&stage06, &stage07] {
            for forbidden in [
                format!("{SOURCE_TO_PSI_ROOT}/representations/syntax-trees"),
                format!("{SOURCE_TO_PSI_ROOT}/representations/symbol-resolved-trees/symbol-table"),
                format!(
                    "{SOURCE_TO_PSI_ROOT}/representations/typed-trees/type_records/type_system_indices"
                ),
                format!("{SOURCE_TO_PSI_ROOT}/representations/tokens"),
            ] {
                check_package_import(file, 1, &forbidden, &mut violations);
            }
        }
        assert_eq!(
            violations.len(),
            8,
            "expected 8 source stage06/07 rejections: {violations:?}"
        );

        violations.clear();
        check_package_import(
            &native_stage02,
            1,
            "source/subsystems/compiler/psi/artifact/wire",
            &mut violations,
        );
        check_package_import(
            &native_stage02,
            2,
            &format!("{PSI_TO_NATIVE_ROOT}/representations/selected-instructions"),
            &mut violations,
        );
        assert_eq!(
            violations.len(),
            1,
            "expected only psi/ rejection in stage 02: {violations:?}"
        );
        assert!(violations[0].contains("source/subsystems/compiler/psi"));

        violations.clear();
        check_package_import(
            &native_stage04,
            1,
            &format!("{PSI_TO_NATIVE_ROOT}/representations/selected-instructions"),
            &mut violations,
        );
        check_package_import(
            &native_stage04,
            2,
            &format!("{PSI_TO_NATIVE_ROOT}/representations/target-vocabulary"),
            &mut violations,
        );
        check_package_import(
            &native_stage04,
            3,
            &format!("{PSI_TO_NATIVE_ROOT}/representations/bound-framed-machine"),
            &mut violations,
        );
        assert_eq!(
            violations.len(),
            2,
            "expected 2 stage 04 rejections: {violations:?}"
        );
        assert!(violations[0].contains("representations/selected-instructions"));
        assert!(violations[1].contains("representations/target-vocabulary"));
    }
}
