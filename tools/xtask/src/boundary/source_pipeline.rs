//! Enforce the uniform two-level `pipeline/<NN_phase>/<NN_stage>/` layout and
//! stage DAG for the Omega-written compiler under `source/subsystems/compiler/`
//! (`wiki/drafts/designs/compiler_pipeline_architecture.md`).
//!
//! All 20 pre-migration root files have moved into `pipeline/`, so non-test
//! root `.omg` files (aside from `build.omg`), undeclared pipeline directories,
//! cross-stage imports, and source leaks into `03_check/` are all forbidden.

use super::{
    collect_files_with_ext, normalize_lexical, parse_build_path_location, parse_omega_use_package,
    read_audited_source,
};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

const SOURCE_TO_PSI_ROOT: &str = "source/subsystems/compiler/source-to-psi";
const PSI_TO_NATIVE_ROOT: &str = "source/subsystems/compiler/psi-to-native";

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
    stages: &'static [&'static str],
    source_free_phase: Option<&'static str>,
    allowed_subdirs: &'static [&'static str],
}

const COMPILER_HALVES: &[CompilerHalfSpec] = &[
    CompilerHalfSpec {
        root: SOURCE_TO_PSI_ROOT,
        package_name: "compiler_source_to_psi",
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
        package_name: "compiler_psi_to_native",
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
/// driver and single-file syntax reader compose stages. A representation cannot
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
        if relative.starts_with("driver/parse_source_batch/") {
            return provider == "representations/source-files";
        }
        return match (area(relative), area(provider)) {
            (Some("source-syntax"), Some("pipeline")) => {
                spec.root == SOURCE_TO_PSI_ROOT
                    && matches!(stage_index_of(dependency, spec), Some(0 | 1))
            }
            (Some("verification"), Some("verification")) => spec.root == PSI_TO_NATIVE_ROOT,
            (Some("pipeline"), Some("pipeline")) => stage_index_of(file, spec)
                .is_some_and(|owner| stage_index_of(dependency, spec) == Some(owner)),
            (Some("driver"), Some("driver" | "pipeline" | "representations"))
            | (Some("pipeline" | "representations"), Some("representations"))
            | (Some("compile_time_invocations"), Some("compile_time_invocations")) => true,
            (Some("targets"), Some("targets")) => {
                relative.starts_with("targets/wasm/") && provider.starts_with("targets/wasm/")
            }
            _ => false,
        };
    }
    false
}

fn parse_use_target(line: &str) -> Option<&str> {
    let code = line.split("//").next().unwrap_or(line).trim_start();
    let import_text = code.strip_prefix("use ")?.trim_start();
    let target_end_offset = import_text
        .find(|character: char| character.is_whitespace() || character == ';')
        .unwrap_or(import_text.len());
    let target = &import_text[..target_end_offset];
    if target.is_empty() {
        None
    } else {
        Some(target)
    }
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

fn check_use_targets(
    target: &str,
    parent_rel: &Path,
    spec: &CompilerHalfSpec,
    mut check: impl FnMut(&str),
) {
    if let Some(subpath) = target.strip_prefix(&format!("{{{}}}/", spec.package_name)) {
        let resolved = normalize_lexical(&Path::new(spec.root).join(subpath));
        check(&resolved);
    } else if !target.starts_with('{') {
        let file_resolved = normalize_lexical(&parent_rel.join(target));
        check(&file_resolved);
        let pkg_resolved = normalize_lexical(&Path::new(spec.root).join(target));
        if pkg_resolved != file_resolved {
            check(&pkg_resolved);
        }
    }
}

fn check_half_stage_edges(root: &Path, spec: &CompilerHalfSpec, violations: &mut Vec<String>) {
    let pipeline_dir = root.join(spec.root).join("pipeline");
    if !pipeline_dir.is_dir() {
        return;
    }
    let mut files = Vec::new();
    collect_files_with_ext(&pipeline_dir, "omg", &mut files, violations);
    for path in files {
        let relative_path = path
            .strip_prefix(root)
            .unwrap_or(&path)
            .to_string_lossy()
            .replace('\\', "/");
        let Some(owner_stage_index) = stage_index_of(&relative_path, spec) else {
            continue;
        };
        let (owner_phase, owner_stage) = stage_parts(spec.stages[owner_stage_index]);
        let Some(text) = read_audited_source(&path, &relative_path, violations) else {
            continue;
        };
        let is_build_file = path.file_name().is_some_and(|name| name == "build.omg");
        let relative_parent = Path::new(&relative_path)
            .parent()
            .unwrap_or_else(|| Path::new(""));

        for (index, line) in text.lines().enumerate() {
            let line_no = index + 1;
            if let Some(package_name) = parse_omega_use_package(line)
                && spec.source_free_phase == Some(owner_phase)
                && package_name == "omega_source"
            {
                violations.push(format!(
                    "{relative_path}:{line_no}: source-free phase `{owner_phase}` must not import `{{omega_source}}`"
                ));
            }
            if let Some(target) = parse_use_target(line) {
                check_use_targets(target, relative_parent, spec, |resolved| {
                    check_stage_target(
                        &relative_path,
                        line_no,
                        owner_stage_index,
                        owner_phase,
                        owner_stage,
                        resolved,
                        spec,
                        violations,
                    );
                });
            }
            if is_build_file && let Some(location) = parse_build_path_location(line) {
                let resolved = normalize_lexical(&relative_parent.join(location));
                if spec.source_free_phase == Some(owner_phase)
                    && resolved == "source/subsystems/source"
                {
                    violations.push(format!(
                        "{relative_path}:{line_no}: source-free phase `{owner_phase}` must not depend on `source/subsystems/source`"
                    ));
                }
                check_stage_target(
                    &relative_path,
                    line_no,
                    owner_stage_index,
                    owner_phase,
                    owner_stage,
                    &resolved,
                    spec,
                    violations,
                );
            }
        }
    }
}

fn check_support_edges(
    root: &Path,
    spec: &CompilerHalfSpec,
    area: &str,
    check_target: fn(&str, usize, &str, &CompilerHalfSpec, &mut Vec<String>),
    violations: &mut Vec<String>,
) {
    let directory = root.join(spec.root).join(area);
    if !directory.is_dir() {
        return;
    }
    let mut files = Vec::new();
    collect_files_with_ext(&directory, "omg", &mut files, violations);
    for path in files {
        let relative_path = path
            .strip_prefix(root)
            .unwrap_or(&path)
            .to_string_lossy()
            .replace('\\', "/");
        let Some(text) = read_audited_source(&path, &relative_path, violations) else {
            continue;
        };
        let is_build_file = path.file_name().is_some_and(|name| name == "build.omg");
        let relative_parent = Path::new(&relative_path)
            .parent()
            .unwrap_or_else(|| Path::new(""));

        for (index, line) in text.lines().enumerate() {
            let line_no = index + 1;
            if let Some(target) = parse_use_target(line) {
                check_use_targets(target, relative_parent, spec, |resolved| {
                    check_target(&relative_path, line_no, resolved, spec, violations);
                });
            }
            if is_build_file && let Some(location) = parse_build_path_location(line) {
                let resolved = normalize_lexical(&relative_parent.join(location));
                check_target(&relative_path, line_no, &resolved, spec, violations);
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn check_stage_target(
    rel: &str,
    line_no: usize,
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
    }
}

// Like Rust's source-syntax reader, this facade composes only the lexer and
// parser. Its integration tests use the same two stages.
fn check_reader_target(
    rel: &str,
    line_no: usize,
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

fn check_representation_target(
    rel: &str,
    line_no: usize,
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

/// Audit `source/subsystems/compiler/{source-to-psi,psi-to-native}` layout and
/// stage-to-stage DAG rules.
pub(super) fn violations(root: &Path) -> Vec<String> {
    let mut violations = Vec::new();
    check_retired_foundation_psi_files(root, &mut violations);
    for spec in COMPILER_HALVES {
        check_half_layout(root, spec, &mut violations);
        check_half_stage_edges(root, spec, &mut violations);
        check_support_edges(
            root,
            spec,
            "representations",
            check_representation_target,
            &mut violations,
        );
        if spec.root == SOURCE_TO_PSI_ROOT {
            check_support_edges(
                root,
                spec,
                "source-syntax",
                check_reader_target,
                &mut violations,
            );
        }
    }
    violations.sort();
    violations
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;
    use std::sync::atomic::{AtomicU64, Ordering};

    static TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

    #[test]
    fn registration_only_checks_the_path_and_does_not_authorize_imports() {
        let root = temp_root("registration");
        let interpreter = root.join("source/subsystems/interpreter");
        for provider in ["host/host-imports", "other"] {
            let package = interpreter.join(provider);
            fs::create_dir_all(&package).unwrap();
            fs::write(
                package.join("build.omg"),
                r#"builder.product = BuildProduct::Package { name: "interpreter_host_imports" };"#,
            )
            .unwrap();
        }
        fs::write(
            interpreter.join("build.omg"),
            "let host = Source::Path { location: \"host/host-imports\" };\n\
             let other = Source::Path { location: \"other\" };\n\
             use {interpreter_host_imports}/host.omg;\n",
        )
        .unwrap();
        let findings = super::super::source_subsystem_violations(&root);
        assert_eq!(findings.len(), 2, "{findings:?}");
        assert!(findings[0].contains("build.omg:2"));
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
        fs::write(
            helper.join("build.omg"),
            r#"builder.product = BuildProduct::Package { name: "helper" };"#,
        )
        .unwrap();
        let import = "use {helper}/helper.omg;";
        let register =
            |location: &str| format!(r#"let input = Source::Path {{ location: "{location}" }};"#);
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
                .contains("psi-to-native/compile_time_invocations: unexpected directory")),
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
    fn rejects_new_root_monolith_and_undeclared_pipeline_dirs() {
        let root = temp_root("layout-bad");
        let half = root.join("source/subsystems/compiler/source-to-psi");
        let native_half = root.join("source/subsystems/compiler/psi-to-native");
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
            errs.iter().any(|e| e.contains("psi-to-native/emit.omg")),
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
        let ok_half = ok_root.join("source/subsystems/compiler/psi-to-native");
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
        let bad_half = bad_root.join("source/subsystems/compiler/psi-to-native");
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
}
