//! Enforce the uniform two-level `pipeline/<NN_phase>/<NN_stage>/` layout and
//! stage DAG for the Omega-written compiler under `source/subsystems/compiler/`
//! (`wiki/drafts/designs/compiler_pipeline_architecture.md`).
//!
//! Existing flat root files are tracked in a shrinking legacy allowlist so
//! incremental split PRs stay green while forbidding new root monoliths,
//! undeclared pipeline directories, cross-stage imports, and source leaks into
//! `03_check/`.

use super::{
    collect_files_with_ext, normalize_lexical, parse_build_path_location, parse_omega_use_package,
    read_audited_source,
};
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

const SOURCE_TO_PSI_ROOT: &str = "source/subsystems/compiler/source-to-psi";
const PSI_TO_NATIVE_ROOT: &str = "source/subsystems/compiler/psi-to-native";

const SOURCE_TO_PSI_STAGES: &[(&str, &str)] = &[
    ("00_ingest", "00_source-bytes-to-token-stream"),
    ("00_ingest", "01_token-stream-to-parsed-program"),
    ("00_ingest", "02_parsed-program-to-resolved-program"),
    ("01_analyze", "00_resolved-program-to-typed-program"),
    ("01_analyze", "01_typed-program-to-prepared-program"),
    ("02_lower", "00_prepared-program-to-lowered-psi"),
    ("03_check", "00_lowered-psi-to-checked-psi"),
    ("03_check", "01_checked-psi-to-checked-psi"),
    ("03_check", "02_checked-psi-to-published-psi"),
];

const PSI_TO_NATIVE_STAGES: &[(&str, &str)] = &[
    ("00_admit", "00_published-psi-to-target-program"),
    ("01_select", "00_target-program-to-target-operations"),
    ("01_select", "01_target-operations-to-target-operations"),
    ("02_allocate", "00_target-operations-to-machine-program"),
    ("02_allocate", "01_machine-program-to-machine-program"),
    ("03_emit", "00_machine-program-to-verified-image"),
];

/// Shrinking allowlist of pre-migration root `.omg` files under
/// `source/subsystems/compiler/source-to-psi/`. Delete entries as files move
/// into `pipeline/`; never add new root monoliths.
const SOURCE_TO_PSI_LEGACY_ROOT_FILES: &[&str] = &[];

/// Shrinking allowlist of pre-migration root `.omg` files under
/// `source/subsystems/compiler/psi-to-native/`.
const PSI_TO_NATIVE_LEGACY_ROOT_FILES: &[&str] = &[];

/// Legacy monolith entry files that new stage packages under `pipeline/` must
/// never reach back into.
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
    stages: &'static [(&'static str, &'static str)],
    legacy_root_files: &'static [&'static str],
    source_free_phase: Option<&'static str>,
}

const COMPILER_HALVES: &[CompilerHalfSpec] = &[
    CompilerHalfSpec {
        root: SOURCE_TO_PSI_ROOT,
        package_name: "compiler_source_to_psi",
        stages: SOURCE_TO_PSI_STAGES,
        legacy_root_files: SOURCE_TO_PSI_LEGACY_ROOT_FILES,
        source_free_phase: Some("03_check"),
    },
    CompilerHalfSpec {
        root: PSI_TO_NATIVE_ROOT,
        package_name: "compiler_psi_to_native",
        stages: PSI_TO_NATIVE_STAGES,
        legacy_root_files: PSI_TO_NATIVE_LEGACY_ROOT_FILES,
        source_free_phase: None,
    },
];

fn stage_index_of(rel: &str, spec: &CompilerHalfSpec) -> Option<usize> {
    let prefix = format!("{}/pipeline/", spec.root);
    let rest = rel.strip_prefix(&prefix)?;
    let mut parts = rest.split('/');
    let phase = parts.next()?;
    let stage = parts.next()?;
    spec.stages
        .iter()
        .position(|&(p, s)| p == phase && s == stage)
}

fn parse_use_target(line: &str) -> Option<&str> {
    let code = line.split("//").next().unwrap_or(line).trim_start();
    let rest = code.strip_prefix("use ")?.trim_start();
    let end = rest
        .find(|ch: char| ch.is_whitespace() || ch == ';')
        .unwrap_or(rest.len());
    let target = &rest[..end];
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
            if !matches!(name.as_str(), "driver" | "pipeline" | "representations") {
                violations.push(format!(
                    "{}/{}: unexpected directory in Omega compiler half (expected driver, pipeline, or representations)",
                    spec.root, name
                ));
            }
            continue;
        }
        if kind.is_file()
            && name.ends_with(".omg")
            && name != "build.omg"
            && !name.ends_with("_test.omg")
            && !spec.legacy_root_files.contains(&name.as_str())
        {
            violations.push(format!(
                "{}/{}: new root .omg file is forbidden; place stage code under {}/pipeline/<NN_phase>/<NN_stage>/ or driver/",
                spec.root, name, spec.root
            ));
        }
    }

    let pipeline_dir = half_dir.join("pipeline");
    if !pipeline_dir.is_dir() {
        return;
    }
    let mut allowed_phases: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for &(phase, stage) in spec.stages {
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
        let rel = path
            .strip_prefix(root)
            .unwrap_or(&path)
            .to_string_lossy()
            .replace('\\', "/");
        let Some(owner_idx) = stage_index_of(&rel, spec) else {
            continue;
        };
        let (owner_phase, owner_stage) = spec.stages[owner_idx];
        let Some(text) = read_audited_source(&path, &rel, violations) else {
            continue;
        };
        let is_build_file = path.file_name().is_some_and(|name| name == "build.omg");
        let parent_rel = Path::new(&rel).parent().unwrap_or_else(|| Path::new(""));

        for (index, line) in text.lines().enumerate() {
            let line_no = index + 1;
            if let Some(pkg) = parse_omega_use_package(line)
                && spec.source_free_phase == Some(owner_phase)
                && pkg == "omega_source"
            {
                violations.push(format!(
                    "{rel}:{line_no}: source-free phase `{owner_phase}` must not import `{{omega_source}}`"
                ));
            }
            if let Some(target) = parse_use_target(line) {
                check_use_targets(target, parent_rel, spec, |resolved| {
                    check_stage_target(
                        &rel,
                        line_no,
                        owner_idx,
                        owner_phase,
                        owner_stage,
                        resolved,
                        spec,
                        violations,
                    );
                });
            }
            if is_build_file && let Some(location) = parse_build_path_location(line) {
                let resolved = normalize_lexical(&parent_rel.join(location));
                if spec.source_free_phase == Some(owner_phase)
                    && resolved == "source/subsystems/source"
                {
                    violations.push(format!(
                        "{rel}:{line_no}: source-free phase `{owner_phase}` must not depend on `source/subsystems/source`"
                    ));
                }
                check_stage_target(
                    &rel,
                    line_no,
                    owner_idx,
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

fn check_half_representation_edges(
    root: &Path,
    spec: &CompilerHalfSpec,
    violations: &mut Vec<String>,
) {
    let reps_dir = root.join(spec.root).join("representations");
    if !reps_dir.is_dir() {
        return;
    }
    let mut files = Vec::new();
    collect_files_with_ext(&reps_dir, "omg", &mut files, violations);
    for path in files {
        let rel = path
            .strip_prefix(root)
            .unwrap_or(&path)
            .to_string_lossy()
            .replace('\\', "/");
        let Some(text) = read_audited_source(&path, &rel, violations) else {
            continue;
        };
        let is_build_file = path.file_name().is_some_and(|name| name == "build.omg");
        let parent_rel = Path::new(&rel).parent().unwrap_or_else(|| Path::new(""));

        for (index, line) in text.lines().enumerate() {
            let line_no = index + 1;
            if let Some(target) = parse_use_target(line) {
                check_use_targets(target, parent_rel, spec, |resolved| {
                    check_representation_target(&rel, line_no, resolved, spec, violations);
                });
            }
            if is_build_file && let Some(location) = parse_build_path_location(line) {
                let resolved = normalize_lexical(&parent_rel.join(location));
                check_representation_target(&rel, line_no, &resolved, spec, violations);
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
            let (dep_phase, dep_stage) = spec.stages[dep_idx];
            violations.push(format!(
                "{rel}:{line_no}: stage `{owner_phase}/{owner_stage}` must not depend on stage `{dep_phase}/{dep_stage}`; exchange data through representations and let driver orchestrate stages"
            ));
        }
        return;
    }
    if is_under_subdir(resolved, spec.root, "driver") {
        violations.push(format!(
            "{rel}:{line_no}: stage `{owner_phase}/{owner_stage}` must not depend on `driver/`; let driver orchestrate stages"
        ));
        return;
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
    if is_under_subdir(resolved, spec.root, "driver") {
        violations.push(format!(
            "{rel}:{line_no}: representation must not depend on `driver/`"
        ));
        return;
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

/// Audit `source/subsystems/compiler/{source-to-psi,psi-to-native}` layout and
/// stage-to-stage DAG rules.
pub(super) fn violations(root: &Path) -> Vec<String> {
    let mut violations = Vec::new();
    for spec in COMPILER_HALVES {
        check_half_layout(root, spec, &mut violations);
        check_half_stage_edges(root, spec, &mut violations);
        check_half_representation_edges(root, spec, &mut violations);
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
    fn allows_valid_two_level_stage_layout_and_representation_imports() {
        let root = temp_root("valid");
        let ingest = root.join(
            "source/subsystems/compiler/source-to-psi/pipeline/00_ingest/01_token-stream-to-parsed-program",
        );
        let check = root.join(
            "source/subsystems/compiler/source-to-psi/pipeline/03_check/00_lowered-psi-to-checked-psi",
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
            "use {compiler_foundation}/flat_ir.omg as fir;\nuse {compiler_math_kernel}/typing.omg as ty;\n",
        )
        .unwrap();

        let errs = violations(&root);
        let _ = fs::remove_dir_all(&root);
        assert!(errs.is_empty(), "unexpected violations: {errs:?}");
    }

    #[test]
    fn rejects_new_root_monolith_and_undeclared_pipeline_dirs() {
        let root = temp_root("layout-bad");
        let half = root.join("source/subsystems/compiler/source-to-psi");
        fs::create_dir_all(half.join("pipeline/99_rogue")).unwrap();
        fs::create_dir_all(half.join("pipeline/00_ingest/99_extra-stage")).unwrap();
        fs::write(half.join("new_monolith.omg"), "").unwrap();

        let errs = violations(&root);
        let _ = fs::remove_dir_all(&root);
        assert!(
            errs.iter().any(|e| e.contains("new_monolith.omg")),
            "expected new root monolith rejection: {errs:?}"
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
            "source/subsystems/compiler/source-to-psi/pipeline/01_analyze/00_resolved-program-to-typed-program",
        );
        let check = root.join(
            "source/subsystems/compiler/source-to-psi/pipeline/03_check/00_lowered-psi-to-checked-psi",
        );
        fs::create_dir_all(&analyze).unwrap();
        fs::create_dir_all(&check).unwrap();
        fs::write(
            analyze.join("typecheck.omg"),
            "use {compiler_source_to_psi}/pipeline/02_lower/00_prepared-program-to-lowered-psi/lower.omg as low;\n\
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
    fn psi_to_native_enforces_layout_cross_stage_and_legacy_back_edge_rules() {
        let valid_root = temp_root("psi-to-native-valid");
        let valid_half = valid_root.join("source/subsystems/compiler/psi-to-native");
        let admit = valid_half.join("pipeline/00_admit/00_published-psi-to-target-program");
        let emit = valid_half.join("pipeline/03_emit/00_machine-program-to-verified-image");
        fs::create_dir_all(valid_half.join("driver")).unwrap();
        fs::create_dir_all(valid_half.join("representations")).unwrap();
        fs::create_dir_all(&admit).unwrap();
        fs::create_dir_all(&emit).unwrap();
        fs::write(valid_half.join("build.omg"), "").unwrap();
        fs::write(valid_half.join("driver/driver.omg"), "").unwrap();
        fs::write(valid_half.join("representations/target_program.omg"), "").unwrap();
        fs::write(valid_half.join("pipeline/README.md"), "").unwrap();
        fs::write(
            admit.join("admit.omg"),
            "use {compiler_foundation}/flat_ir.omg as fir;\n\
             use {compiler_psi_to_native}/representations/target_program.omg as target;\n",
        )
        .unwrap();
        fs::write(
            emit.join("emit.omg"),
            "use {compiler_psi_to_native}/representations/target_program.omg as target;\n",
        )
        .unwrap();

        let valid_errs = violations(&valid_root);
        let _ = fs::remove_dir_all(&valid_root);
        assert!(
            valid_errs.is_empty(),
            "unexpected psi-to-native violations: {valid_errs:?}"
        );

        let bad_root = temp_root("psi-to-native-bad");
        let bad_half = bad_root.join("source/subsystems/compiler/psi-to-native");
        let select = bad_half.join("pipeline/01_select/00_target-program-to-target-operations");
        fs::create_dir_all(bad_half.join("pipeline/99_rogue")).unwrap();
        fs::create_dir_all(bad_half.join("pipeline/00_admit/99_extra-stage")).unwrap();
        fs::create_dir_all(&select).unwrap();
        fs::write(bad_half.join("emit.omg"), "").unwrap();
        fs::write(
            select.join("select.omg"),
            "use {compiler_psi_to_native}/pipeline/02_allocate/00_target-operations-to-machine-program/alloc.omg as alloc;\n\
             use {compiler_psi_to_native}/emit.omg as old_emit;\n",
        )
        .unwrap();

        let errs = violations(&bad_root);
        let _ = fs::remove_dir_all(&bad_root);
        assert!(
            errs.iter()
                .any(|e| e.contains("emit.omg") && e.contains("forbidden")),
            "expected root monolith rejection for emit.omg: {errs:?}"
        );
        assert!(
            errs.iter().any(|e| e.contains("99_rogue")),
            "expected undeclared phase rejection: {errs:?}"
        );
        assert!(
            errs.iter().any(|e| e.contains("99_extra-stage")),
            "expected undeclared stage rejection: {errs:?}"
        );
        assert!(
            errs.iter().any(|e| e.contains("must not depend on stage")),
            "expected cross-stage rejection: {errs:?}"
        );
        assert!(
            errs.iter()
                .any(|e| e.contains("legacy monolith `emit.omg`")),
            "expected legacy monolith back-edge rejection: {errs:?}"
        );
    }

    #[test]
    fn rejects_unbraced_package_root_relative_cross_stage_legacy_and_driver_edges() {
        let ok_root = temp_root("unbraced-valid");
        let ok_half = ok_root.join("source/subsystems/compiler/psi-to-native");
        let ok_emit = ok_half.join("pipeline/03_emit/00_machine-program-to-verified-image");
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
             use pipeline/03_emit/00_machine-program-to-verified-image/unwind_debug.omg as ud;\n",
        )
        .unwrap();
        let ok_errs = violations(&ok_root);
        let _ = fs::remove_dir_all(&ok_root);
        assert!(ok_errs.is_empty(), "unexpected violations: {ok_errs:?}");

        let bad_root = temp_root("unbraced-bad");
        let bad_half = bad_root.join("source/subsystems/compiler/psi-to-native");
        let bad_emit = bad_half.join("pipeline/03_emit/00_machine-program-to-verified-image");
        let bad_reps = bad_half.join("representations");
        fs::create_dir_all(&bad_emit).unwrap();
        fs::create_dir_all(&bad_reps).unwrap();
        fs::write(
            bad_emit.join("image_elf64.omg"),
            "use pipeline/01_select/00_target-program-to-target-operations/select_x64.omg as sel;\n\
             use emit.omg as old_emit;\n\
             use driver/driver.omg as drv;\n",
        )
        .unwrap();
        fs::write(
            bad_reps.join("machine_program.omg"),
            "use pipeline/00_admit/00_published-psi-to-target-program/admit_target.omg as admit;\n\
             use driver/driver.omg as drv;\n",
        )
        .unwrap();

        let errs = violations(&bad_root);
        let _ = fs::remove_dir_all(&bad_root);
        assert!(
            errs.iter().any(|e| {
                e.contains("image_elf64.omg:1:")
                    && e.contains("must not depend on stage `01_select/00_target-program-to-target-operations`")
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
