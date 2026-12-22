/*
Support submodule of `boundary` that enforces the Rust compiler's numbered
pipeline directory layout, stage ordering, product-issuer exclusivity,
`_recycling` isolation, and retired cloned-AST bans from Cargo metadata.
*/
use super::{Metadata, native_stages, normalize_relative, production_edges, under};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::path::Path;

fn recycled(root: &str, path: &str) -> bool {
    Path::new(path)
        .strip_prefix(root)
        .is_ok_and(|relative| relative.iter().any(|component| component == "_recycling"))
}

pub(super) const NATIVE_STAGES: [&str; 5] = [
    "source-rust/subsystems/compiler/psi-to-code/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations",
    "source-rust/subsystems/compiler/psi-to-code/pipeline/01_select/01_abstract-operations-to-selected-instructions",
    "source-rust/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions",
    "source-rust/subsystems/compiler/psi-to-code/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine",
    "source-rust/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image",
];
pub(super) const SOURCE_DRIVER: &str = "source-rust/subsystems/compiler/source-to-psi";
const SOURCE_PIPELINE: &str = "source-rust/subsystems/compiler/source-to-psi/pipeline";
const NATIVE_PIPELINE: &str = "source-rust/subsystems/compiler/psi-to-code/pipeline";
const REPRESENTATIONS: [&str; 2] = [
    "source-rust/subsystems/compiler/source-to-psi/representations",
    "source-rust/subsystems/compiler/psi-to-code/representations",
];

const RETIRED: [&str; 6] = [
    "source-rust/subsystems/compiler/psi-to-code/saved-inputs",
    "omega-rust/omega/compilation/pipeline/07_native-layout",
    "omega-rust/omega/compilation/backend",
    "omega-rust/omega/compilation/realization",
    "omega-rust/omega/foundation",
    "source-rust/subsystems/compiler/source-to-psi/driver/resolve_and_type",
];
pub(super) const TEXT_READER: &str = "source-rust/subsystems/compiler/source-to-psi/source-syntax";

pub(super) const FRONTEND: [&str; 4] = [
    "source-rust/subsystems/compiler/source-to-psi/pipeline/00_ingest/00_source-files-to-tokens",
    "source-rust/subsystems/compiler/source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees",
    "source-rust/subsystems/compiler/source-to-psi/representations/tokens",
    "source-rust/subsystems/compiler/source-to-psi/representations/syntax-trees",
];

pub(super) const PSI_STAGES: [&str; 8] = [
    FRONTEND[0],
    FRONTEND[1],
    "source-rust/subsystems/compiler/source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees",
    "source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees",
    "source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees",
    "source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program",
    "source-rust/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program",
    "source-rust/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi",
];

/// A representation is the record one stage hands the next, so it may not link
/// a numbered stage, directly or through a helper: every reader of the record
/// would then compile that stage's code, and the pipeline order would no longer
/// say which stage made a decision. Move the type or target definition the
/// representation needs into `representations/` or `targets/` instead.
///
/// Whether `dependency` belongs to a numbered source or native stage.
fn numbered_stage(dependency: &str) -> bool {
    under(dependency, &PSI_STAGES) || under(dependency, &NATIVE_STAGES)
}

// Variant declaration order is load-bearing for `PartialOrd`: `Source` precedes
// `Native`, which precedes `ProductPublication`, and `SOURCE_DRIVER` uses
// `Source(usize::MAX)` so it orders above every numbered source stage.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Phase {
    Source(usize),
    Native(usize),
    ProductPublication,
}

impl Phase {
    fn native_number(self) -> Option<usize> {
        match self {
            Self::Native(index) => Some(index),
            _ => None,
        }
    }
}

fn stage(path: &str) -> Option<Phase> {
    if path == SOURCE_DRIVER {
        return Some(Phase::Source(usize::MAX));
    }
    if let Some(index) = PSI_STAGES.iter().position(|root| under(path, &[*root])) {
        return Some(Phase::Source(index));
    }
    if under(path, &[native_stages::PRODUCT_PUBLICATION]) {
        return Some(Phase::ProductPublication);
    }
    NATIVE_STAGES
        .iter()
        .position(|root| under(path, &[*root]))
        .map(Phase::Native)
}

/// The crate that lets a source stage issue its product, the number of the
/// stage that produces it, and the representation whose constructor asks for
/// the capability. A product can be built only where its issuer is linked, so
/// no other package may link one, in a test either.
const SOURCE_PRODUCT_ISSUERS: [(&str, usize, &str); 4] = [
    (
        "source-rust/subsystems/compiler/source-to-psi/representations/prepared-source/issuer",
        4,
        "source-rust/subsystems/compiler/source-to-psi/representations/prepared-source",
    ),
    (
        "source-rust/subsystems/compiler/source-to-psi/representations/lowered-source-publication/issuer",
        5,
        "source-rust/subsystems/compiler/source-to-psi/representations/lowered-source-publication",
    ),
    (
        "source-rust/subsystems/compiler/source-to-psi/representations/checked-program/issuer",
        6,
        "source-rust/subsystems/compiler/source-to-psi/representations/checked-program",
    ),
    (
        "source-rust/subsystems/compiler/source-to-psi/representations/published-source-invocation/issuer",
        7,
        "source-rust/subsystems/compiler/source-to-psi/representations/published-source-invocation",
    ),
];

/// Whether `owner` may link `dependency` when that is a product issuer.
fn may_issue(owner: &str, dependency: &str) -> bool {
    SOURCE_PRODUCT_ISSUERS
        .iter()
        .find(|(issuer, ..)| *issuer == dependency)
        .is_none_or(|(_, stage, representation)| {
            owner == *representation || under(owner, &[PSI_STAGES[*stage]])
        })
}

/// A source stage reads the representation an earlier stage produced. Linking
/// that stage's crate instead lets it call the code that made the decision, so
/// a wrong answer could come from either place. Move the type the stage reads
/// into `representations/`. The Build text reader is not a stage: it runs the
/// lexer and parser on purpose.
fn links_another_source_stage(start: &str, dependency: &str) -> bool {
    let number = |path: &str| PSI_STAGES.iter().position(|root| under(path, &[*root]));
    if dependency == TEXT_READER {
        return number(start).is_some();
    }
    start != TEXT_READER
        && number(start)
            .zip(number(dependency))
            .is_some_and(|(owner, linked)| owner != linked)
}

const SOURCE_FILES: &str =
    "source-rust/subsystems/compiler/source-to-psi/representations/source-files";
const SYMBOL_RESOLVED_TREES: &str =
    "source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees";
const SOURCE_DECLARATIONS: &str = "source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/declarations";
const SOURCE_SYMBOL_TABLE: &str = "source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol-table";
const TYPED_TREES: &str =
    "source-rust/subsystems/compiler/source-to-psi/representations/typed-trees";
const PREPARED_SOURCE: &str =
    "source-rust/subsystems/compiler/source-to-psi/representations/prepared-source";
const LOWERED_PROGRAM: &str =
    "source-rust/subsystems/compiler/source-to-psi/representations/lowered-program";
const LOWERED_SOURCE_PUBLICATION: &str =
    "source-rust/subsystems/compiler/source-to-psi/representations/lowered-source-publication";
const CHECKED_PROGRAM: &str =
    "source-rust/subsystems/compiler/source-to-psi/representations/checked-program";
const PUBLISHED_SOURCE_INVOCATION: &str =
    "source-rust/subsystems/compiler/source-to-psi/representations/published-source-invocation";
const PUBLISHED_TARGET_PROVIDERS: &str =
    "source-rust/subsystems/compiler/source-to-psi/representations/published-target-providers";
const PROVIDER_CHOICE_INPUTS: &str =
    "source-rust/subsystems/compiler/source-to-psi/representations/provider-choice-inputs";
const EVALUATION_RECEIPTS: &str =
    "source-rust/subsystems/compiler/source-to-psi/representations/evaluation-receipts";
const RETAINED_PRODUCT_SELECTIONS: &str =
    "source-rust/subsystems/compiler/source-to-psi/representations/retained-product-selections";

/// Representations retired before source-free checking and lowered/checked storage.
const SOURCE_LEVEL_REPRESENTATIONS: [&str; 11] = [
    FRONTEND[2],
    FRONTEND[3],
    SYMBOL_RESOLVED_TREES,
    TYPED_TREES,
    PREPARED_SOURCE,
    LOWERED_SOURCE_PUBLICATION,
    PUBLISHED_SOURCE_INVOCATION,
    PUBLISHED_TARGET_PROVIDERS,
    PROVIDER_CHOICE_INPUTS,
    EVALUATION_RECEIPTS,
    RETAINED_PRODUCT_SELECTIONS,
];

fn source_stage_number(path: &str) -> Option<usize> {
    PSI_STAGES.iter().position(|root| under(path, &[*root]))
}

/// The stage index that owns a source representation crate (or `8` for driver-only
/// handoffs that sit above all numbered source stages).
fn source_representation_stage(path: &str) -> Option<usize> {
    if path == FRONTEND[2] {
        Some(0)
    } else if under(path, &[FRONTEND[3]]) {
        Some(1)
    } else if under(path, &[SYMBOL_RESOLVED_TREES]) {
        Some(2)
    } else if under(path, &[TYPED_TREES]) {
        Some(3)
    } else if under(path, &[PREPARED_SOURCE]) {
        Some(4)
    } else if under(path, &[LOWERED_PROGRAM, LOWERED_SOURCE_PUBLICATION]) {
        Some(5)
    } else if under(path, &[CHECKED_PROGRAM]) {
        Some(6)
    } else if under(
        path,
        &[
            PUBLISHED_SOURCE_INVOCATION,
            PUBLISHED_TARGET_PROVIDERS,
            PROVIDER_CHOICE_INPUTS,
        ],
    ) {
        Some(7)
    } else if under(path, &[EVALUATION_RECEIPTS, RETAINED_PRODUCT_SELECTIONS]) {
        Some(8)
    } else {
        None
    }
}

fn forbidden_frontend(start: &str, dependency: &str) -> bool {
    let [lexer, parser, tokens, syntax] = FRONTEND;
    if links_another_source_stage(start, dependency) {
        return true;
    }
    if start == TEXT_READER {
        return stage(dependency).is_some() && ![lexer, parser].contains(&dependency);
    }
    if under(start, &[SOURCE_FILES]) {
        return source_representation_stage(dependency).is_some();
    }
    // Source-free checking, lowered/checked representations, and native-handoff
    // target-provider records never link source-level representations.
    if under(
        start,
        &[
            PSI_STAGES[6],
            LOWERED_PROGRAM,
            CHECKED_PROGRAM,
            PUBLISHED_TARGET_PROVIDERS,
        ],
    ) && !under(dependency, &[start])
        && under(dependency, &SOURCE_LEVEL_REPRESENTATIONS)
    {
        return true;
    }
    let owner_stage = source_stage_number(start);
    let owner_repr = source_representation_stage(start);
    let Some(dep_repr) = source_representation_stage(dependency) else {
        return false;
    };
    // No numbered source stage or source representation may reach a representation
    // owned by a later stage (including driver-only handoffs at stage 8).
    if owner_stage
        .or(owner_repr)
        .is_some_and(|owner| dep_repr > owner)
    {
        return true;
    }
    // Token streams end at parsing (stage 01).
    if dependency == tokens
        && (owner_stage.is_some_and(|owner| owner >= 2)
            || owner_repr.is_some_and(|owner| owner >= 1))
    {
        return true;
    }
    // Frozen syntax trees and resolved side-tables flow through lowering (stage 05)
    // and drop at the translation cliff before checking (stage 06); downstream
    // representation crates and shared declaration/symbol-table subcrates never
    // reach back into them. Stages 06 and 07 also never depend on `source-symbol-table`.
    let retired_tree = under(dependency, &[syntax]) || dependency == SYMBOL_RESOLVED_TREES;
    (retired_tree
        && (owner_stage.is_some_and(|owner| owner >= 6)
            || owner_repr.is_some_and(|owner| owner >= 3)
            || under(start, &[SOURCE_DECLARATIONS, SOURCE_SYMBOL_TABLE])))
        || (owner_stage.is_some_and(|owner| owner >= 6)
            && under(dependency, &[SOURCE_SYMBOL_TABLE]))
}

/// A module included from the driver need not be a Cargo package. Check the
/// physical directories as well as Cargo metadata to catch both kinds of additions.
/// Supports both flat (`pipeline/<NN_stage>`) and two-level
/// (`pipeline/<NN_phase>/<NN_stage>`) stage layouts, rejecting stray entries at
/// either level.
fn check_pipeline_layout(
    root: &Path,
    pipeline: &str,
    stages: &[&str],
) -> Result<Vec<String>, String> {
    let mut errors = Vec::new();
    let mut expected_children: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    expected_children.insert(pipeline.to_string(), BTreeSet::new());
    let prefix = format!("{pipeline}/");
    for &stage in stages {
        let Some(rel) = stage.strip_prefix(&prefix) else {
            errors.push(format!("{stage}: stage path does not sit under {pipeline}"));
            continue;
        };
        let parts: Vec<&str> = rel.split('/').collect();
        match parts.as_slice() {
            [stage_dir] => {
                expected_children
                    .entry(pipeline.to_string())
                    .or_default()
                    .insert(format!("{pipeline}/{stage_dir}"));
            }
            [phase_dir, stage_dir] => {
                let phase_path = format!("{pipeline}/{phase_dir}");
                expected_children
                    .entry(pipeline.to_string())
                    .or_default()
                    .insert(phase_path.clone());
                expected_children
                    .entry(phase_path)
                    .or_default()
                    .insert(format!("{pipeline}/{phase_dir}/{stage_dir}"));
            }
            _ => {
                errors.push(format!(
                    "{stage}: stage path exceeds the two-level pipeline/<NN_phase>/<NN_stage> layout"
                ));
            }
        }
    }

    let mut missing_parents = BTreeSet::new();
    for (dir, children) in expected_children {
        if missing_parents.contains(&dir) {
            continue;
        }
        let mut missing = children;
        let entries = std::fs::read_dir(root.join(&dir)).map_err(|e| format!("{dir}: {e}"))?;
        for entry in entries {
            let entry = entry.map_err(|e| format!("{dir}: {e}"))?;
            let kind = entry.file_type().map_err(|e| format!("{dir}: {e}"))?;
            let relative = format!("{dir}/{}", entry.file_name().to_string_lossy());
            if kind.is_dir() && missing.remove(relative.as_str()) {
                continue;
            }
            if !(kind.is_file() && entry.file_name() == "README.md") {
                errors.push(format!(
                    "{relative}: only the numbered transformation directories and README.md belong in the pipeline"
                ));
            }
        }
        for path in missing {
            missing_parents.insert(path.clone());
            errors.push(format!(
                "{path}: numbered transformation directory is missing"
            ));
        }
    }
    errors.sort();
    Ok(errors)
}

pub(super) fn layout_violations(root: &Path) -> Result<Vec<String>, String> {
    let mut errors = Vec::new();
    for (pipeline, stages) in [
        (SOURCE_PIPELINE, &PSI_STAGES[..]),
        (NATIVE_PIPELINE, &NATIVE_STAGES[..]),
    ] {
        errors.extend(check_pipeline_layout(root, pipeline, stages)?);
    }
    errors.sort();
    Ok(errors)
}

pub(super) fn violations(metadata: &Metadata) -> Result<Vec<String>, String> {
    let mut names = BTreeMap::new();
    for package in &metadata.packages {
        let parent = Path::new(&package.manifest_path)
            .parent()
            .ok_or("manifest has no parent")?;
        names.insert(
            normalize_relative(Path::new(&metadata.workspace_root), parent)?,
            &package.name,
        );
    }
    let mut adjacency = BTreeMap::<String, Vec<String>>::new();
    let mut errors = Vec::new();
    // Cargo unifies requested features across workspace consumers, including
    // sample binaries and build dependencies compiled alongside the compiler.
    for package in &metadata.packages {
        if recycled(&metadata.workspace_root, &package.manifest_path) {
            errors.push(format!(
                "workspace member is under _recycling: {}",
                package.name
            ));
        }
        let root = Path::new(&metadata.workspace_root);
        let owner = Path::new(&package.manifest_path)
            .parent()
            .ok_or("manifest has no parent")?;
        let owner = normalize_relative(root, owner)?;
        for declared_dependency in &package.dependencies {
            // Test dependencies count: a test that links an issuer could build
            // a product no stage produced.
            if let Some(path) = declared_dependency.path.as_deref()
                && normalize_relative(root, Path::new(path))
                    .is_ok_and(|dependency| !may_issue(&owner, &dependency))
            {
                errors.push(format!(
                    "{} -> {}: only the producing source stage may issue this product",
                    package.name, declared_dependency.name
                ));
            }
            if declared_dependency
                .path
                .as_deref()
                .is_some_and(|path| recycled(&metadata.workspace_root, path))
            {
                errors.push(format!(
                    "{} -> {}: Cargo dependency points into _recycling",
                    package.name, declared_dependency.name
                ));
            }
            if declared_dependency.kind.as_deref() != Some("dev")
                && declared_dependency.path.is_some()
                && declared_dependency
                    .features
                    .iter()
                    .any(|feature| feature == "test-support")
            {
                errors.push(format!(
                    "production dependency enables test-support: {} -> {}",
                    package.name, declared_dependency.name
                ));
            }
        }
    }
    for (_, owner, dependency) in production_edges(metadata)? {
        adjacency.entry(owner).or_default().push(dependency);
    }
    for root in NATIVE_STAGES
        .into_iter()
        .chain([SOURCE_DRIVER, native_stages::PRODUCT_PUBLICATION])
        .chain(PSI_STAGES[2..].iter().copied())
    {
        if !names.keys().any(|path| under(path, &[root])) {
            errors.push(format!("numbered pipeline owner has no package: {root}"));
        }
    }
    for root in FRONTEND.into_iter().chain([TEXT_READER]) {
        if !names.contains_key(root) {
            errors.push(format!(
                "streaming frontend boundary has no package: {root}"
            ));
        }
    }
    check_retired_cloned_asts(Path::new(&metadata.workspace_root), metadata, &mut errors);
    let readers = native_stages::scoped_readers();
    for start in names.keys() {
        let phase = stage(start);
        if under(start, &RETIRED)
            || (under(start, &[SOURCE_PIPELINE, NATIVE_PIPELINE]) && phase.is_none())
        {
            errors.push(format!(
                "pipeline package is outside its declared numbered owner: {start}"
            ));
        }
        let runtime =
            [super::RUNTIME_ROOT, super::NATIVE_PROVIDER_RUNTIME_ROOT].contains(&start.as_str());
        let representation = under(start, &REPRESENTATIONS);
        if phase.is_none()
            && !runtime
            && !representation
            && !FRONTEND.contains(&start.as_str())
            && start != TEXT_READER
        {
            continue;
        }
        let mut visited = BTreeSet::from([start.as_str()]);
        let mut queue = VecDeque::from([(start.as_str(), names[start].to_string())]);
        while let Some((here, chain)) = queue.pop_front() {
            for next in adjacency.get(here).into_iter().flatten() {
                let name = names
                    .get(next)
                    .ok_or_else(|| format!("undeclared workspace dependency: {next}"))?;
                let chain = format!("{chain} -> {name}");
                // A representation's walk ends at the first numbered stage it
                // reaches; no representation may link a numbered stage.
                if representation && numbered_stage(next) {
                    errors.push(format!(
                        "representation links a numbered stage: {chain} ({next}); move the type it needs into representations/"
                    ));
                    continue;
                }
                let dependency_phase = stage(next);
                let later = dependency_phase
                    .is_some_and(|number| phase.is_some_and(|start| number > start));
                // Follow shared dependencies until the next stage API. Each numbered
                // owner is checked separately, so its own predecessor starts a new walk.
                let native = phase.and_then(Phase::native_number);
                let native_pair = native.zip(dependency_phase.and_then(Phase::native_number));
                // Follow the actual importing edge. Another helper that reaches the
                // same destination must still justify its own access.
                let scoped_reader = readers
                    .iter()
                    .any(|edge| edge.owner == here && edge.dependency == next);
                let stage_or_representation =
                    representation || native.is_some() || under(start, &PSI_STAGES);
                let enters_coordinator = (runtime || stage_or_representation)
                    && [
                        SOURCE_DRIVER,
                        native_stages::DRIVER,
                        native_stages::OBJECT_REPLAY,
                        super::PRODUCT_COORDINATOR,
                    ]
                    .contains(&next.as_str());
                // Only the runtime host may inspect the completed image directly.
                let reads_retained_image = start == super::RUNTIME_ROOT
                    && here == super::RUNTIME_ROOT
                    && next == native_stages::NATIVE_ARTIFACT;
                if enters_coordinator
                    || (runtime && dependency_phase.is_some() && !reads_retained_image)
                    || forbidden_frontend(start, next)
                    || (!scoped_reader
                        && (later
                            || native_pair.is_some_and(|(owner, dependency)| dependency != owner)))
                {
                    errors.push(format!("forbidden production dependency: {chain} ({next})"));
                } else if !scoped_reader && visited.insert(next) {
                    queue.push_back((next.as_str(), chain));
                }
            }
        }
    }
    Ok(errors)
}

const RETIRED_CLONED_AST_PATHS: [&str; 1] =
    ["source-rust/subsystems/compiler/source-to-psi/driver/resolve_and_type"];

const RETIRED_CLONED_AST_DEFINITIONS: [(&str, &str); 3] = [
    (
        "source-rust/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/symbol_resolved_trees.rs",
        "struct SymbolResolvedTrees",
    ),
    (
        "source-rust/subsystems/compiler/source-to-psi/representations/typed-trees/typed_trees.rs",
        "struct TypedTrees",
    ),
    (
        "source-rust/subsystems/compiler/source-to-psi/representations/prepared-source/lib.rs",
        "struct PreparedTypedTrees",
    ),
];

fn check_retired_cloned_asts(root: &Path, metadata: &Metadata, errors: &mut Vec<String>) {
    for relative in RETIRED_CLONED_AST_PATHS {
        if root.join(relative).exists() {
            errors.push(format!(
                "retired cloned-AST path must stay deleted: {relative}"
            ));
        }
    }
    for (relative, marker) in RETIRED_CLONED_AST_DEFINITIONS {
        if let Ok(source) = std::fs::read_to_string(root.join(relative))
            && source.contains(marker)
        {
            errors.push(format!(
                "retired cloned-AST representation `{marker}` is forbidden in {relative}; use additive side tables over frozen SyntaxTrees"
            ));
        }
    }
    for package in &metadata.packages {
        if std::fs::read_to_string(&package.manifest_path)
            .is_ok_and(|manifest| manifest.contains("legacy-typed-trees"))
        {
            errors.push(format!(
                "retired feature `legacy-typed-trees` is forbidden in package {}",
                package.name
            ));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::boundary::tests::pkg;
    use crate::boundary::{Dependency, Package};

    #[test]
    fn only_the_runtime_host_may_read_the_completed_image_directly() {
        let host = super::super::RUNTIME_ROOT;
        let provider = super::super::NATIVE_PROVIDER_RUNTIME_ROOT;
        let image = native_stages::NATIVE_ARTIFACT;
        let metadata = Metadata {
            workspace_root: "/repo".into(),
            packages: vec![
                pkg("provider", provider, &[("host", host, None)]),
                pkg(
                    "host",
                    host,
                    &[("image", image, None), ("helper", "shared", None)],
                ),
                pkg("image", image, &[]),
                pkg(
                    "helper",
                    "shared",
                    &[("driver", native_stages::DRIVER, None)],
                ),
                pkg("driver", native_stages::DRIVER, &[]),
            ],
        };
        let errors = violations(&metadata).unwrap();
        assert!(
            errors
                .iter()
                .any(|row| row.contains("provider -> host -> image"))
        );
        assert!(
            errors
                .iter()
                .any(|row| row.contains("host -> helper -> driver"))
        );
        assert!(
            !errors
                .iter()
                .any(|row| row.starts_with("forbidden production dependency: host -> image "))
        );
    }

    /// Any representation-to-stage link is refused, directly or through a helper
    /// or another representation, while stages may still read representations.
    #[test]
    fn a_representation_cannot_link_a_numbered_stage() {
        const RECORDS: &str =
            "source-rust/subsystems/compiler/psi-to-code/representations/new-records";
        const SOURCE_RECORDS: &str =
            "source-rust/subsystems/compiler/source-to-psi/representations/new-records";
        const ENCODING: &str = "source-rust/subsystems/compiler/psi-to-code/representations/machine-code/encoding-admission";
        let stage11 = NATIVE_STAGES[4];
        let publication = PSI_STAGES[7];
        let receipts =
            "source-rust/subsystems/compiler/source-to-psi/representations/evaluation-receipts";
        let metadata = Metadata {
            workspace_root: "/repo".into(),
            packages: vec![
                pkg(
                    "records",
                    RECORDS,
                    &[
                        ("allocation", NATIVE_STAGES[3], None),
                        ("helper", "helper", None),
                        ("encoding", ENCODING, None),
                    ],
                ),
                pkg(
                    "source-records",
                    SOURCE_RECORDS,
                    &[("typing", PSI_STAGES[3], None)],
                ),
                pkg("helper", "helper", &[("selection", NATIVE_STAGES[2], None)]),
                pkg("encoding", ENCODING, &[("stage11", stage11, None)]),
                pkg("receipts", receipts, &[("publication", publication, None)]),
                pkg(
                    "build-result",
                    "source-rust/subsystems/compiler/build/evaluation/result",
                    &[("publication", publication, None)],
                ),
                pkg(
                    "allocation",
                    NATIVE_STAGES[3],
                    &[("records", RECORDS, None)],
                ),
                pkg("selection", NATIVE_STAGES[2], &[]),
                pkg(
                    "typing",
                    PSI_STAGES[3],
                    &[("source-records", SOURCE_RECORDS, None)],
                ),
                pkg("stage11", stage11, &[]),
                pkg("publication", publication, &[]),
            ],
        };
        let errors: Vec<_> = violations(&metadata)
            .unwrap()
            .into_iter()
            .filter(|error| error.starts_with("representation links a numbered stage"))
            .collect();
        for chain in [
            ": records -> allocation (",
            ": records -> helper -> selection (",
            ": records -> encoding -> stage11 (",
            ": encoding -> stage11 (",
            ": source-records -> typing (",
            ": receipts -> publication (",
        ] {
            assert!(
                errors.iter().any(|error| error.contains(chain)),
                "{chain}: {errors:?}"
            );
        }
        assert_eq!(errors.len(), 6, "{errors:?}");
        let rules = crate::boundary::forbidden_rules();
        let direct = crate::boundary::forbidden_dependency_violations(&metadata, &rules).unwrap();
        for owner in ["receipts", "build-result"] {
            assert!(
                direct
                    .iter()
                    .any(|row| row.starts_with(&format!("{owner} -> 07_checked-program-to-psi:"))),
                "{direct:?}"
            );
        }
        assert!(
            direct
                .iter()
                .any(|row| row.starts_with("encoding -> 04_bound-framed-machine-to-image:")),
            "{direct:?}"
        );
    }

    #[test]
    fn loose_packages_and_loose_driver_modules_cannot_reenter_the_pipeline() {
        let temp = std::env::temp_dir().join(format!(
            "omega-xtask-numbered-pipeline-{}",
            std::process::id()
        ));
        for stage in PSI_STAGES.iter().chain(&NATIVE_STAGES) {
            std::fs::create_dir_all(temp.join(stage)).unwrap();
        }
        std::fs::write(temp.join(SOURCE_PIPELINE).join("README.md"), "").unwrap();
        assert!(layout_violations(&temp).unwrap().is_empty());
        std::fs::create_dir(temp.join(NATIVE_PIPELINE).join("helper")).unwrap();
        std::fs::write(temp.join(SOURCE_PIPELINE).join("driver.rs"), "").unwrap();
        let errors = layout_violations(&temp).unwrap();
        assert_eq!(errors.len(), 2, "{errors:?}");
        assert!(errors.iter().any(|e| e.contains("/helper:")));
        assert!(errors.iter().any(|e| e.contains("/driver.rs:")));
        std::fs::remove_dir_all(temp).unwrap();
    }

    #[test]
    fn shared_representations_cannot_reenter_a_public_compiler_or_replay_driver_through_a_helper() {
        for representation in REPRESENTATIONS {
            for driver in [
                SOURCE_DRIVER,
                native_stages::DRIVER,
                native_stages::OBJECT_REPLAY,
                super::super::PRODUCT_COORDINATOR,
            ] {
                let metadata = Metadata {
                    workspace_root: "/repo".into(),
                    packages: vec![
                        pkg("records", representation, &[("helper", "helper", None)]),
                        pkg("helper", "helper", &[("compile", driver, None)]),
                        pkg("compile", driver, &[]),
                    ],
                };
                assert!(
                    violations(&metadata)
                        .unwrap()
                        .iter()
                        .any(|error| error.contains("records -> helper -> compile"))
                );
            }
        }
    }

    #[test]
    fn a_shared_helper_cannot_reenter_a_driver_or_borrow_another_readers_permission() {
        let allowed = native_stages::scoped_readers()
            .into_iter()
            .find(|edge| edge.owner.ends_with("/native-sponsor"))
            .unwrap();
        let driver = native_stages::DRIVER;
        let replay = native_stages::OBJECT_REPLAY;
        let metadata = Metadata {
            workspace_root: "/repo".into(),
            packages: vec![
                pkg(
                    "lowering",
                    NATIVE_STAGES[1],
                    &[("sponsor", allowed.owner, None), ("helper", "other", None)],
                ),
                pkg(
                    "sponsor",
                    allowed.owner,
                    &[("image", allowed.dependency, None)],
                ),
                pkg(
                    "helper",
                    "other",
                    &[
                        ("image", allowed.dependency, None),
                        ("driver", driver, None),
                        ("replay", replay, None),
                    ],
                ),
                pkg("image", allowed.dependency, &[]),
                pkg("driver", driver, &[]),
                pkg("replay", replay, &[]),
            ],
        };
        let errors = violations(&metadata).unwrap();
        assert!(
            !errors
                .iter()
                .any(|message| message.contains("lowering -> sponsor -> image"))
        );
        for destination in ["image", "driver", "replay"] {
            assert!(errors.iter().any(|message| {
                message.contains(&format!("lowering -> helper -> {destination}"))
            }));
        }
    }

    /// A stage that links another stage is refused, directly or through a
    /// helper. The fixture holds the three links V1 used to keep: lowering to
    /// preparation, and publication to lowering and to the checker.
    #[test]
    fn a_source_stage_cannot_link_another_stages_implementation() {
        const SHARED: &str = "shared";
        let name = |path: &'static str| path.rsplit('/').next().unwrap();
        let stage = |index: usize, links: &[&'static str]| {
            let links: Vec<_> = links.iter().map(|path| (name(path), *path, None)).collect();
            pkg(name(PSI_STAGES[index]), PSI_STAGES[index], &links)
        };
        let metadata = Metadata {
            workspace_root: "/repo".into(),
            packages: vec![
                stage(2, &[]),
                stage(3, &[SHARED]),
                stage(4, &[]),
                stage(5, &[PSI_STAGES[4]]),
                stage(6, &[]),
                stage(7, &[PSI_STAGES[5], PSI_STAGES[6]]),
                pkg(
                    SHARED,
                    SHARED,
                    &[(name(PSI_STAGES[2]), PSI_STAGES[2], None)],
                ),
            ],
        };
        let errors: Vec<_> = violations(&metadata)
            .unwrap()
            .into_iter()
            .filter(|error| error.starts_with("forbidden production dependency"))
            .collect();
        let [typer, lowering, checker, publication] =
            [3, 5, 6, 7].map(|index| name(PSI_STAGES[index]));
        let [resolver, preparation] = [2, 4].map(|index| name(PSI_STAGES[index]));
        assert_eq!(errors.len(), 4, "{errors:?}");
        for chain in [
            format!(": {typer} -> shared -> {resolver} "),
            format!(": {lowering} -> {preparation} "),
            format!(": {publication} -> {lowering} "),
            format!(": {publication} -> {checker} "),
        ] {
            assert!(
                errors.iter().any(|error| error.contains(&chain)),
                "{chain}: {errors:?}"
            );
        }
    }

    /// No native stage may link another numbered native stage in production,
    /// even its immediate predecessor, directly or through a shared helper.
    /// Nested packages inside the same numbered stage remain allowed.
    #[test]
    fn a_native_stage_cannot_link_another_stages_implementation() {
        const SHARED: &str = "shared";
        let name = |path: &'static str| path.rsplit('/').next().unwrap();
        let mut packages: Vec<_> = NATIVE_STAGES
            .iter()
            .map(|&path| pkg(name(path), path, &[]))
            .collect();
        packages.push(pkg(
            "image-emission",
            native_stages::IMAGE_EMISSION,
            &[(name(NATIVE_STAGES[3]), NATIVE_STAGES[3], None)],
        ));
        packages.push(pkg(
            "native-artifact",
            native_stages::NATIVE_ARTIFACT,
            &[("image-emission", native_stages::IMAGE_EMISSION, None)],
        ));
        packages.push(pkg(
            SHARED,
            SHARED,
            &[(name(NATIVE_STAGES[2]), NATIVE_STAGES[2], None)],
        ));
        // Stage 07 links stage 06 both directly and through `shared`.
        let stage_07 = packages
            .iter_mut()
            .find(|p| p.manifest_path.contains(NATIVE_STAGES[3]))
            .unwrap();
        stage_07.dependencies.push(Dependency {
            name: name(NATIVE_STAGES[2]).to_owned(),
            path: Some(format!("/repo/{}", NATIVE_STAGES[2])),
            kind: None,
            features: Vec::new(),
        });
        stage_07.dependencies.push(Dependency {
            name: SHARED.to_owned(),
            path: Some(format!("/repo/{SHARED}")),
            kind: None,
            features: Vec::new(),
        });
        let errors: Vec<_> = violations(&Metadata {
            workspace_root: "/repo".into(),
            packages,
        })
        .unwrap()
        .into_iter()
        .filter(|error| error.starts_with("forbidden production dependency"))
        .collect();
        let stage_06 = name(NATIVE_STAGES[2]);
        let stage_07_name = name(NATIVE_STAGES[3]);
        for chain in [
            format!(": {stage_07_name} -> {stage_06} "),
            format!(": {stage_07_name} -> shared -> {stage_06} "),
            format!(": image-emission -> {stage_07_name} "),
            format!(": native-artifact -> image-emission -> {stage_07_name} "),
        ] {
            assert!(
                errors.iter().any(|error| error.contains(&chain)),
                "{chain}: {errors:?}"
            );
        }
        assert!(
            !errors
                .iter()
                .any(|error| error.ends_with(&format!("({})", native_stages::IMAGE_EMISSION))),
            "intra-stage edge should stay allowed: {errors:?}"
        );
    }

    /// Only the stage that produces a product, and the representation whose
    /// constructor takes the capability, may link its issuer. A test
    /// dependency is refused like any other.
    #[test]
    fn only_the_producing_stage_may_link_a_product_issuer() {
        let name = |path: &'static str| path.rsplit('/').next().unwrap();
        for (issuer, producer, representation) in SOURCE_PRODUCT_ISSUERS {
            let key = |kind| [("issuer", issuer, kind)];
            let consumer = PSI_STAGES[(producer + 1) % PSI_STAGES.len()];
            let metadata = Metadata {
                workspace_root: "/repo".into(),
                packages: vec![
                    pkg("issuer", issuer, &[]),
                    pkg("product", representation, &key(None)),
                    pkg(name(PSI_STAGES[producer]), PSI_STAGES[producer], &key(None)),
                    pkg(name(consumer), consumer, &key(Some("dev"))),
                    pkg("source-to-psi", SOURCE_DRIVER, &key(None)),
                ],
            };
            let errors: Vec<_> = violations(&metadata)
                .unwrap()
                .into_iter()
                .filter(|error| error.contains("may issue this product"))
                .collect();
            assert_eq!(errors.len(), 2, "{errors:?}");
            for refused in [name(consumer), "source-to-psi"] {
                assert!(
                    errors
                        .iter()
                        .any(|error| error.starts_with(&format!("{refused} -> issuer:"))),
                    "{refused}: {errors:?}"
                );
            }
        }
    }

    #[test]
    fn nested_stages_and_streaming_reject_indirect_production_edges() {
        const SHARED: &str = "shared";
        const ENCODER: &str = "source-rust/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/test-encoder";
        const FIXTURE: &str = "_recycling/source-rust/test-support/image-fixtures";
        let paths = NATIVE_STAGES
            .into_iter()
            .chain([SOURCE_DRIVER, native_stages::PRODUCT_PUBLICATION])
            .chain(FRONTEND)
            .chain(PSI_STAGES[2..].iter().copied())
            .chain([TEXT_READER, SHARED, ENCODER, FIXTURE]);
        let mut packages: Vec<_> = paths
            .map(|path| Package {
                name: path.rsplit('/').next().unwrap().to_string(),
                manifest_path: format!("/repo/{path}/Cargo.toml"),
                dependencies: Vec::new(),
            })
            .collect();
        let mut edge = |from: &str, to: &str, kind: Option<&str>| {
            let manifest = format!("/repo/{from}/Cargo.toml");
            let owner = packages
                .iter_mut()
                .find(|pkg| pkg.manifest_path == manifest)
                .unwrap();
            owner.dependencies.push(Dependency {
                name: "alias".to_owned(),
                path: Some(format!("/repo/{to}")),
                kind: kind.map(str::to_owned),
                features: if to == FIXTURE {
                    vec!["test-support".to_owned()]
                } else {
                    Vec::new()
                },
            });
        };
        edge(SHARED, FIXTURE, None);
        edge(SOURCE_DRIVER, FIXTURE, Some("dev"));
        edge(TEXT_READER, SHARED, None);
        edge(PSI_STAGES[6], SHARED, None);
        edge(PSI_STAGES[6], PSI_STAGES[5], Some("dev"));
        edge(NATIVE_STAGES[1], SHARED, None);
        edge(NATIVE_STAGES[3], SHARED, None);
        edge(SHARED, NATIVE_STAGES[0], None);
        edge(NATIVE_STAGES[2], NATIVE_STAGES[4], None);
        edge(FRONTEND[0], FRONTEND[1], Some("dev"));
        edge(FRONTEND[1], SHARED, Some("build"));
        edge(SHARED, ENCODER, None);
        edge(SHARED, FRONTEND[0], None);
        edge(SHARED, SOURCE_DRIVER, None);
        let errors = violations(&Metadata {
            workspace_root: "/repo".into(),
            packages,
        })
        .unwrap();
        assert!(errors.iter().any(|v| {
            v.contains("01_abstract-operations-to-selected-instructions -> shared -> test-encoder")
        }));
        assert!(errors.iter().any(|v| {
            v.contains("01_tokens-to-syntax-trees -> shared -> 00_source-files-to-tokens")
        }));
        assert!(errors.iter().any(|error| {
            error.contains(
                "02_selected-instructions-to-selected-instructions -> 04_bound-framed-machine-to-image",
            )
        }));
        assert!(errors.iter().any(|error| error.contains(
            "06_lowered-program-to-checked-program -> shared -> 00_source-files-to-tokens"
        )));
        assert!(errors.iter().any(|v| v.contains(
            "03_selected-instructions-to-bound-framed-machine -> shared -> 00_admitted-native-inputs-to-abstract-operations"
        )));
        assert!(
            errors
                .iter()
                .any(|v| v.contains("workspace member is under _recycling: image-fixtures"))
        );
        assert!(
            errors
                .iter()
                .any(|v| v.contains("shared -> alias: Cargo dependency points into _recycling"))
        );
        assert!(errors.iter().any(|v| {
            v.contains("source-to-psi -> alias: Cargo dependency points into _recycling")
        }));
        let feature_errors: Vec<_> = errors
            .iter()
            .filter(|error| error.contains("enables test-support"))
            .collect();
        assert_eq!(feature_errors.len(), 1);
        assert!(feature_errors[0].contains("shared -> alias"));
        assert!(
            !errors
                .iter()
                .any(|v| v.contains("00_source-files-to-tokens -> 01_tokens-to-syntax-trees"))
        );
        assert!(
            errors
                .iter()
                .any(|v| v.contains("source-syntax -> shared -> source-to-psi"))
        );
        assert!(
            errors
                .iter()
                .any(|v| v.contains("source-syntax -> shared -> test-encoder"))
        );
        assert!(
            !errors
                .iter()
                .any(|v| v.contains("source-syntax -> shared -> 00_source-files-to-tokens"))
        );
    }

    #[test]
    fn source_stages_and_representations_follow_pipeline_representation_order() {
        const SHARED: &str = "shared";
        let allowed_cases = [
            (PSI_STAGES[0], FRONTEND[2]),
            (PSI_STAGES[1], FRONTEND[2]),
            (PSI_STAGES[1], FRONTEND[3]),
            (PSI_STAGES[2], FRONTEND[3]),
            (PSI_STAGES[2], SYMBOL_RESOLVED_TREES),
            (PSI_STAGES[3], SYMBOL_RESOLVED_TREES),
            (PSI_STAGES[3], TYPED_TREES),
            (PSI_STAGES[4], TYPED_TREES),
            (PSI_STAGES[4], PREPARED_SOURCE),
            (PSI_STAGES[5], PREPARED_SOURCE),
            (PSI_STAGES[5], LOWERED_PROGRAM),
            (PSI_STAGES[5], LOWERED_SOURCE_PUBLICATION),
            (PSI_STAGES[6], LOWERED_PROGRAM),
            (PSI_STAGES[6], CHECKED_PROGRAM),
            (PSI_STAGES[7], CHECKED_PROGRAM),
            (PSI_STAGES[7], PUBLISHED_SOURCE_INVOCATION),
            (PSI_STAGES[7], PUBLISHED_TARGET_PROVIDERS),
            (PREPARED_SOURCE, TYPED_TREES),
            (CHECKED_PROGRAM, LOWERED_PROGRAM),
        ];
        for (owner, dependency) in allowed_cases {
            assert!(
                !forbidden_frontend(owner, dependency),
                "expected allowed edge {owner} -> {dependency}"
            );
        }
        let forbidden_cases = [
            (PSI_STAGES[0], FRONTEND[3]),
            (PSI_STAGES[1], SYMBOL_RESOLVED_TREES),
            (PSI_STAGES[2], TYPED_TREES),
            (PSI_STAGES[3], PREPARED_SOURCE),
            (PSI_STAGES[4], LOWERED_PROGRAM),
            (PSI_STAGES[4], LOWERED_SOURCE_PUBLICATION),
            (PSI_STAGES[5], CHECKED_PROGRAM),
            (PSI_STAGES[5], EVALUATION_RECEIPTS),
            (PSI_STAGES[6], PUBLISHED_SOURCE_INVOCATION),
            (PSI_STAGES[7], EVALUATION_RECEIPTS),
            (PSI_STAGES[7], RETAINED_PRODUCT_SELECTIONS),
            (FRONTEND[2], FRONTEND[3]),
            (FRONTEND[3], SYMBOL_RESOLVED_TREES),
            (SYMBOL_RESOLVED_TREES, TYPED_TREES),
            (TYPED_TREES, PREPARED_SOURCE),
            (PREPARED_SOURCE, LOWERED_PROGRAM),
            (LOWERED_PROGRAM, CHECKED_PROGRAM),
            (SOURCE_FILES, FRONTEND[2]),
            (
                "source-rust/subsystems/compiler/source-to-psi/representations/source-files/custody",
                TYPED_TREES,
            ),
        ];
        for (owner, dependency) in forbidden_cases {
            let metadata = Metadata {
                workspace_root: "/repo".into(),
                packages: vec![
                    pkg("owner", owner, &[("shared", SHARED, None)]),
                    pkg("shared", SHARED, &[("dep", dependency, None)]),
                    pkg("dep", dependency, &[]),
                ],
            };
            let errors = violations(&metadata).unwrap();
            assert!(
                errors
                    .iter()
                    .any(|v| v.contains("forbidden production dependency: owner -> shared -> dep")),
                "expected forbidden indirect edge {owner} -> shared -> {dependency}: {errors:?}"
            );
        }
    }

    #[test]
    fn retired_tree_representations_stop_at_their_owning_boundary() {
        for (owner, dependency) in [
            (PSI_STAGES[4], FRONTEND[3]),
            (PSI_STAGES[4], SYMBOL_RESOLVED_TREES),
            (PSI_STAGES[4], SOURCE_DECLARATIONS),
            (PSI_STAGES[5], FRONTEND[3]),
            (PSI_STAGES[5], SYMBOL_RESOLVED_TREES),
            (PSI_STAGES[5], SOURCE_DECLARATIONS),
            (PSI_STAGES[5], SOURCE_SYMBOL_TABLE),
            (TYPED_TREES, SOURCE_DECLARATIONS),
            (TYPED_TREES, SOURCE_SYMBOL_TABLE),
            (PREPARED_SOURCE, SOURCE_SYMBOL_TABLE),
            (SYMBOL_RESOLVED_TREES, FRONTEND[3]),
        ] {
            assert!(
                !forbidden_frontend(owner, dependency),
                "expected allowed shared edge {owner} -> {dependency}"
            );
        }
        for (owner, dependency) in [
            (PSI_STAGES[2], FRONTEND[2]),
            (PSI_STAGES[3], FRONTEND[2]),
            (PSI_STAGES[4], FRONTEND[2]),
            (PSI_STAGES[6], FRONTEND[3]),
            (PSI_STAGES[6], SYMBOL_RESOLVED_TREES),
            (PSI_STAGES[7], FRONTEND[2]),
            (PSI_STAGES[7], FRONTEND[3]),
            (PSI_STAGES[7], SYMBOL_RESOLVED_TREES),
            (FRONTEND[3], FRONTEND[2]),
            (SYMBOL_RESOLVED_TREES, FRONTEND[2]),
            (SOURCE_DECLARATIONS, FRONTEND[3]),
            (SOURCE_DECLARATIONS, SYMBOL_RESOLVED_TREES),
            (SOURCE_SYMBOL_TABLE, FRONTEND[3]),
            (SOURCE_SYMBOL_TABLE, SYMBOL_RESOLVED_TREES),
            (TYPED_TREES, FRONTEND[2]),
            (TYPED_TREES, FRONTEND[3]),
            (TYPED_TREES, SYMBOL_RESOLVED_TREES),
            (PREPARED_SOURCE, FRONTEND[3]),
            (PREPARED_SOURCE, SYMBOL_RESOLVED_TREES),
        ] {
            assert!(
                forbidden_frontend(owner, dependency),
                "expected retired tree edge to be refused: {owner} -> {dependency}"
            );
        }
    }

    #[test]
    fn lowered_checked_and_target_provider_representations_stay_source_free() {
        let custody =
            "source-rust/subsystems/compiler/source-to-psi/representations/source-files/custody";
        let provider_issuer = "source-rust/subsystems/compiler/source-to-psi/representations/published-target-providers/issuer";
        for (owner, dependency) in [
            (LOWERED_PROGRAM, custody),
            (CHECKED_PROGRAM, LOWERED_PROGRAM),
            (PSI_STAGES[6], LOWERED_PROGRAM),
            (PSI_STAGES[6], CHECKED_PROGRAM),
            (PUBLISHED_TARGET_PROVIDERS, provider_issuer),
        ] {
            assert!(
                !forbidden_frontend(owner, dependency),
                "expected allowed source-free edge {owner} -> {dependency}"
            );
        }
        for owner in [
            PSI_STAGES[6],
            LOWERED_PROGRAM,
            CHECKED_PROGRAM,
            PUBLISHED_TARGET_PROVIDERS,
        ] {
            for dependency in [
                FRONTEND[2],
                FRONTEND[3],
                SYMBOL_RESOLVED_TREES,
                SOURCE_DECLARATIONS,
                SOURCE_SYMBOL_TABLE,
                TYPED_TREES,
                PREPARED_SOURCE,
                LOWERED_SOURCE_PUBLICATION,
                PUBLISHED_SOURCE_INVOCATION,
                PROVIDER_CHOICE_INPUTS,
                EVALUATION_RECEIPTS,
                RETAINED_PRODUCT_SELECTIONS,
            ] {
                assert!(
                    forbidden_frontend(owner, dependency),
                    "expected source-free owner {owner} to refuse {dependency}"
                );
            }
        }
    }

    #[test]
    fn stage06_and_stage07_forbid_syntax_trees_and_source_symbol_table() {
        for owner in [PSI_STAGES[6], PSI_STAGES[7]] {
            for dependency in [FRONTEND[3], SOURCE_SYMBOL_TABLE] {
                assert!(
                    forbidden_frontend(owner, dependency),
                    "expected {owner} to refuse {dependency}"
                );
            }
        }
        assert!(!forbidden_frontend(PSI_STAGES[7], CHECKED_PROGRAM));
        assert!(!forbidden_frontend(
            PSI_STAGES[7],
            PUBLISHED_SOURCE_INVOCATION
        ));
    }

    #[test]
    fn check_pipeline_layout_enforces_two_level_phase_and_stage_buckets() {
        let root = std::env::temp_dir().join(format!(
            "omega-xtask-two-level-layout-{}",
            std::process::id()
        ));
        let _ = std::fs::remove_dir_all(&root);
        let stages = [
            "pipeline/00_admit/00_a-to-b",
            "pipeline/01_select/00_b-to-c",
            "pipeline/01_select/01_c-to-c",
        ];
        for stage in stages {
            std::fs::create_dir_all(root.join(stage)).unwrap();
        }
        std::fs::write(root.join("pipeline/README.md"), "").unwrap();
        std::fs::write(root.join("pipeline/01_select/README.md"), "").unwrap();

        let ok = check_pipeline_layout(&root, "pipeline", &stages).unwrap();
        assert!(ok.is_empty(), "expected clean two-level layout, got {ok:?}");

        std::fs::create_dir_all(root.join("pipeline/01_select/99_rogue")).unwrap();
        std::fs::write(root.join("pipeline/stray.rs"), "").unwrap();
        let bad = check_pipeline_layout(&root, "pipeline", &stages).unwrap();
        let _ = std::fs::remove_dir_all(&root);

        assert!(
            bad.iter()
                .any(|e| e.contains("pipeline/01_select/99_rogue")),
            "expected stray stage dir rejection: {bad:?}"
        );
        assert!(
            bad.iter().any(|e| e.contains("pipeline/stray.rs")),
            "expected stray top-level file rejection: {bad:?}"
        );
    }
}
