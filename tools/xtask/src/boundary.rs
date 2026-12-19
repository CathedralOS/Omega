/*
We enforce the repository's compiler and runtime architecture boundaries from
`mbx xtask check-boundary`. The entry point runs in three modes:

- Default (full audit): runs `optimization_inventory::audit`, queries
  `cargo metadata --no-deps --format-version 1` for workspace path edges, and
  checks Rust pipeline layout and stage ordering (`linear_pipeline`), driver
  entry ownership (`driver_calls`), direct forbidden dependencies and obsolete
  allowances (`forbidden_rules`, `native_stages`), `Psi` IR module ownership
  (`psi_ir`), cross-pipeline firewalls (`pipeline_dependency_violations`),
  Omega-written subsystem graphs and pipeline layout (`source_graph`,
  `source_packages`, `source_pipeline`), single-form stage arities, a single
  parallel scan of `source-rust/` for retired calls and spellings, and
  transitive Cargo reachability across native forms and `PERMITTED_OWNERS`.
- `--ownership`: stops after `source_violations`, covering ownership, layout,
  and stage-reader checks without the Rust text scan or transitive native-form
  walks.
- `--evaluate <build.omg>...`: runs the real package planner (`evaluated`) on
  concrete subsystem roots. Because only this mode needs the planner crate, it
  lives behind the `evaluated-boundary` Cargo feature and re-execs `mbx` when
  invoked from a default `xtask` binary.
*/

/*
Scope boundary: for Rust crates we inspect Cargo's declared path dependencies
(normal, build, optional, and target-specific) plus `syn`/lexical source scans;
we do not run `rustc` or build call graphs, and most production rules ignore
`dev` dependencies (except product issuers, `_recycling`, and source/Psi tests
importing native compilation). For Omega packages under `source/subsystems/`,
the default pass resolves static `use` statements and literal `build.omg`
registrations only; dynamic or profile-selected `build.omg` graphs require
`--evaluate`.
*/

mod driver_calls;
#[cfg(feature = "evaluated-boundary")]
mod evaluated;
mod linear_pipeline;
mod native_stages;
mod psi_ir;
mod source_graph;
mod source_packages;
mod source_pipeline;

use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

pub const NATIVE_ROOT: &str = native_stages::DRIVER;
pub const PROVIDER_SELECTION_ROOT: &str =
    "source-rust/subsystems/compiler/psi-to-code/verification/provider-correspondence";
pub const RUNTIME_ROOT: &str = "source-rust/subsystems/interpreter/host";
pub const NATIVE_PROVIDER_RUNTIME_ROOT: &str =
    "source-rust/subsystems/interpreter/host/native-worker";

const PROVIDER_ADMISSION: &str =
    "source-rust/subsystems/compiler/psi-to-code/verification/provider-admission";
const PROVIDER_COHORTS: &str =
    "source-rust/subsystems/compiler/psi-to-code/verification/provider-admission/cohorts";
const PROGRAM_ENTRY_CONTRACTS: &str =
    "source-rust/subsystems/compiler/psi-to-code/representations/program-entry-contracts";
const TARGET_BOUND_PROGRAM: &str =
    "source-rust/subsystems/compiler/psi-to-code/representations/target-bound-program";
const VERIFIED_OPTIMIZATION_INPUT: &str = "source-rust/subsystems/compiler/psi-to-code/representations/abstract-operations/verified-optimization-input";
const PUBLISHED_RUNTIME_INPUT: &str =
    "source-rust/subsystems/compiler/psi-to-code/verification/runtime-publication";
// Stage 09 binds each framed body after the driver measures every retained handler.
const INSTALLATION_BINDING: &str = "source-rust/subsystems/compiler/psi-to-code/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/entry-planning";

const PSI_RECORDS: &str = "source-rust/subsystems/compiler/psi";
const PSI_ARTIFACT: &str = "source-rust/subsystems/compiler/psi/artifact";
const PSI_EXECUTION_INPUTS: &str = "source-rust/subsystems/compiler/psi/execution-inputs";
const PSI_SEMANTICS: &str = "source-rust/subsystems/compiler/psi/semantics";
const NUMERICS: &str = "source-rust/subsystems/compiler/foundation/numerics";
const INTERPRETER: &str = "source-rust/subsystems/interpreter";
// Each of these owners is available to both pipelines. None may call either compiler.
const SHARED_PSI: &[&str] = &[PSI_RECORDS, NUMERICS];
const PSI_CONSUMERS: &[&str] = &[
    PSI_ARTIFACT,
    PSI_EXECUTION_INPUTS,
    PSI_SEMANTICS,
    INTERPRETER,
];

// The native driver's own package is admitted separately. Runtime consumers
// may read the declared native contracts without gaining the driver entrance.
pub const PERMITTED_OWNERS: &[&str] = &[
    NATIVE_ROOT,
    "source-rust/subsystems/compiler/psi-to-code/pipeline",
    "source-rust/subsystems/compiler/psi-to-code/verification",
    "source-rust/subsystems/compiler/psi-to-code/targets",
    "source-rust/subsystems/compiler/psi-to-code/representations",
    PSI_RECORDS,
    "source-rust/subsystems/compiler/foundation",
    "source-rust/foundation",
    "source-rust/subsystems/compiler/build/model",
    "source-rust/subsystems/compiler/build/build-time",
    "source-rust/subsystems/compiler/build/evaluation/authority",
    "source-rust/subsystems/compiler/build/providers",
    INTERPRETER,
];

const SOURCE_COMPILER: &str = "source-rust/subsystems/compiler/source-to-psi";
const PACKAGE_MANAGER: &str = "source-rust/subsystems/package-manager";
const PRODUCT_COORDINATOR: &str = "source-rust/subsystems/compiler";
#[cfg(test)]
const BUILD_COORDINATOR: &str = "source-rust/subsystems/compiler/build";
const SOURCE_OPERATIONS: &str = "source-rust/subsystems/source";
const CLI_APPLICATION: &str = "source-rust/application";
const REVIEW_EVIDENCE: &str = "source-rust/subsystems/package-manager/review/evidence";
#[cfg(test)]
const PSI_FACADE: &str = linear_pipeline::SOURCE_DRIVER;
const SOURCE_PROVIDER_PUBLICATION: &str =
    "source-rust/subsystems/compiler/source-to-psi/representations/published-target-providers";
const NATIVE_PROVIDER_DEMAND: &str = "source-rust/subsystems/compiler/psi-to-code/representations/admitted-native-inputs/provider-demand";
const FRONTEND_OPERATIONS: &[&str] = &[linear_pipeline::FRONTEND[0], linear_pipeline::FRONTEND[1]];

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Allowance {
    pub owner: &'static str,      // Exact workspace-relative package directory.
    pub dependency: &'static str, // Exact workspace-relative dependency directory.
}

pub struct Rule {
    pub owners: Vec<&'static str>, // Directory prefixes matched via `under()`; `""` matches all packages.
    pub forbidden: Vec<&'static str>, // Directory prefixes forbidden recursively via `under()`.
    pub forbidden_packages: Vec<&'static str>, // Exact package directories forbidden (nested crates stay allowed).
    pub reason: &'static str,                  // Diagnostic text emitted on violation.
    pub except_owners: Vec<&'static str>, // Directory prefixes exempt recursively from this rule.
    pub except_package: Option<&'static str>, // Single exact package directory exempt from this rule.
    pub allowed: Vec<Allowance>, // Exact edge exemptions; stale rows fail `stale_allowance_violations`.
}

impl Rule {
    fn forbids(&self, dependency: &str) -> bool {
        self.forbidden_packages.contains(&dependency) || under(dependency, &self.forbidden)
    }
}

// Projection of `cargo metadata --no-deps --format-version 1`.
#[derive(Deserialize, Clone)]
pub struct Metadata {
    pub workspace_root: String,
    pub packages: Vec<Package>,
}

#[derive(Deserialize, Clone)]
pub struct Package {
    pub name: String,
    pub manifest_path: String,
    pub dependencies: Vec<Dependency>,
}

#[derive(Deserialize, Clone)]
pub struct Dependency {
    pub name: String,
    pub kind: Option<String>, // `Some("dev")` for dev-dependencies; `None` or `Some("build")` for production.
    pub path: Option<String>, // `None` for non-workspace registry/git crates.
    #[serde(default)]
    pub features: Vec<String>,
}

fn under(relative: &str, owners: &[&str]) -> bool {
    owners.iter().any(|owner| {
        owner.is_empty()
            || relative == *owner
            || relative
                .strip_prefix(owner)
                .is_some_and(|rest| rest.starts_with('/'))
    })
}

fn normalize_relative(root: &Path, target: &Path) -> Result<String, String> {
    let root_canon = root.canonicalize().unwrap_or_else(|_| root.to_path_buf());
    let target_canon = target
        .canonicalize()
        .unwrap_or_else(|_| target.to_path_buf());
    target_canon
        .strip_prefix(&root_canon)
        .or_else(|_| target.strip_prefix(root))
        .map(|rel| rel.to_string_lossy().replace('\\', "/"))
        .map_err(|_| {
            format!(
                "path is outside workspace root: {}",
                target.to_string_lossy()
            )
        })
}

pub fn forbidden_rules() -> Vec<Rule> {
    use linear_pipeline::{NATIVE_STAGES, SOURCE_DRIVER};
    let rule = |owners, forbidden, reason| Rule {
        owners,
        forbidden,
        forbidden_packages: vec![],
        reason,
        except_owners: vec![],
        except_package: None,
        allowed: vec![],
    };
    // Stage-reader rules below apply to the application, project coordinator,
    // package manager, and helpers by default. Review and native verification
    // also have specific forbidden package dependencies.
    let mut rules = vec![
        Rule {
            forbidden_packages: vec![PACKAGE_MANAGER, PRODUCT_COORDINATOR],
            ..rule(
                vec![REVIEW_EVIDENCE],
                vec![],
                "review evidence is captured independently of package policy and compilation",
            )
        },
        Rule {
            forbidden_packages: vec![NATIVE_ROOT],
            ..rule(
                vec![PROVIDER_SELECTION_ROOT],
                vec![SOURCE_COMPILER],
                "provider correspondence compares admitted declarations",
            )
        },
    ];
    rules.push(Rule {
        forbidden_packages: vec![VERIFIED_OPTIMIZATION_INPUT],
        allowed: vec![
            Allowance {
                owner: NATIVE_STAGES[0],
                dependency: VERIFIED_OPTIMIZATION_INPUT,
            },
            Allowance {
                owner: native_stages::TARGET_LOWERING,
                dependency: VERIFIED_OPTIMIZATION_INPUT,
            },
        ],
        ..rule(
            vec![""],
            vec![],
            "verified-optimization-input is the stage 01 to stage 04 handoff; read proposals from target-bound-proposal and runtime inputs from published-runtime-input",
        )
    });
    rules.push(Rule {
        forbidden_packages: vec![SOURCE_PROVIDER_PUBLICATION],
        allowed: vec![
            Allowance { owner: linear_pipeline::PSI_STAGES[7], dependency: SOURCE_PROVIDER_PUBLICATION },
            Allowance { owner: NATIVE_PROVIDER_DEMAND, dependency: SOURCE_PROVIDER_PUBLICATION },
        ],
        ..rule(vec![""], vec![], "only source publication and native input admission exchange completed Build provider demand")
    });
    rules.push(rule(
        vec!["source-rust/subsystems/compiler/psi/execution-inputs/providers"],
        vec!["source-rust/subsystems/compiler/build"],
        "portable provider selection reads the artifact and receiving installation",
    ));
    // Only the source driver runs the full numbered source pipeline. The text reader
    // owns single-file syntax for the parse command and package edits.
    rules.push(Rule {
        except_package: Some(SOURCE_DRIVER),
        except_owners: linear_pipeline::PSI_STAGES.to_vec(),
        forbidden_packages: vec![linear_pipeline::TEXT_READER],
        allowed: [
            (PACKAGE_MANAGER, linear_pipeline::TEXT_READER),
            (SOURCE_OPERATIONS, linear_pipeline::TEXT_READER),
            (linear_pipeline::TEXT_READER, linear_pipeline::PSI_STAGES[0]),
            (linear_pipeline::TEXT_READER, linear_pipeline::PSI_STAGES[1]),
        ].into_iter().map(|(owner, dependency)| Allowance { owner, dependency }).collect(),
        ..rule(
            vec![""],
            linear_pipeline::PSI_STAGES.to_vec(),
            "source stages are consumed by the source driver, numbered stages, or an explicitly scoped reader",
        )
    });
    rules.push(Rule {
        forbidden_packages: vec![
            PRODUCT_COORDINATOR,
            SOURCE_DRIVER,
            native_stages::DRIVER,
            native_stages::PRODUCT_PUBLICATION,
        ],
        ..rule(
            vec![PACKAGE_MANAGER],
            vec![],
            "package management does not execute compiler stages",
        )
    });
    rules.extend(native_stages::rules());
    rules.push(rule(
        vec![
            native_stages::INSTRUCTION_SELECTION,
            NATIVE_STAGES[2],
            NATIVE_STAGES[3],
            native_stages::ENCODING_AND_LAYOUT,
        ],
        vec![EARLIER_PROGRAM_FORMS, SEALED_TERMINAL_MODULE],
        "physical planning reads the retained target operations",
    ));
    rules.push(rule(
        vec![FRONTEND_OPERATIONS[0]],
        vec![FRONTEND_OPERATIONS[1], linear_pipeline::FRONTEND[3]],
        "the lexer produces tokens",
    ));
    rules.push(Rule {
        except_package: Some(linear_pipeline::TEXT_READER),
        ..rule(
            vec![FRONTEND_OPERATIONS[1]],
            vec![FRONTEND_OPERATIONS[0]],
            "the parser consumes token streams",
        )
    });
    rules.push(Rule {
        forbidden_packages: vec![SOURCE_DRIVER],
        ..rule(
            vec!["source-rust/subsystems/compiler/source-to-psi/representations"],
            vec![],
            "source records cannot depend on the source driver",
        )
    });
    rules.push(Rule {
        forbidden_packages: vec![INTERPRETER],
        ..rule(
            vec![CLI_APPLICATION],
            vec![],
            "the CLI reaches interpretation through terminal-runtime, not terminal-interpreter directly",
        )
    });
    rules.push(Rule {
        forbidden_packages: vec![PRODUCT_COORDINATOR, PROVIDER_ADMISSION],
        ..rule(
            vec![RUNTIME_ROOT],
            vec![],
            "terminal-runtime cannot depend on the compiler facade or native provider admission",
        )
    });
    rules
}

fn production_edges(metadata: &Metadata) -> Result<Vec<(&Package, String, String)>, String> {
    let root = Path::new(&metadata.workspace_root);
    let mut edges = Vec::new();
    for package in &metadata.packages {
        let manifest = Path::new(&package.manifest_path);
        let Some(parent) = manifest.parent() else {
            continue;
        };
        let owner = normalize_relative(root, parent)?;
        for dependency in &package.dependencies {
            if dependency.kind.as_deref() == Some("dev") {
                continue;
            }
            let Some(dep_path) = &dependency.path else {
                continue;
            };
            let relative = normalize_relative(root, Path::new(dep_path))?;
            edges.push((package, owner.clone(), relative));
        }
    }
    Ok(edges)
}

pub fn forbidden_dependency_violations(
    metadata: &Metadata,
    rules: &[Rule],
) -> Result<Vec<String>, String> {
    let mut violations = Vec::new();
    for (package, owner, relative) in production_edges(metadata)? {
        for rule in rules {
            if under(&owner, &rule.owners)
                && !under(&owner, &rule.except_owners)
                && Some(owner.as_str()) != rule.except_package
                && rule.forbids(&relative)
                && !rule
                    .allowed
                    .iter()
                    .any(|allowed| allowed.owner == owner && allowed.dependency == relative)
            {
                let dep_name = Path::new(&relative)
                    .file_name()
                    .map(|n| n.to_string_lossy())
                    .unwrap_or_default();
                violations.push(format!("{} -> {dep_name}: {}", package.name, rule.reason));
            }
        }
    }
    Ok(violations)
}

pub fn stale_allowance_violations(
    metadata: &Metadata,
    rules: &[Rule],
) -> Result<Vec<String>, String> {
    let edges: BTreeSet<(String, String)> = production_edges(metadata)?
        .into_iter()
        .map(|(_, owner, relative)| (owner, relative))
        .collect();
    let mut unique_allowances = Vec::new();
    for rule in rules {
        for &allowed in &rule.allowed {
            if !unique_allowances.contains(&allowed) {
                unique_allowances.push(allowed);
            }
        }
    }
    let mut violations = Vec::new();
    for allowed in unique_allowances {
        let covered = rules.iter().any(|rule| {
            rule.allowed.contains(&allowed)
                && under(allowed.owner, &rule.owners)
                && rule.forbids(allowed.dependency)
        });
        if !covered {
            violations.push(format!(
                "{} -> {}: allowance names an edge no rule forbids; delete the row",
                allowed.owner, allowed.dependency
            ));
        } else if !edges.contains(&(allowed.owner.to_owned(), allowed.dependency.to_owned())) {
            violations.push(format!(
                "{} -> {}: edge removed; remove the obsolete allowance",
                allowed.owner, allowed.dependency
            ));
        }
    }
    Ok(violations)
}

/// Earlier executable program forms: the abstract program, the optimization
/// unit, and the unit's independent semantic checker (all under this path).
const EARLIER_PROGRAM_FORMS: &str =
    "source-rust/subsystems/compiler/psi-to-code/representations/abstract-operations";

/// Stage 02's working program: `TargetOperationPlan` and its control graph.
/// The records it shares with later forms live in `target-vocabulary`, nested
/// in this directory as a separate package.
const STAGE_02_WORKING_FORM: &str =
    "source-rust/subsystems/compiler/psi-to-code/representations/target-operations";

/// Instruction selection, the installation record it is handed, and the forms
/// from the prepared plan onward. None of them is handed stage 02's working
/// program, so none may be able to name it.
const AFTER_PREPARATION: &[&str] = &[
    PROVIDER_COHORTS,
    "source-rust/subsystems/compiler/psi-to-code/verification/installation-admission",
    "source-rust/subsystems/compiler/psi-to-code/verification/installation-admission/bound-installations",
    "source-rust/subsystems/compiler/psi-to-code/representations/target-operations/target-vocabulary",
    "source-rust/subsystems/compiler/psi-to-code/representations/target-operations/legalized-operations",
    "source-rust/subsystems/compiler/psi-to-code/representations/target-operations/body-plan",
    "source-rust/subsystems/compiler/psi-to-code/representations/selected-instructions",
    "source-rust/subsystems/compiler/psi-to-code/representations/selected-instructions/analyses",
    "source-rust/subsystems/compiler/psi-to-code/representations/selected-instructions/selection",
    "source-rust/subsystems/compiler/psi-to-code/representations/selected-instructions/published",
    "source-rust/subsystems/compiler/psi-to-code/representations/register-homes",
    "source-rust/subsystems/compiler/psi-to-code/representations/post-allocation-machine",
    "source-rust/subsystems/compiler/psi-to-code/representations/post-allocation-machine/body-facts",
    "source-rust/subsystems/compiler/psi-to-code/representations/machine-code",
    "source-rust/subsystems/compiler/psi-to-code/representations/object-file/published",
    "source-rust/subsystems/compiler/psi-to-code/targets/register-environment",
    native_stages::INSTRUCTION_SELECTION,
    "source-rust/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions",
    "source-rust/subsystems/compiler/psi-to-code/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine",
    native_stages::ENCODING_AND_LAYOUT,
];

/// The crate that defines the sealed Terminal Psi module
/// (`ClosedTerminalModule`) and the canonical artifact. Native forms use the
/// Psi record encoders for their identities. Reaching `terminal-codec` would let
/// those forms name the sealed module.
const SEALED_TERMINAL_MODULE: &str = "source-rust/subsystems/compiler/psi/artifact/codec";

/// Selection and later forms carry shared contracts, not the prepared plan's
/// instruction graph. Follow indirect production edges as well as direct ones.
const AFTER_SELECTION: &[&str] = &[
    PROVIDER_COHORTS,
    "source-rust/subsystems/compiler/psi-to-code/verification/installation-admission",
    "source-rust/subsystems/compiler/psi-to-code/representations/target-operations/target-vocabulary",
    "source-rust/subsystems/compiler/psi-to-code/representations/selected-instructions",
    "source-rust/subsystems/compiler/psi-to-code/representations/selected-instructions/analyses",
    "source-rust/subsystems/compiler/psi-to-code/representations/selected-instructions/selection",
    "source-rust/subsystems/compiler/psi-to-code/representations/selected-instructions/published",
    "source-rust/subsystems/compiler/psi-to-code/representations/register-homes",
    "source-rust/subsystems/compiler/psi-to-code/representations/post-allocation-machine",
    "source-rust/subsystems/compiler/psi-to-code/representations/post-allocation-machine/body-facts",
    "source-rust/subsystems/compiler/psi-to-code/representations/machine-code",
    "source-rust/subsystems/compiler/psi-to-code/representations/object-file/published",
    "source-rust/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions",
    "source-rust/subsystems/compiler/psi-to-code/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine",
    INSTALLATION_BINDING,
    PROGRAM_ENTRY_CONTRACTS,
    native_stages::ENCODING_AND_LAYOUT,
    native_stages::IMAGE_EMISSION,
];

/// Post-selection entry and image consumers that carry private entry memory
/// records (`psi-entry-memory`) and stay isolated from all earlier native
/// program forms and provider admission.
const ENTRY_AND_IMAGE_CONSUMERS: &[&str] = &[
    PROGRAM_ENTRY_CONTRACTS,
    INSTALLATION_BINDING,
    native_stages::IMAGE_EMISSION,
];

const PREPARED_EXECUTION_PLAN: &str = "source-rust/subsystems/compiler/psi-to-code/representations/target-operations/legalized-operations";

/// Instruction selection, the forms from the prepared plan onward, the stages
/// that turn one into the next, the target setup and installation record they
/// share, and the leaf vocabulary they carry. Instruction selection is handed
/// only the prepared execution plan and its bound installations; none of these
/// crates may reach an earlier program form. The check follows every
/// production edge, so a new path through a helper crate is caught too.
const SELECTION_REPRESENTATIONS: &[&str] = &[
    PROVIDER_COHORTS,
    "source-rust/subsystems/compiler/psi-to-code/verification/installation-admission",
    "source-rust/subsystems/compiler/psi-to-code/verification/installation-admission/bound-installations",
    "source-rust/subsystems/compiler/psi-to-code/representations/operation-operands",
    "source-rust/subsystems/compiler/psi-to-code/representations/operation-evidence",
    "source-rust/subsystems/compiler/psi-to-code/representations/structural-storage",
    "source-rust/subsystems/compiler/psi-to-code/representations/structural-storage/queries",
    "source-rust/subsystems/compiler/psi-to-code/representations/target-operations",
    "source-rust/subsystems/compiler/psi-to-code/representations/target-operations/target-vocabulary",
    "source-rust/subsystems/compiler/psi-to-code/representations/target-operations/legalized-operations",
    "source-rust/subsystems/compiler/psi-to-code/representations/target-operations/body-plan",
    "source-rust/subsystems/compiler/psi-to-code/representations/selected-instructions",
    "source-rust/subsystems/compiler/psi-to-code/representations/selected-instructions/analyses",
    "source-rust/subsystems/compiler/psi-to-code/representations/selected-instructions/selection",
    "source-rust/subsystems/compiler/psi-to-code/representations/selected-instructions/published",
    "source-rust/subsystems/compiler/psi-to-code/representations/register-homes",
    "source-rust/subsystems/compiler/psi-to-code/representations/post-allocation-machine",
    "source-rust/subsystems/compiler/psi-to-code/representations/post-allocation-machine/body-facts",
    "source-rust/subsystems/compiler/psi-to-code/representations/machine-code",
    "source-rust/subsystems/compiler/psi-to-code/representations/object-file/published",
    "source-rust/subsystems/compiler/psi-to-code/targets/register-environment",
    native_stages::INSTRUCTION_SELECTION,
    "source-rust/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions",
    "source-rust/subsystems/compiler/psi-to-code/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine",
    native_stages::ENCODING_AND_LAYOUT,
];

/// Every crate named by `SELECTION_REPRESENTATIONS` or `AFTER_PREPARATION`,
/// once each.
fn native_forms() -> Vec<&'static str> {
    let mut forms: Vec<&'static str> = SELECTION_REPRESENTATIONS
        .iter()
        .chain(AFTER_PREPARATION)
        .copied()
        .collect();
    forms.sort_unstable();
    forms.dedup();
    forms
}

/// Report each of `roots` that can reach a crate under `forbidden` through
/// production dependencies, with the chain that reaches it. Dev-dependencies
/// are ignored; optional dependencies count, since a feature can enable them.
pub fn transitive_forbidden_violations(
    metadata: &Metadata,
    roots: &[&str],
    forbidden: &str,
    reason: &str,
) -> Result<Vec<String>, String> {
    transitive_violations(
        metadata,
        roots,
        |directory| under(directory, &[forbidden]),
        reason,
    )
}

/// As `transitive_forbidden_violations`, for one crate exactly: crates nested
/// in its directory are separate packages and stay allowed.
pub fn transitive_exact_violations(
    metadata: &Metadata,
    roots: &[&str],
    forbidden: &str,
    reason: &str,
) -> Result<Vec<String>, String> {
    transitive_violations(metadata, roots, |directory| directory == forbidden, reason)
}

fn transitive_violations(
    metadata: &Metadata,
    roots: &[&str],
    forbidden: impl Fn(&str) -> bool,
    reason: &str,
) -> Result<Vec<String>, String> {
    let root = Path::new(&metadata.workspace_root);
    let mut packages: BTreeMap<String, &Package> = BTreeMap::new();
    for package in &metadata.packages {
        if let Some(parent) = Path::new(&package.manifest_path).parent() {
            packages.insert(normalize_relative(root, parent)?, package);
        }
    }
    let mut violations = Vec::new();
    for &start in roots {
        let Some(&first) = packages.get(start) else {
            return Err(format!("{start} is absent from the workspace"));
        };
        let mut pending = vec![(start.to_owned(), vec![first.name.clone()])];
        let mut visited = BTreeSet::new();
        while let Some((directory, chain)) = pending.pop() {
            if !visited.insert(directory.clone()) {
                continue;
            }
            if forbidden(&directory) {
                violations.push(format!("{}: {reason}", chain.join(" -> ")));
                continue;
            }
            let Some(&package) = packages.get(&directory) else {
                return Err(format!(
                    "{}: path dependency is not a workspace member: {directory}",
                    chain.join(" -> ")
                ));
            };
            for dependency in &package.dependencies {
                if dependency.kind.as_deref() == Some("dev") {
                    continue;
                }
                let Some(dep_path) = &dependency.path else {
                    continue;
                };
                let rel = normalize_relative(root, Path::new(dep_path))?;
                let mut next = chain.clone();
                next.push(
                    packages
                        .get(&rel)
                        .map_or_else(|| dependency.name.clone(), |package| package.name.clone()),
                );
                pending.push((rel, next));
            }
        }
    }
    Ok(violations)
}

fn exact_package_forbidden_dependencies(
    metadata: &Metadata,
    owner: &str,
    forbidden: &[&str],
    reason: &str,
) -> Result<Vec<String>, String> {
    let root = Path::new(&metadata.workspace_root);
    let mut violations = Vec::new();
    for package in &metadata.packages {
        let Some(parent) = Path::new(&package.manifest_path).parent() else {
            continue;
        };
        let rel = normalize_relative(root, parent)?;
        if rel != owner {
            continue;
        }
        for dependency in &package.dependencies {
            if dependency.kind.as_deref() == Some("dev") {
                continue;
            }
            let Some(path) = dependency.path.as_deref() else {
                continue;
            };
            let dep_rel = normalize_relative(root, Path::new(path))?;
            if forbidden.contains(&dep_rel.as_str()) {
                violations.push(format!("{rel} -> {}: {reason}", dependency.name));
            }
        }
    }
    Ok(violations)
}

pub fn dependency_violations(
    metadata: &Metadata,
    entrance_path: &str,
    owners: &[&str],
) -> Result<Vec<String>, String> {
    let root = Path::new(&metadata.workspace_root);
    let mut packages: BTreeMap<String, &Package> = BTreeMap::new();
    for package in &metadata.packages {
        if let Some(parent) = Path::new(&package.manifest_path).parent() {
            let rel = normalize_relative(root, parent)?;
            packages.insert(rel, package);
        }
    }
    if !packages.contains_key(entrance_path) {
        return Err(format!("{entrance_path} is absent from the workspace"));
    }
    let mut pending = vec![(entrance_path.to_owned(), Vec::<String>::new())];
    let mut visited = BTreeSet::new();
    let mut violations = Vec::new();
    while let Some((directory, parents)) = pending.pop() {
        if !visited.insert(directory.clone()) {
            continue;
        }
        let Some(&package) = packages.get(&directory) else {
            return Err(format!(
                "path dependency is not a workspace member: {directory}"
            ));
        };
        let mut chain = parents;
        chain.push(package.name.clone());
        if !under(&directory, owners) {
            violations.push(format!("{}: {directory}", chain.join(" -> ")));
            continue;
        }
        for dependency in &package.dependencies {
            if dependency.kind.as_deref() == Some("dev") {
                continue;
            }
            let Some(dep_path) = &dependency.path else {
                continue;
            };
            let rel = normalize_relative(root, Path::new(dep_path))?;
            pending.push((rel, chain.clone()));
        }
    }
    Ok(violations)
}

/// The shared Psi format can be used by either compiler. Its dependency tree
/// cannot contain a compiler, and neither compiler may run the other through a helper.
pub fn pipeline_dependency_violations(metadata: &Metadata) -> Result<Vec<String>, String> {
    const SOURCE: &str = "source-rust/subsystems/compiler/source-to-psi";
    const BUILD: &str = "source-rust/subsystems/compiler/build";
    const NATIVE: &str = native_stages::DRIVER;

    let root = Path::new(&metadata.workspace_root);
    let mut packages = BTreeMap::new();
    let mut edges = BTreeMap::<String, Vec<String>>::new();
    let mut violations = Vec::new();
    for package in &metadata.packages {
        let directory = Path::new(&package.manifest_path)
            .parent()
            .ok_or("manifest has no parent")?;
        let owner = normalize_relative(root, directory)?;
        packages.insert(owner.clone(), &package.name);
        for dep in &package.dependencies {
            let Some(path) = &dep.path else { continue };
            let dependency = normalize_relative(root, Path::new(path))?;
            if dep.kind.as_deref() == Some("dev") {
                if (under(&owner, &[SOURCE]) || under(&owner, SHARED_PSI))
                    && under(&dependency, &[NATIVE])
                {
                    violations.push(format!(
                        "{} -> {}: a source or Psi test imports native compilation ({dependency})",
                        package.name, dep.name
                    ));
                } else if under(&owner, SHARED_PSI)
                    && (under(&dependency, &[SOURCE, BUILD]) || dependency == PRODUCT_COORDINATOR)
                {
                    violations.push(format!(
                        "{} -> {}: a Psi test imports compilation or Build ({dependency})",
                        package.name, dep.name
                    ));
                } else if under(&owner, &[PSI_RECORDS])
                    && !under(&owner, PSI_CONSUMERS)
                    && under(&dependency, PSI_CONSUMERS)
                {
                    violations.push(format!("{} -> {}: a Psi record test imports an artifact or execution owner ({dependency})", package.name, dep.name));
                }
            } else {
                edges.entry(owner.clone()).or_default().push(dependency);
            }
        }
    }
    // Psi records and their readers share a directory. Readers may use other readers
    // while the program records, including their nested crates, must remain independent.
    for (owners, excluded_owners, forbidden, forbidden_packages) in [
        (&[SOURCE][..], &[][..], &[NATIVE][..], &[][..]),
        (
            SHARED_PSI,
            &[][..],
            &[SOURCE, NATIVE, BUILD][..],
            &[PRODUCT_COORDINATOR][..],
        ),
        (&[PSI_RECORDS][..], PSI_CONSUMERS, PSI_CONSUMERS, &[][..]),
        (&[NATIVE][..], &[][..], &[SOURCE][..], &[][..]),
    ] {
        let mut pending = VecDeque::new();
        let mut seen = BTreeSet::new();
        for (path, name) in &packages {
            if under(path, owners) && !under(path, excluded_owners) {
                pending.push_back((path.as_str(), name.to_string()));
                seen.insert(path.as_str());
            }
        }
        if pending.is_empty() {
            return Err(format!(
                "compiler boundary has no package under {}",
                owners.join(", ")
            ));
        }
        while let Some((path, chain)) = pending.pop_front() {
            for next in edges.get(path).into_iter().flatten() {
                if !seen.insert(next.as_str()) {
                    continue;
                }
                let next_name = packages
                    .get(next)
                    .map_or(next.as_str(), |name| name.as_str());
                let chain = format!("{chain} -> {next_name}");
                // Native admission reads the published record. Keep walking its dependencies
                // so a record cannot hide a call back into the source compiler.
                let reads_publication = owners == [NATIVE]
                    && path == NATIVE_PROVIDER_DEMAND
                    && next == SOURCE_PROVIDER_PUBLICATION;
                if (under(next, forbidden) && !reads_publication)
                    || forbidden_packages.contains(&next.as_str())
                {
                    violations.push(format!("forbidden compiler dependency: {chain} ({next})"));
                } else {
                    pending.push_back((next, chain));
                }
            }
        }
    }
    Ok(violations)
}

fn collect_files_with_ext(
    dir: &Path,
    ext: &str,
    out: &mut Vec<PathBuf>,
    violations: &mut Vec<String>,
) {
    let entries = match fs::read_dir(dir) {
        Ok(entries) => entries,
        Err(error) => {
            violations.push(format!("{}: {error}", dir.display()));
            return;
        }
    };
    let mut entries_with_type = Vec::new();
    for entry in entries {
        match entry {
            Ok(entry) => {
                let path = entry.path();
                let is_dir = match entry.file_type() {
                    Ok(ft) if ft.is_symlink() => path.is_dir(),
                    Ok(ft) => ft.is_dir(),
                    Err(error) => {
                        violations.push(format!("{}: {error}", path.display()));
                        continue;
                    }
                };
                entries_with_type.push((path, is_dir));
            }
            Err(error) => violations.push(format!("{}: {error}", dir.display())),
        }
    }
    entries_with_type.sort_by(|a, b| a.0.cmp(&b.0));
    for (path, is_dir) in entries_with_type {
        if is_dir {
            if path.file_name().is_some_and(|name| name != "_recycling") {
                collect_files_with_ext(&path, ext, out, violations);
            }
        } else if path.extension().is_some_and(|e| e == ext) {
            out.push(path);
        }
    }
}

fn collect_rs_files(dir: &Path, out: &mut Vec<PathBuf>, violations: &mut Vec<String>) {
    collect_files_with_ext(dir, "rs", out, violations);
}

fn read_audited_source(
    path: &Path,
    relative: &str,
    violations: &mut Vec<String>,
) -> Option<String> {
    match fs::read_to_string(path) {
        Ok(text) => Some(text),
        Err(error) => {
            violations.push(format!("{relative}: {error}"));
            None
        }
    }
}

fn line_has_retired_string_representation_spelling(line: &str) -> bool {
    if !line.contains("\"string\"") {
        return false;
    }
    let compact: String = line.chars().filter(|c| !c.is_whitespace()).collect();
    if compact.contains("name==\"string\"")
        || compact.contains("name!=\"string\"")
        || compact.contains("\"string\"==name")
        || compact.contains("\"string\"!=name")
    {
        return true;
    }
    if (compact.contains(")==\"string\"")
        || compact.contains(")!=\"string\"")
        || compact.contains("\"string\"==")
        || compact.contains("\"string\"!="))
        && compact.contains(".as_str(")
    {
        return true;
    }
    if compact.contains("matches!(")
        && compact.contains(".as_str(")
        && compact.contains("\"string\"")
    {
        return true;
    }
    false
}

/// The entry points of the target-operation plan validator.
const PLAN_VALIDATOR_ENTRIES: &[&str] = &[
    "verify_execution_plan(",
    "verify_target_operation_plan_with_closed_module(",
];
/// The crate that defines the validator, and the one production caller: the
/// explicit stage-validator request (`omega --validator ...`).
const PLAN_VALIDATOR_CALLERS: &[&str] = &[
    "source-rust/subsystems/compiler/psi-to-code/pipeline/01_select/01_abstract-operations-to-selected-instructions/target-lowering/src/preparation/",
    "source-rust/subsystems/compiler/psi-to-code/verification/published-objects/src/verify_published_objects.rs",
];

/// The target-operation accessor for its working program.
const WORKING_PROGRAM_ACCESSORS: &[&str] = &["working_program_for_validation"];
const TARGET_REPLAY_RECORD: &str = "source-rust/subsystems/compiler/psi-to-code/pipeline/01_select/01_abstract-operations-to-selected-instructions/target-lowering/src/target_replay.rs";
/// Binding belongs to the driver after preparation, not to setters on the
/// prepared stage output. Neither the old definitions nor callers may return.
const RETIRED_INSTALLATION_SETTERS: &[&str] = &[
    "with_installed_entry_execution",
    "with_installed_stack_requirements",
];
/// Stage 04 and the published-object validator.
const WORKING_PROGRAM_READERS: &[&str] = &[
    "source-rust/subsystems/compiler/psi-to-code/pipeline/01_select/01_abstract-operations-to-selected-instructions/target-lowering/src/target_lowering/",
    "source-rust/subsystems/compiler/psi-to-code/verification/published-objects/src/verify_published_objects.rs",
];

/// Both replay gateways were deleted. Naming either, including declaring its
/// module again, is refused, so object production cannot regain access to the
/// target-operation working program under another name.
const IMAGE_REPLAY_GATEWAYS: &[&str] = &["retained_working_program", "retained_source_validation"];
const IMAGE_REPLAY_READERS: &[&str] = &[
    "source-rust/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/src/function_fragments/validation/validation.rs",
];

fn is_test_source(relative: &str) -> bool {
    relative.contains("/tests/")
        || Path::new(relative)
            .file_name()
            .is_some_and(|name| name == "tests.rs")
}

fn line_calls_any(line: &str, entries: &[&str]) -> bool {
    let code = line.trim_start();
    !code.starts_with("//") && entries.iter().any(|entry| code.contains(entry))
}

/// Report each line in the active Rust implementation that calls one of `entries`
/// outside the files or directories in `allowed` and outside tests.
#[cfg(test)]
fn call_violations(
    root: &Path,
    entries: &[&str],
    allowed: &[&str],
    declarations: &[(&str, &str)],
    reason: &str,
) -> Vec<String> {
    call_violations_in(root, "source-rust", entries, allowed, declarations, reason)
}

#[cfg(test)]
fn call_violations_in(
    root: &Path,
    scope: &str,
    entries: &[&str],
    allowed: &[&str],
    declarations: &[(&str, &str)],
    reason: &str,
) -> Vec<String> {
    let mut violations = Vec::new();
    let mut files = Vec::new();
    let directory = root.join(scope);
    if !directory.is_dir() {
        return vec![format!("{scope}: implementation directory is missing")];
    }
    collect_rs_files(&directory, &mut files, &mut violations);
    for path in files {
        let rel = path
            .strip_prefix(root)
            .unwrap_or(&path)
            .to_string_lossy()
            .replace('\\', "/");
        if allowed.iter().any(|owner| {
            if owner.ends_with('/') {
                rel.starts_with(owner)
            } else {
                rel == *owner
            }
        }) || is_test_source(&rel)
        {
            continue;
        }
        let Some(text) = read_audited_source(&path, &rel, &mut violations) else {
            continue;
        };
        for (index, line) in text.lines().enumerate() {
            if line_calls_any(line, entries)
                && !declarations
                    .iter()
                    .any(|(file, declaration)| rel == *file && line.trim() == *declaration)
            {
                violations.push(format!("{rel}:{}: {reason}", index + 1));
            }
        }
    }
    violations
}

/// Each ordinary stage reads its current input form, carrying the instructions,
/// contracts and settled requirements its successor needs, not earlier program
/// containers. Explicit validator requests borrow original replay owners apart
/// from the ordinary path. Each row names a file, its entry and allowed arity;
/// parameters past the first are configuration.
const SINGLE_FORM_ENTRIES: &[(&str, &str, usize)] = &[
    (
        "source-rust/subsystems/compiler/psi-to-code/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/src/select_instructions.rs",
        "select_instructions",
        1,
    ),
    (
        "source-rust/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout/src/encoding/encode.rs",
        "encode",
        1,
    ),
    (
        "source-rust/subsystems/compiler/psi-to-code/representations/machine-code/encoding-admission/src/validate_encoding.rs",
        "validate_optimized_layout_independent_selected_form_encoding",
        1,
    ),
    (
        "source-rust/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout/src/resolve_layout.rs",
        "publish",
        1,
    ),
    (
        "source-rust/subsystems/compiler/psi-to-code/representations/machine-code/encoding-admission/src/layout/layout.rs",
        "validate_optimized_resolved_selected_form_layout",
        1,
    ),
    (
        "source-rust/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout/src/resolve_layout.rs",
        "publish_function_body",
        2,
    ),
];

/// The parameters of `pub fn <name>` in `text`, split at top-level commas,
/// or `None` when the function is not defined there.
fn public_function_parameters(text: &str, name: &str) -> Option<Vec<String>> {
    let needle = format!("pub fn {name}");
    let rest = text.match_indices(&needle).find_map(|(index, _)| {
        let rest = &text[index + needle.len()..];
        rest.starts_with(['<', '(']).then_some(rest)
    })?;
    // Skip a generic parameter list, which may itself contain parentheses.
    let mut depth = 0usize;
    let mut open = None;
    for (index, character) in rest.char_indices() {
        match character {
            '<' => depth += 1,
            '>' => depth = depth.saturating_sub(1),
            '(' if depth == 0 => {
                open = Some(index);
                break;
            }
            _ => {}
        }
    }
    let body = &rest[open? + 1..];
    let mut parameters = Vec::new();
    let mut current = String::new();
    let mut nesting = 0usize;
    for character in body.chars() {
        match character {
            '(' | '<' | '[' | '{' => nesting += 1,
            ')' if nesting == 0 => break,
            ')' | '>' | ']' | '}' => nesting = nesting.saturating_sub(1),
            ',' if nesting == 0 => {
                parameters.push(std::mem::take(&mut current));
                continue;
            }
            _ => {}
        }
        current.push(character);
    }
    parameters.push(current);
    Some(
        parameters
            .into_iter()
            .map(|parameter| parameter.trim().to_owned())
            .filter(|parameter| !parameter.is_empty())
            .collect(),
    )
}

pub fn single_form_entry_violations(root: &Path) -> Vec<String> {
    let mut violations = Vec::new();
    for &(file, name, allowed) in SINGLE_FORM_ENTRIES {
        let Ok(text) = fs::read_to_string(root.join(file)) else {
            violations.push(format!("{file}: missing; it should define `{name}`"));
            continue;
        };
        match public_function_parameters(&text, name) {
            None => violations.push(format!("{file}: `pub fn {name}` is not defined here")),
            Some(parameters) if parameters.len() != allowed => violations.push(format!(
                "{file}: `{name}` takes {} parameters, not {allowed}; carry what it needs in its input form",
                parameters.len()
            )),
            Some(_) => {}
        }
    }
    violations
}

/// Stage 04 publishes the prepared execution plan; its working program is
/// scratch that only stage 04 and validators of its output may read. A later
/// stage that read it would depend on a form the plan was meant to replace.
#[cfg(test)]
pub fn working_program_read_violations(root: &Path) -> Vec<String> {
    call_violations(
        root,
        WORKING_PROGRAM_ACCESSORS,
        WORKING_PROGRAM_READERS,
        &[(
            TARGET_REPLAY_RECORD,
            "pub fn working_program_for_validation(&self) -> &TargetOperationPlan {",
        )],
        "the target-operation working program is read outside stage 04, its validators and tests; read the prepared execution plan",
    )
}

/// Package review reads issued source demand, and an audited image reads its
/// own frozen target. Only the original publishing operations can issue them.
#[cfg(test)]
fn retained_publication_violations(root: &Path) -> Vec<String> {
    let mut errors = call_violations_in(
        root,
        "source-rust",
        &["publish_package_review_numeric_requirements"],
        &[
            "source-rust/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/src/provider_supply/package_review.rs",
        ],
        &[(
            "source-rust/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/src/source/package_review.rs",
            "pub(crate) fn publish_package_review_numeric_requirements(",
        )],
        "package numeric review demand can only be issued when publishing the accepted provider request",
    );
    errors.extend(call_violations(
        root,
        &["issue_target_provider_demand"],
        &[
            "source-rust/subsystems/compiler/source-to-psi/representations/published-target-providers/publication.rs",
            "source-rust/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/src/provider_supply/demand.rs",
        ],
        &[],
        "only the accepted source judgment can issue target provider demand for its published artifact",
    ));
    errors.extend(call_violations(root, &["retain_selected_body_facts"], &["source-rust/subsystems/compiler/psi-to-code/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/src/select_instructions.rs"], &[("source-rust/subsystems/compiler/psi-to-code/representations/post-allocation-machine/body-facts/src/lib.rs", "pub fn retain_selected_body_facts(")], "only instruction selection may issue the joined body facts"));
    errors.extend(call_violations(root, &["into_framed_body_facts"], &["source-rust/subsystems/compiler/psi-to-code/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/entry-planning/src/imports.rs"], &[("source-rust/subsystems/compiler/psi-to-code/representations/post-allocation-machine/body-facts/src/lib.rs", "pub fn into_framed_body_facts(")], "only frame publication may open the carried body facts"));
    errors.extend(call_violations(
        root,
        &["retain_target_operations"],
        &["source-rust/subsystems/compiler/psi-to-code/pipeline/01_select/01_abstract-operations-to-selected-instructions/target-lowering/src/target_lowering/target_lowering.rs"],
        &[(TARGET_REPLAY_RECORD, "pub(crate) fn retain_target_operations(")],
        "only native program planning can issue the archived target with its emitted facts",
    ));
    errors.extend(call_violations(
        root,
        &["issue_target_audit"],
        &[TARGET_REPLAY_RECORD],
        &[(
            "source-rust/subsystems/compiler/psi-to-code/representations/target-operations/target-vocabulary/src/publication/admission.rs",
            "pub fn issue_target_audit(&mut self) -> Result<(), &'static str> {",
        )],
        "only the target replay issuer can mint a target audit token",
    ));
    errors.extend(call_violations(
        root,
        &[
            "target_for_correspondence",
            ".retained_target_operations",
            "::retained_target_operations",
        ],
        &[
            "source-rust/subsystems/compiler/psi-to-code/tests/physical_publication/mod.rs",
            "source-rust/subsystems/compiler/psi-to-code/verification/published-objects/src/verify_published_objects.rs",
        ],
        &[
            (TARGET_REPLAY_RECORD, "pub fn target_for_correspondence(&self) -> &TargetOperationsForReplay {"),
        ],
        "only explicit object correspondence audits may inspect the original target forms",
    ));
    errors
}

/// Production must not reach stage 04 through a replay helper or its import.
#[cfg(test)]
pub fn image_replay_read_violations(root: &Path) -> Vec<String> {
    call_violations(
        root,
        IMAGE_REPLAY_GATEWAYS,
        IMAGE_REPLAY_READERS,
        &[],
        "image production names a retained-program replay gateway; read the prepared execution plan",
    )
}

/// Backend publication reads current callable facts and the carried preparation
/// root, not the target operation plan or the earlier optimization output.
#[cfg(test)]
pub fn backend_execution_plan_read_violations(root: &Path) -> Vec<String> {
    call_violations_in(
        root,
        "source-rust/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image",
        &["execution_plan"],
        &[
            "source-rust/subsystems/compiler/psi-to-code/verification/published-objects/src/verify_published_objects.rs",
        ],
        &[],
        "backend production reads an earlier execution plan; read current execution contracts",
    )
}

#[cfg(test)]
pub fn representation_spelling_violations(root: &Path) -> Vec<String> {
    let mut violations = Vec::new();
    for owner in [
        "source-rust/subsystems/compiler",
        "source-rust/subsystems/interpreter",
    ] {
        let mut files = Vec::new();
        collect_rs_files(&root.join(owner), &mut files, &mut violations);
        for path in files {
            let rel = path
                .strip_prefix(root)
                .unwrap_or(&path)
                .to_string_lossy()
                .replace('\\', "/");
            let Some(text) = read_audited_source(&path, &rel, &mut violations) else {
                continue;
            };
            for (index, line) in text.lines().enumerate() {
                if line_has_retired_string_representation_spelling(line) {
                    violations.push(format!(
                        "{rel}:{}: runtime representation depends on retired text spelling",
                        index + 1
                    ));
                }
            }
        }
    }
    violations
}

struct SourceCallRule {
    scope: &'static str,              // Directory prefix under the repo root to scan.
    entries: &'static [&'static str], // Literal substrings matched on non-`//` lines.
    allowed: &'static [&'static str], // Trailing `/` matches a directory prefix; otherwise exact file path.
    declarations: &'static [(&'static str, &'static str)], // `(file, trimmed_line)` pairs exempt so definitions are not flagged as calls.
    reason: &'static str,
}

// @Volatile: keep in sync with the `#[cfg(test)]` `call_violations` wrappers above
// (`working_program_read_violations`, `retained_publication_violations`,
// `image_replay_read_violations`, `backend_execution_plan_read_violations`), which
// test these rules individually while `source_rust_audit_violations` runs them in one pass.
const SOURCE_RUST_CALL_RULES: &[SourceCallRule] = &[
    SourceCallRule {
        scope: "source-rust",
        entries: &["bind_target_reach"],
        allowed: &[
            "source-rust/subsystems/compiler/psi-to-code/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/execution-scope/src/execution_scope.rs",
        ],
        declarations: &[(
            "source-rust/subsystems/compiler/psi-to-code/representations/target-bound-program/native_execution_scope.rs",
            "pub fn bind_target_reach(",
        )],
        reason: "stage 01 issues reachability before a native body can be lowered",
    },
    SourceCallRule {
        scope: "source-rust",
        entries: PLAN_VALIDATOR_ENTRIES,
        allowed: PLAN_VALIDATOR_CALLERS,
        declarations: &[],
        reason: "stage 02's plan validator is called outside the explicit validator request and tests",
    },
    SourceCallRule {
        scope: "source-rust",
        entries: WORKING_PROGRAM_ACCESSORS,
        allowed: WORKING_PROGRAM_READERS,
        declarations: &[(
            TARGET_REPLAY_RECORD,
            "pub fn working_program_for_validation(&self) -> &TargetOperationPlan {",
        )],
        reason: "the target-operation working program is read outside stage 04, its validators and tests; read the prepared execution plan",
    },
    SourceCallRule {
        scope: "source-rust",
        entries: &["publish_package_review_numeric_requirements"],
        allowed: &[
            "source-rust/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/src/provider_supply/package_review.rs",
        ],
        declarations: &[(
            "source-rust/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/src/source/package_review.rs",
            "pub(crate) fn publish_package_review_numeric_requirements(",
        )],
        reason: "package numeric review demand can only be issued when publishing the accepted provider request",
    },
    SourceCallRule {
        scope: "source-rust",
        entries: &["issue_target_provider_demand"],
        allowed: &[
            "source-rust/subsystems/compiler/source-to-psi/representations/published-target-providers/publication.rs",
            "source-rust/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/src/provider_supply/demand.rs",
        ],
        declarations: &[],
        reason: "only the accepted source judgment can issue target provider demand for its published artifact",
    },
    SourceCallRule {
        scope: "source-rust",
        entries: &["retain_selected_body_facts"],
        allowed: &[
            "source-rust/subsystems/compiler/psi-to-code/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/src/select_instructions.rs",
        ],
        declarations: &[(
            "source-rust/subsystems/compiler/psi-to-code/representations/post-allocation-machine/body-facts/src/lib.rs",
            "pub fn retain_selected_body_facts(",
        )],
        reason: "only instruction selection may issue the joined body facts",
    },
    SourceCallRule {
        scope: "source-rust",
        entries: &["into_framed_body_facts"],
        allowed: &[
            "source-rust/subsystems/compiler/psi-to-code/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/entry-planning/src/imports.rs",
        ],
        declarations: &[(
            "source-rust/subsystems/compiler/psi-to-code/representations/post-allocation-machine/body-facts/src/lib.rs",
            "pub fn into_framed_body_facts(",
        )],
        reason: "only frame publication may open the carried body facts",
    },
    SourceCallRule {
        scope: "source-rust",
        entries: &["retain_target_operations"],
        allowed: &[
            "source-rust/subsystems/compiler/psi-to-code/pipeline/01_select/01_abstract-operations-to-selected-instructions/target-lowering/src/target_lowering/target_lowering.rs",
        ],
        declarations: &[(
            TARGET_REPLAY_RECORD,
            "pub(crate) fn retain_target_operations(",
        )],
        reason: "only native program planning can issue the archived target with its emitted facts",
    },
    SourceCallRule {
        scope: "source-rust",
        entries: &["issue_target_audit"],
        allowed: &[TARGET_REPLAY_RECORD],
        declarations: &[(
            "source-rust/subsystems/compiler/psi-to-code/representations/target-operations/target-vocabulary/src/publication/admission.rs",
            "pub fn issue_target_audit(&mut self) -> Result<(), &'static str> {",
        )],
        reason: "only the target replay issuer can mint a target audit token",
    },
    SourceCallRule {
        scope: "source-rust",
        entries: &[
            "target_for_correspondence",
            ".retained_target_operations",
            "::retained_target_operations",
        ],
        allowed: &[
            "source-rust/subsystems/compiler/psi-to-code/tests/physical_publication/mod.rs",
            "source-rust/subsystems/compiler/psi-to-code/verification/published-objects/src/verify_published_objects.rs",
        ],
        declarations: &[(
            TARGET_REPLAY_RECORD,
            "pub fn target_for_correspondence(&self) -> &TargetOperationsForReplay {",
        )],
        reason: "only explicit object correspondence audits may inspect the original target forms",
    },
    SourceCallRule {
        scope: "source-rust",
        entries: IMAGE_REPLAY_GATEWAYS,
        allowed: IMAGE_REPLAY_READERS,
        declarations: &[],
        reason: "image production names a retained-program replay gateway; read the prepared execution plan",
    },
    SourceCallRule {
        scope: "source-rust/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image",
        entries: &["execution_plan"],
        allowed: &[
            "source-rust/subsystems/compiler/psi-to-code/verification/published-objects/src/verify_published_objects.rs",
        ],
        declarations: &[],
        reason: "backend production reads an earlier execution plan; read current execution contracts",
    },
    SourceCallRule {
        scope: "source-rust",
        entries: RETIRED_INSTALLATION_SETTERS,
        allowed: &[],
        declarations: &[],
        reason: "installation records mutate a prepared stage output; bind one checked receipt in the driver and pass it beside the plan",
    },
];

/// Evaluate `representation_spelling_violations` and every `SOURCE_RUST_CALL_RULES`
/// check in one parallel pass so each `.rs` file under `source-rust/` is read once.
fn source_rust_audit_violations(root: &Path) -> Vec<String> {
    let mut violations = Vec::new();
    let rust_root = root.join("source-rust");
    if !rust_root.is_dir() {
        return vec!["source-rust: implementation directory is missing".to_owned()];
    }
    for scope in [
        "source-rust/subsystems/compiler",
        "source-rust/subsystems/interpreter",
        "source-rust/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image",
    ] {
        if !root.join(scope).is_dir() {
            violations.push(format!("{scope}: implementation directory is missing"));
        }
    }

    let mut files = Vec::new();
    collect_rs_files(&rust_root, &mut files, &mut violations);

    let workers = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4)
        .clamp(1, 8);
    let chunk_size = files.len().div_ceil(workers).max(1);

    let thread_results = std::thread::scope(|s| {
        let mut handles = Vec::new();
        for chunk in files.chunks(chunk_size) {
            handles.push(s.spawn(move || {
                let mut local = Vec::new();
                for path in chunk {
                    let rel = path
                        .strip_prefix(root)
                        .unwrap_or(path)
                        .to_string_lossy()
                        .replace('\\', "/");
                    let check_spelling = rel.starts_with("source-rust/subsystems/compiler/")
                        || rel.starts_with("source-rust/subsystems/interpreter/");
                    let is_test = is_test_source(&rel);
                    let any_call_rule = !is_test
                        && SOURCE_RUST_CALL_RULES.iter().any(|rule| {
                            (rel == rule.scope || rel.starts_with(&format!("{}/", rule.scope)))
                                && !rule.allowed.iter().any(|owner| {
                                    if owner.ends_with('/') {
                                        rel.starts_with(owner)
                                    } else {
                                        rel == *owner
                                    }
                                })
                        });
                    if !check_spelling && !any_call_rule {
                        continue;
                    }
                    let Some(text) = read_audited_source(path, &rel, &mut local) else {
                        continue;
                    };
                    if check_spelling && text.contains("\"string\"") {
                        for (index, line) in text.lines().enumerate() {
                            if line_has_retired_string_representation_spelling(line) {
                                local.push(format!(
                                    "{rel}:{}: runtime representation depends on retired text spelling",
                                    index + 1
                                ));
                            }
                        }
                    }
                    if !is_test {
                        for rule in SOURCE_RUST_CALL_RULES {
                            if !(rel == rule.scope
                                || rel.starts_with(&format!("{}/", rule.scope)))
                            {
                                continue;
                            }
                            if rule.allowed.iter().any(|owner| {
                                if owner.ends_with('/') {
                                    rel.starts_with(owner)
                                } else {
                                    rel == *owner
                                }
                            }) {
                                continue;
                            }
                            if !rule.entries.iter().any(|entry| text.contains(entry)) {
                                continue;
                            }
                            for (index, line) in text.lines().enumerate() {
                                if line_calls_any(line, rule.entries)
                                    && !rule.declarations.iter().any(|(file, declaration)| {
                                        rel == *file && line.trim() == *declaration
                                    })
                                {
                                    local.push(format!("{rel}:{}: {}", index + 1, rule.reason));
                                }
                            }
                        }
                    }
                }
                local
            }));
        }
        handles
            .into_iter()
            .flat_map(|h| h.join().expect("boundary worker thread panicked"))
            .collect::<Vec<_>>()
    });
    violations.extend(thread_results);
    violations.sort();
    violations
}

/// Allowed package dependencies for each Omega-written subsystem under `source/subsystems/`.
/// Keeps `source/`'s layered DAG acyclic and enforces the same Psi/source firewall as `source-rust/`.
const SOURCE_SUBSYSTEM_RULES: &[(&str, &[&str], &str)] = &[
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
    // Match the protocol adapter before its enclosing Psi subsystem. The
    // standalone model has no dependency on its callers.
    (
        "source/subsystems/compiler/psi/semantics/storage/synchronization/adapter",
        &["omega", "sync_model"],
        "the synchronization adapter may only depend on omega and the portable protocol model",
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

const SOURCE_PACKAGE_DIRS: &[(&str, &str)] = &[
    ("source/library/system", "system"),
    ("source/library/hardware", "hardware"),
    ("source/subsystems/source", "omega_source"),
    (
        "source/subsystems/compiler/foundation",
        "compiler_foundation",
    ),
    (
        "source/subsystems/compiler/math-kernel",
        "compiler_math_kernel",
    ),
    ("source/subsystems/compiler/psi", "compiler_psi"),
    (
        "source/subsystems/compiler/psi/access/capabilities",
        "psi_access_capabilities",
    ),
    (
        "source/subsystems/compiler/psi/semantics/descriptors/lifetimes/regions",
        "descriptor_regions",
    ),
    (
        "source/subsystems/compiler/psi/semantics/references/views",
        "psi_semantics_reference_views",
    ),
    (
        "source/subsystems/compiler/psi/semantics/references/resident-references",
        "psi_semantics_resident_references",
    ),
    (
        "source/subsystems/compiler/psi/semantics/structural/projections",
        "psi_semantics_structural_projections",
    ),
    (
        "source/subsystems/compiler/psi/machines/calls",
        "psi_machine_calls",
    ),
    (
        "source/subsystems/compiler/psi/semantics/descriptors/results-core",
        "descriptor_results_core",
    ),
    (
        "source/subsystems/compiler/psi/semantics/access/ram",
        "psi_semantics_access_ram",
    ),
    (
        "source/subsystems/compiler/psi/identities/applications",
        "psi_application_identity",
    ),
    (
        "source/subsystems/compiler/psi/machines/effect-contracts",
        "psi_effect_contracts",
    ),
    (
        "source/subsystems/compiler/psi/semantics/default-integer-layouts",
        "psi_default_integer_layouts",
    ),
    (
        "source/subsystems/compiler/psi/semantics/storage/synchronization/model",
        "sync_model",
    ),
    (
        "source/subsystems/compiler/psi/identities/program",
        "psi_program_identity",
    ),
    (
        "source/subsystems/compiler/psi/artifact/authorization",
        "psi_artifact_authorization",
    ),
    (
        "source/subsystems/compiler/psi/artifact/callable-encoding",
        "psi_callable_encoding",
    ),
    (
        "source/subsystems/compiler/psi/artifact/declaration-encoding",
        "psi_declaration_encoding",
    ),
    (
        "source/subsystems/compiler/psi/artifact/wire",
        "psi_artifact_wire",
    ),
    (
        "source/subsystems/compiler/psi/artifact/codec",
        "psi_artifact_codec",
    ),
    (
        "source/subsystems/compiler/psi/artifact/optimization-selections",
        "psi_optimization_selections",
    ),
    (
        "source/subsystems/compiler/psi/artifact/publication",
        "psi_publication_records",
    ),
    (
        "source/subsystems/compiler/psi/types/reflection",
        "psi_schema_reflection",
    ),
    (
        "source/subsystems/compiler/source-to-psi",
        "compiler_source_to_psi",
    ),
    (
        "source/subsystems/compiler/source-to-psi/driver/advisories",
        "compiler_driver_advisories",
    ),
    (
        "source/subsystems/compiler/source-to-psi/representations/tokens",
        "psi_tokens",
    ),
    (
        "source/subsystems/compiler/source-to-psi/representations/syntax-trees",
        "syntax_trees_text",
    ),
    (
        "source/subsystems/compiler/source-to-psi/representations/source-files/custody",
        "source_admission",
    ),
    (
        "source/subsystems/compiler/source-to-psi/representations/source-files/bundled-declarations",
        "bundled_declarations",
    ),
    (
        "source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/proofs/arithmetic",
        "stage06_proof_arithmetic",
    ),
    (
        "source/subsystems/compiler/source-to-psi/representations/symbol-resolved-trees/declarations",
        "source_declarations",
    ),
    (
        "source/subsystems/compiler/source-to-psi/representations/retained-product-selections",
        "retained_product_selections",
    ),
    (
        "source/subsystems/compiler/source-to-psi/compile_time_invocations/fixed_layouts/reflection",
        "compiler_compile_time_fixed_layouts_reflection",
    ),
    (
        "source/subsystems/compiler/source-to-psi/compile_time_invocations/fixed_layouts/schema",
        "compiler_compile_time_fixed_layouts_schema",
    ),
    (
        "source/subsystems/compiler/source-to-psi/representations/provider-choice-inputs",
        "provider_choice_inputs",
    ),
    (
        "source/subsystems/compiler/source-to-psi/representations/checked-program",
        "checked_program",
    ),
    (
        "source/subsystems/compiler/source-to-psi/representations/published-target-program",
        "published_target_program",
    ),
    (
        "source/subsystems/compiler/psi-to-code",
        "compiler_psi_to_code",
    ),
    (
        "source/subsystems/compiler/psi-to-code/representations/operation-evidence",
        "operation_evidence",
    ),
    (
        "source/subsystems/compiler/psi-to-code/representations/optimization-records",
        "optimization_core",
    ),
    (
        "source/subsystems/compiler/psi-to-code/representations/register-homes",
        "register_homes",
    ),
    (
        "source/subsystems/compiler/psi-to-code/representations/machine-code/encoding-admission",
        "native_encoding_admission",
    ),
    (
        "source/subsystems/compiler/psi-to-code/representations/machine-code/frame-admission",
        "frame_admission",
    ),
    (
        "source/subsystems/compiler/psi-to-code/targets/target",
        "backend_target",
    ),
    (
        "source/subsystems/compiler/psi-to-code/targets/intrinsics",
        "native_intrinsics",
    ),
    (
        "source/subsystems/compiler/psi-to-code/targets/register-model",
        "backend_register_model",
    ),
    (
        "source/subsystems/compiler/psi-to-code/targets/calling-conventions",
        "backend_calling_conventions",
    ),
    (
        "source/subsystems/compiler/psi-to-code/targets/target-x86_64",
        "backend_target_x86_64",
    ),
    (
        "source/subsystems/compiler/psi-to-code/targets/target-aarch64",
        "backend_target_aarch64",
    ),
    (
        "source/subsystems/compiler/psi-to-code/targets/x86_64-encoding",
        "backend_x86_64_encoding",
    ),
    (
        "source/subsystems/compiler/psi-to-code/targets/isa-x86_64",
        "backend_isa_x86_64",
    ),
    (
        "source/subsystems/compiler/psi-to-code/targets/isa-aarch64",
        "backend_isa_aarch64",
    ),
    (
        "source/subsystems/compiler/psi-to-code/targets/isa-alpha",
        "backend_isa_alpha",
    ),
    (
        "source/subsystems/compiler/psi-to-code/representations/selected-instructions",
        "native_selected_instructions",
    ),
    (
        "source/subsystems/compiler/psi-to-code/representations/bound-framed-machine",
        "bound_framed_machine",
    ),
    (
        "source/subsystems/compiler/psi-to-code/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/frame_planning/frame-protocol",
        "native_stage03_frame_protocol",
    ),
    (
        "source/subsystems/compiler/psi-to-code/targets/layout",
        "backend_target_layout",
    ),
    (
        "source/subsystems/compiler/psi-to-code/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/allocation/ipra",
        "allocate_ipra",
    ),
    (
        "source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/image",
        "native_image",
    ),
    (
        "source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/image-elf",
        "native_image_elf",
    ),
    (
        "source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/image-macho",
        "image_macho",
    ),
    (
        "source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/image-pe",
        "image_pe",
    ),
    (
        "source/subsystems/compiler/psi-to-code/targets/wasm",
        "backend_wasm",
    ),
    (
        "source/subsystems/compiler/psi-to-code/verification/installation-admission/conditions",
        "installation_conditions",
    ),
    (
        "source/subsystems/compiler/psi-to-code/verification/provider-admission/authority",
        "terminal_authority_receipts",
    ),
    ("source/subsystems/interpreter", "omega_interpreter"),
    (
        "source/subsystems/interpreter/instructions/structural/byte-sequences",
        "interpreter_byte_sequences",
    ),
    (
        "source/subsystems/interpreter/memory/memory-extents",
        "interpreter_memory_extents",
    ),
    (
        "source/subsystems/interpreter/memory/storage-access",
        "interpreter_storage_access",
    ),
    (
        "source/subsystems/interpreter/host/numerics",
        "interpreter_host_numerics",
    ),
    (
        "source/subsystems/interpreter/numeric-imports",
        "interpreter_numeric_imports",
    ),
    (
        "source/subsystems/interpreter/instructions/execution/atomics-and-call-args",
        "interpreter_atomics_and_call_args",
    ),
    ("source/subsystems/package-manager", "omega_package_manager"),
    (
        "source/subsystems/package-manager/dependencies/declarations-edit",
        "pm_dependency_declarations_edit",
    ),
    (
        "source/subsystems/package-manager/dependencies/graph-reconcile",
        "pm_dependency_graph_reconcile",
    ),
    (
        "source/subsystems/package-manager/dependencies/subject-text-framing",
        "package_manager_subject_text_framing",
    ),
    (
        "source/subsystems/package-manager/source-acquisition/local/capture-policy-and-identity",
        "package_manager_local_capture_policy_and_identity",
    ),
    (
        "source/subsystems/package-manager/lockfile",
        "package_manager_lockfile_primitives",
    ),
    (
        "source/subsystems/package-manager/project/services-and-command-state",
        "pm_project_services_and_command_state",
    ),
    (
        "source/subsystems/package-manager/lockfile/publication-transaction",
        "pm_publication_transaction",
    ),
    (
        "source/subsystems/package-manager/review/build_session",
        "package_manager_review_build_session",
    ),
    (
        "source/subsystems/package-manager/review/compare",
        "package_manager_review_compare",
    ),
    (
        "source/subsystems/package-manager/review/decision",
        "package_review_decision",
    ),
    (
        "source/subsystems/package-manager/source-acquisition",
        "source_acquisition_selection",
    ),
    (
        "source/subsystems/package-manager/transaction/review-and-state",
        "package_manager_transaction_review_and_state",
    ),
    (
        "source/subsystems/package-manager/review/evidence",
        "review_evidence",
    ),
    ("source/foundation/bignum", "omega_bignum"),
    ("source/foundation/source-text", "omega_source_text"),
    ("source/foundation/wire", "wire"),
    ("source/foundation/record-storage", "omega_record_storage"),
    ("source/foundation/diagnostics", "omega_diagnostics"),
    ("source/foundation/arena", "omega_arena"),
];

fn normalize_lexical(path: &Path) -> String {
    let mut parts: Vec<String> = Vec::new();
    for component in path.components() {
        match component {
            std::path::Component::ParentDir => {
                parts.pop();
            }
            std::path::Component::CurDir => {}
            std::path::Component::Normal(name) => {
                parts.push(name.to_string_lossy().into_owned());
            }
            _ => {}
        }
    }
    parts.join("/")
}

fn check_subsystems<'source>(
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
                    packages.permits_dependency(file, path, Some(&import.path))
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

fn source_violations(root: &Path) -> Vec<String> {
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
    violations.sort();
    violations
}

#[cfg(test)]
fn build_fixture(name: &str, paths: &[&str]) -> String {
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
fn source_subsystem_violations(root: &Path) -> Vec<String> {
    let mut violations = Vec::new();
    let modules = source_graph::read(root, &mut violations);
    let packages = source_packages::Packages::collect(&modules);
    check_subsystems(&modules, &packages, &mut violations);
    violations.sort();
    violations
}

pub fn run(args: &[String]) -> Result<(), u8> {
    if matches!(args.first(), Some(flag) if flag == "--evaluate") {
        #[cfg(feature = "evaluated-boundary")]
        return evaluated::run(&args[1..]);
        #[cfg(not(feature = "evaluated-boundary"))]
        {
            // Only the invocation that executes Build needs the production planner.
            let status = Command::new("mbx")
                .args([
                    "run",
                    "--release",
                    "-p",
                    "xtask",
                    "--features",
                    "evaluated-boundary",
                    "--",
                    "check-boundary",
                ])
                .args(args)
                .status()
                .map_err(|error| {
                    eprintln!("cannot launch evaluated boundary check: {error}");
                    2
                })?;
            return if status.success() { Ok(()) } else { Err(1) };
        }
    }
    let ownership_only = match args {
        [] => false,
        [flag] if flag == "--ownership" => true,
        _ => {
            eprintln!(
                "usage: mbx xtask check-boundary [--ownership | --evaluate <build.omg>... [--target <name> | --all-hosted] [--profile <name>] [-- <build args>...]]"
            );
            return Err(2);
        }
    };
    let root = crate::repo_root()?;
    crate::optimization_inventory::audit(&root).map_err(|error| {
        eprintln!("optimization inventory: {error}");
        1
    })?;
    let output = Command::new("cargo")
        .args(["metadata", "--no-deps", "--format-version", "1"])
        .current_dir(&root)
        .output();
    let output = match output {
        Ok(output) if output.status.success() => output,
        Ok(output) => {
            eprintln!(
                "native boundary could not be checked: {}",
                String::from_utf8_lossy(&output.stderr).trim()
            );
            return Err(2);
        }
        Err(error) => {
            eprintln!("native boundary could not be checked: {error}");
            return Err(2);
        }
    };
    let metadata: Metadata = match serde_json::from_slice(&output.stdout) {
        Ok(metadata) => metadata,
        Err(error) => {
            eprintln!("native boundary could not be checked: {error}");
            return Err(2);
        }
    };

    let check_all = || -> Result<Vec<String>, String> {
        let mut violations = linear_pipeline::layout_violations(&root)?;
        violations.extend(linear_pipeline::violations(&metadata)?);
        violations.extend(driver_calls::violations(&root)?);
        let rules = forbidden_rules();
        violations.extend(forbidden_dependency_violations(&metadata, &rules)?);
        violations.extend(stale_allowance_violations(&metadata, &rules)?);
        violations.extend(psi_ir::violations(&root)?);
        violations.extend(pipeline_dependency_violations(&metadata)?);
        violations.extend(source_violations(&root));
        if ownership_only {
            return Ok(violations);
        }
        violations.extend(single_form_entry_violations(&root));
        violations.extend(source_rust_audit_violations(&root));
        for dependency in [
            "source-rust/subsystems/compiler/psi-to-code/representations/abstract-operations/verified-optimization-input",
            "source-rust/subsystems/compiler/psi-to-code/verification/provider-admission",
        ] {
            violations.extend(transitive_exact_violations(
                &metadata,
                &["source-rust/subsystems/compiler/psi-to-code/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/execution-scope"],
                dependency,
                "entry reachability uses the checked program entry and selected providers",
            )?);
        }
        violations.extend(transitive_exact_violations(
            &metadata,
            &[
                TARGET_BOUND_PROGRAM,
                "source-rust/subsystems/compiler/psi-to-code/representations/target-bound-program/proposal",
                PUBLISHED_RUNTIME_INPUT,
                native_stages::NATIVE_ARTIFACT,
                native_stages::PRODUCT_PUBLICATION,
            ],
            VERIFIED_OPTIMIZATION_INPUT,
            "target-bound representations, runtime publication, and image/product publication must not reach verified-optimization-input",
        )?);
        violations.extend(transitive_forbidden_violations(
            &metadata,
            SELECTION_REPRESENTATIONS,
            EARLIER_PROGRAM_FORMS,
            "a representation instruction selection reads or writes reaches an earlier program form; name the operand, operation evidence or storage contract from its owning representation",
        )?);
        violations.extend(transitive_forbidden_violations(
            &metadata,
            ENTRY_AND_IMAGE_CONSUMERS,
            EARLIER_PROGRAM_FORMS,
            "entry contracts, entry planning, and image emission reach an earlier program form; name shared records from target-vocabulary or program-entry-contracts",
        )?);
        violations.extend(transitive_exact_violations(
            &metadata,
            AFTER_PREPARATION,
            STAGE_02_WORKING_FORM,
            "a stage or form after the prepared plan reaches stage 02's working program; name the record from target-vocabulary",
        )?);
        violations.extend(transitive_exact_violations(
            &metadata,
            ENTRY_AND_IMAGE_CONSUMERS,
            STAGE_02_WORKING_FORM,
            "entry contracts, entry planning, and image emission reach stage 02's working program; name the record from target-vocabulary",
        )?);
        violations.extend(transitive_exact_violations(
            &metadata,
            AFTER_PREPARATION,
            PROVIDER_ADMISSION,
            "a stage or form after the prepared plan reaches provider admission; read sealed cohorts from provider-cohorts",
        )?);
        violations.extend(transitive_exact_violations(
            &metadata,
            ENTRY_AND_IMAGE_CONSUMERS,
            PROVIDER_ADMISSION,
            "entry contracts, entry planning, and image emission reach provider admission; read sealed cohorts from provider-cohorts",
        )?);
        violations.extend(transitive_exact_violations(
            &metadata,
            AFTER_SELECTION,
            PREPARED_EXECUTION_PLAN,
            "a selected or later form reaches the prepared instruction graph; name shared records from target-vocabulary",
        )?);
        violations.extend(transitive_exact_violations(
            &metadata,
            &native_forms(),
            SEALED_TERMINAL_MODULE,
            "a native form reaches the sealed Terminal Psi module; use the Psi encoder for the record it carries",
        )?);
        violations.extend(transitive_exact_violations(
            &metadata,
            &[
                "source-rust/subsystems/compiler/psi-to-code/representations/abstract-operations",
                "source-rust/subsystems/compiler/psi-to-code/representations/abstract-operations/optimization-unit",
                "source-rust/subsystems/compiler/psi-to-code/representations/structural-storage",
            ],
            "source-rust/subsystems/compiler/psi-to-code/representations/structural-storage/queries",
            "a native record depends on storage queries that belong to the stages that call them",
        )?);
        let declaration_encoding =
            "source-rust/subsystems/compiler/psi/artifact/declaration-encoding";
        violations.extend(transitive_exact_violations(
            &metadata,
            &[declaration_encoding],
            PSI_SEMANTICS,
            "writing Psi declaration records must not compile the storage checker",
        )?);
        violations.extend(transitive_exact_violations(
            &metadata,
            &[
                declaration_encoding,
                "source-rust/subsystems/compiler/psi-to-code/representations/abstract-operations/optimization-unit",
                "source-rust/subsystems/compiler/psi-to-code/representations/structural-storage",
            ],
            "source-rust/subsystems/compiler/psi/artifact/wire",
            "native declaration identities must use psi-declaration-encoding to keep the full artifact reader out of these crates",
        )?);
        let mut native_driver_owners = PERMITTED_OWNERS.to_vec();
        native_driver_owners.push(SOURCE_PROVIDER_PUBLICATION);
        violations.extend(dependency_violations(
            &metadata,
            NATIVE_ROOT,
            &native_driver_owners,
        )?);
        let provider_selection_owners = &PERMITTED_OWNERS[1..];
        violations.extend(dependency_violations(
            &metadata,
            PROVIDER_SELECTION_ROOT,
            provider_selection_owners,
        )?);
        // Native planning now owns trust reconstruction as a private operation.
        violations.extend(dependency_violations(
            &metadata,
            linear_pipeline::NATIVE_STAGES[0],
            &native_driver_owners[1..],
        )?);
        let mut runtime_owners = vec![
            RUNTIME_ROOT,
            NATIVE_PROVIDER_RUNTIME_ROOT,
            "source-rust/foundation/bounded-process",
            "source-rust/subsystems/interpreter",
        ];
        runtime_owners.extend_from_slice(&PERMITTED_OWNERS[1..]);
        violations.extend(dependency_violations(
            &metadata,
            RUNTIME_ROOT,
            &runtime_owners,
        )?);
        // The v1 published-program crate was retired. Its maintained native
        // preparation now belongs to the driver checked above.
        let mut native_provider_owners = vec![
            NATIVE_PROVIDER_RUNTIME_ROOT,
            "source-rust/foundation/bounded-process",
        ];
        native_provider_owners.extend_from_slice(&PERMITTED_OWNERS[1..]);
        violations.extend(dependency_violations(
            &metadata,
            NATIVE_PROVIDER_RUNTIME_ROOT,
            &native_provider_owners,
        )?);
        violations.extend(exact_package_forbidden_dependencies(
            &metadata,
            PRODUCT_COORDINATOR,
            &[INTERPRETER, RUNTIME_ROOT],
            "the compiler facade does not own runtime or interpreter integration",
        )?);
        Ok(violations)
    };

    match check_all() {
        Ok(violations) if violations.is_empty() && ownership_only => {
            println!("compiler ownership and stage-reader checks pass");
            Ok(())
        }
        Ok(violations) if violations.is_empty() => {
            println!(
                "native/runtime boundaries: source-free dependencies, ownership and representation checks pass"
            );
            Ok(())
        }
        Ok(violations) => {
            println!("native/runtime architecture violations:");
            for violation in violations {
                println!("{violation}");
            }
            Err(1)
        }
        Err(error) => {
            eprintln!("native boundary could not be checked: {error}");
            Err(2)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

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
                .any(|error| error
                    .contains("source-syntax -> 06_lowered-program-to-checked-program"))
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
            row.contains("psi-to-code/driver/driver.rs:2:")
                && row.contains("target provider demand")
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

    #[test]
    fn portable_psi_package_edges_are_directional_for_imports_and_build_paths() {
        let root =
            std::env::temp_dir().join(format!("omega-artifact-edges-{}", std::process::id()));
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
        assert!(
            findings[1].contains("build.omg:4") && findings[1].contains("psi_callable_encoding")
        );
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
                violation.contains("interpreter/build.omg:3")
                    && violation.contains("syntax_trees_text")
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
                violation.contains("bad_driver_import.omg:2")
                    && violation.contains("omega_diagnostics")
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
        let vm_dir =
            dir.join("source/subsystems/interpreter/instructions/execution/vm-and-processor");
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
        let verifier_dir = dir
            .join("source/subsystems/compiler/psi/semantics/verifiers/dataflow_and_cells_verifier");
        let dataflow_dir =
            dir.join("source/subsystems/compiler/psi/semantics/descriptors/dataflow/engine");
        let cells_dir = dir.join(
            "source/subsystems/compiler/psi/semantics/storage/synchronization/private_cells/engine",
        );
        let spin_dir = dir.join(
            "source/subsystems/compiler/psi/semantics/storage/synchronization/spin/conditions",
        );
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
}
