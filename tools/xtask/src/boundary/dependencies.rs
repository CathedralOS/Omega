use super::{
    linear_pipeline, native_stages,
    paths::*,
    representations::{EARLIER_PROGRAM_FORMS, SEALED_TERMINAL_MODULE},
    under,
};
use serde::Deserialize;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::path::Path;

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

pub(super) fn normalize_relative(root: &Path, target: &Path) -> Result<String, String> {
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

pub(super) fn production_edges(
    metadata: &Metadata,
) -> Result<Vec<(&Package, String, String)>, String> {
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

pub(super) fn exact_package_forbidden_dependencies(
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

pub(super) fn runtime_violations(metadata: &Metadata) -> Result<Vec<String>, String> {
    let mut violations = Vec::new();
    let mut native_driver_owners = PERMITTED_OWNERS.to_vec();
    native_driver_owners.push(SOURCE_PROVIDER_PUBLICATION);
    violations.extend(dependency_violations(
        metadata,
        NATIVE_ROOT,
        &native_driver_owners,
    )?);
    let provider_selection_owners = &PERMITTED_OWNERS[1..];
    violations.extend(dependency_violations(
        metadata,
        PROVIDER_SELECTION_ROOT,
        provider_selection_owners,
    )?);
    // Native planning now owns trust reconstruction as a private operation.
    violations.extend(dependency_violations(
        metadata,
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
        metadata,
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
        metadata,
        NATIVE_PROVIDER_RUNTIME_ROOT,
        &native_provider_owners,
    )?);
    violations.extend(exact_package_forbidden_dependencies(
        metadata,
        PRODUCT_COORDINATOR,
        &[INTERPRETER, RUNTIME_ROOT],
        "the compiler facade does not own runtime or interpreter integration",
    )?);
    Ok(violations)
}
