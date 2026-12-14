//! Check one concrete Build invocation through the same package planner used by omega --check.
use package_compilation::build_declarations::DependencyPurpose;
use package_compilation::build_execution::BuildSnapshotRequest;
use package_manager::project::{RootBuildInputs, open_check_subjects};
use std::path::{Path, PathBuf};
use target::TargetProfile;

pub(super) fn run(args: &[String]) -> Result<(), u8> {
    let root = crate::repo_root()?;
    let options = Options::parse(args).map_err(|error| {
        eprintln!("check-boundary: {error}");
        2
    })?;
    evaluate(&root, options).map_err(|error| {
        eprintln!("evaluated boundary check failed: {error}");
        1
    })
}

struct Options {
    entry: PathBuf,
    target: TargetProfile,
    profile: Option<String>,
    arguments: Vec<String>,
}

impl Options {
    fn parse(args: &[String]) -> Result<Self, String> {
        let (entry, mut rest) = args.split_first().ok_or("expected a subsystem build.omg")?;
        let mut target = None;
        let mut profile = None;
        while !rest.is_empty() {
            match rest {
                [flag, remaining @ ..] if flag == "--" => {
                    rest = remaining;
                    break;
                }
                [flag, name, remaining @ ..] if flag == "--target" && target.is_none() => {
                    target = Some(name.as_str());
                    rest = remaining;
                }
                [flag, name, remaining @ ..] if flag == "--profile" && profile.is_none() => {
                    profile = Some(name.clone());
                    rest = remaining;
                }
                _ => return Err(format!("invalid or repeated option: {}", rest[0])),
            }
        }
        Ok(Self {
            entry: PathBuf::from(entry),
            target: TargetProfile::from_omega_target_name(target).map_err(|error| error.message)?,
            profile,
            arguments: rest.to_vec(),
        })
    }
}

struct Scratch(PathBuf);
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn evaluate(root: &Path, options: Options) -> Result<(), String> {
    let root = root.canonicalize().map_err(|error| error.to_string())?;
    let entry = root
        .join(options.entry)
        .canonicalize()
        .map_err(|error| error.to_string())?;
    if !entry.starts_with(root.join("source/subsystems")) || !entry.ends_with("build.omg") {
        return Err("expected a build.omg under source/subsystems".into());
    }
    let path = std::env::temp_dir().join(format!("omega-boundary-{}", std::process::id()));
    std::fs::create_dir(&path).map_err(|error| error.to_string())?;
    let scratch = Scratch(path);
    let snapshot = (options.profile.is_some() || !options.arguments.is_empty()).then(|| {
        BuildSnapshotRequest::for_activation(false)
            .with_invocation(options.profile, options.arguments)
    });
    let targets = [options.target];
    let subjects = open_check_subjects(
        &entry,
        &targets,
        true,
        false,
        &scratch.0,
        RootBuildInputs {
            snapshot,
            ..Default::default()
        },
        &|_| Ok(()),
    )
    .map_err(messages)?;
    let mut violations = Vec::new();
    let mut count = 0;
    for subject in subjects {
        count += 1;
        let entry = subject.entry.strip_prefix(&root).unwrap_or(&subject.entry);
        let result = subject
            .products
            .map_err(messages)
            .and_then(|products| audit_subject(&root, products, options.target, &mut violations));
        match result {
            Ok(stats) => println!(
                "Evaluated {} for {}. {stats}",
                entry.display(),
                options.target.target_name()
            ),
            Err(reason) => violations.push(format!("{}: {reason}", entry.display())),
        }
    }
    if count == 0 {
        return Err("Build produced no checkable subjects".into());
    }
    if !violations.is_empty() {
        violations.sort();
        violations.dedup();
        return Err(violations.join("\n"));
    }
    Ok(())
}

fn messages(errors: Vec<impl std::fmt::Display>) -> String {
    errors
        .iter()
        .map(ToString::to_string)
        .collect::<Vec<_>>()
        .join("\n")
}

fn audit_subject(
    root: &Path,
    products: package_manager::project::ProjectProducts,
    target: TargetProfile,
    violations: &mut Vec<String>,
) -> Result<String, String> {
    products.settle_rechecks(target).map_err(messages)?;
    let product = products.select(target).map_err(messages)?;
    let inputs = product.package_inputs().ok_or("no package inputs")?;
    let (packages, product_edges, build_edges) = audit_inputs(root, inputs, None, violations)?;
    // A preparation can validate a dependency without forwarding it to
    // the final Product. Audit each such closure independently.
    let validations = &product.evaluated().dependency_validation;
    for validation in validations {
        audit_inputs(
            root,
            &validation.inputs,
            Some((inputs, validation.purpose)),
            violations,
        )?;
    }
    Ok(format!(
        "Packages: {packages}, product edges: {product_edges}, build edges: {build_edges}, dependency validations: {}",
        validations.len()
    ))
}

// Preserve the planner's package identities until the edge endpoints have
// been resolved. Neither a local alias nor a captured display name is an owner.
fn audit_inputs(
    root: &Path,
    inputs: &package_compilation::PackageCompilationInputs,
    parent: Option<(
        &package_compilation::PackageCompilationInputs,
        DependencyPurpose,
    )>,
    violations: &mut Vec<String>,
) -> Result<(usize, usize, usize), String> {
    use super::{
        source_graph::{Dependency, Module, Site},
        source_packages::Packages,
    };
    let mut nodes = Vec::new();
    for (key, path) in inputs.packages() {
        let physical = path
            .canonicalize()
            .map_err(|error| format!("cannot resolve {}: {error}", path.display()))?;
        let relative = physical.strip_prefix(root).map_err(|_| {
            format!(
                "unowned package outside the repository: {}",
                physical.display()
            )
        })?;
        let directory = super::normalize_lexical(relative);
        let name = inputs
            .package_name(key)
            .ok_or_else(|| format!("missing package name at {directory}"))?;
        if !super::under(&directory, &["source/subsystems"])
            && !super::SOURCE_PACKAGE_DIRS.contains(&(directory.as_str(), name))
        {
            return Err(format!("unowned package `{name}` at {directory}"));
        }
        nodes.push((key, directory, name));
    }
    nodes.sort_unstable_by_key(|node| node.0);
    let mut modules: Vec<_> = nodes
        .iter()
        .map(|(_, directory, name)| Module {
            file: format!("{directory}/build.omg"),
            product: Some((*name).to_owned()),
            imports: Vec::new(),
            paths: Vec::new(),
        })
        .collect();
    let index = |key| {
        nodes
            .binary_search_by_key(&key, |node| node.0)
            .map_err(|_| "unresolved evaluated dependency endpoint".to_string())
    };
    let mut build_edges = 0;
    let mut product_edges = 0;
    for purpose in DependencyPurpose::ALL {
        for edge in inputs.package_uses(purpose) {
            let caller = index(edge.requester())?;
            let target = index(edge.target())?;
            let directory = &nodes[target].1;
            if purpose.is_product() {
                product_edges += 1;
            } else {
                build_edges += 1;
            }
            // Two aliases or scopes may identify the same package. Neither
            // grants a second owner to the provider.
            if !modules[caller]
                .paths
                .iter()
                .any(|path| path.directory == *directory)
            {
                modules[caller].paths.push(Dependency {
                    site: Site::Executed(purpose.name()),
                    directory: directory.clone(),
                });
            }
        }
    }
    if let Some((caller, purpose)) = parent {
        let location = caller
            .package_root(caller.root())
            .ok_or("missing validation owner")?
            .canonicalize()
            .map_err(|error| error.to_string())?;
        let relative = location
            .strip_prefix(root)
            .map_err(|_| "validation owner outside repository")?;
        let directory = super::normalize_lexical(relative);
        modules.push(Module {
            file: format!("{directory}/build.omg"),
            product: Some(
                caller
                    .package_name(caller.root())
                    .ok_or("unnamed validation owner")?
                    .to_owned(),
            ),
            imports: Vec::new(),
            paths: vec![Dependency {
                site: Site::Executed(purpose.name()),
                directory: nodes[index(inputs.root())?].1.clone(),
            }],
        });
    }
    modules.sort_unstable_by(|left, right| left.file.cmp(&right.file));
    let subsystem = |module: &Module| super::under(&module.file, &["source/subsystems"]);
    if !modules.iter().any(subsystem) || modules.windows(2).any(|pair| pair[0].file == pair[1].file)
    {
        return Err("expected unique evaluated subsystem roots".into());
    }
    let packages = Packages::collect(&modules);
    packages.validate(&modules, violations);
    super::check_subsystems(
        modules.iter().filter(|module| subsystem(module)),
        &packages,
        violations,
    );
    super::source_pipeline::check_edges(&modules, violations);
    Ok((nodes.len(), product_edges, build_edges))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::boundary::build_fixture;
    use std::fs;

    #[test]
    fn executed_profile_selects_the_dependency_even_when_hidden_in_a_helper() {
        let path = std::env::temp_dir().join(format!("omega-boundary-test-{}", std::process::id()));
        fs::create_dir(&path).unwrap();
        let root = Scratch(path);
        let subsystems = root.0.join("source/subsystems");
        for (directory, package) in [
            ("interpreter/allowed", "interpreter_allowed"),
            ("compiler/source-to-psi", "compiler_source_to_psi"),
        ] {
            let provider = subsystems.join(directory);
            fs::create_dir_all(&provider).unwrap();
            fs::write(provider.join("build.omg"), build_fixture(package, &[])).unwrap();
        }
        let entry = "source/subsystems/interpreter/build.omg";
        fs::write(
            root.0.join(entry),
            include_str!("../../tests/fixtures/evaluated_boundary/build.omg"),
        )
        .unwrap();
        let ordinary = Options::parse(&[entry.into()]).unwrap();
        evaluate(&root.0, ordinary).unwrap();
        let blocked =
            Options::parse(&[entry.into(), "--profile".into(), "blocked".into()]).unwrap();
        let findings = evaluate(&root.0, blocked).unwrap_err();
        assert!(
            findings.contains("forbidden build.omg path dependency")
                && findings.contains("compiler/source-to-psi"),
            "{findings}"
        );
        fs::write(
            root.0.join(entry),
            include_str!("../../tests/fixtures/evaluated_boundary/prepare.omg"),
        )
        .unwrap();
        fs::write(
            subsystems.join("interpreter/finish.omg"),
            build_fixture("omega_interpreter", &[]),
        )
        .unwrap();
        let staged = Options::parse(&[entry.into()]).unwrap();
        let findings = evaluate(&root.0, staged).unwrap_err();
        assert!(
            findings.contains("forbidden build.omg path dependency")
                && findings.contains("compiler/source-to-psi"),
            "{findings}"
        );
    }
}
