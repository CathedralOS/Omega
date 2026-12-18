// Support submodule of `boundary` (feature `evaluated-boundary`) that runs the
// real package planner on concrete `source/subsystems/**/build.omg` roots and
// audits their evaluated dependency closures against the same rules as the static check.
use package_compilation::build_declarations::DependencyPurpose;
use package_compilation::build_execution::BuildSnapshotRequest;
use package_manager::project::{
    CheckSubject, OfflineCheckBatch, RootBuildInputs, open_check_subjects,
};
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
    entries: Vec<PathBuf>, // Positional `build.omg` paths before the first `-` flag.
    targets: Vec<TargetProfile>, // Defaults to the host target when neither `--target` nor `--all-hosted` is passed.
    profile: Option<String>,
    arguments: Vec<String>, // Trailing Build arguments passed after `--`.
}

impl Options {
    fn parse(args: &[String]) -> Result<Self, String> {
        let count = args
            .iter()
            .take_while(|argument| !argument.starts_with('-'))
            .count();
        let (entries, mut rest) = args.split_at(count);
        if entries.is_empty() {
            return Err("expected a subsystem build.omg".into());
        }
        let mut targets = None;
        let mut profile = None;
        while !rest.is_empty() {
            match rest {
                [flag, remaining @ ..] if flag == "--" => {
                    rest = remaining;
                    break;
                }
                [flag, name, remaining @ ..] if flag == "--target" && targets.is_none() => {
                    targets = Some(vec![
                        TargetProfile::from_omega_target_name(Some(name))
                            .map_err(|error| error.message)?,
                    ]);
                    rest = remaining;
                }
                [flag, remaining @ ..] if flag == "--all-hosted" && targets.is_none() => {
                    use target::TargetPlatformFamily::{Linux, Macos, Windows};
                    targets = Some(
                        TargetProfile::ALL
                            .into_iter()
                            .filter(|profile| {
                                matches!(profile.platform_family(), Linux | Macos | Windows)
                                    && target::NativeTarget::hosted_targets()
                                        .contains(&profile.native_target())
                            })
                            .collect::<Vec<_>>(),
                    );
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
            entries: entries.iter().map(PathBuf::from).collect(),
            targets: match targets {
                Some(selected) => selected,
                None => vec![
                    TargetProfile::from_omega_target_name(None).map_err(|error| error.message)?,
                ],
            },
            profile,
            arguments: rest.to_vec(),
        })
    }
}

// Removes the per-invocation scratch directory even on early error returns.
struct Scratch(PathBuf);
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

fn evaluate(root: &Path, options: Options) -> Result<(), String> {
    let root = root.canonicalize().map_err(|error| error.to_string())?;
    let entries = options
        .entries
        .iter()
        .map(|path| {
            let entry = root
                .join(path)
                .canonicalize()
                .map_err(|error| format!("{}: {error}", path.display()))?;
            if !entry.starts_with(root.join("source/subsystems")) || !entry.ends_with("build.omg") {
                return Err(format!(
                    "expected a build.omg under source/subsystems: {}",
                    path.display()
                ));
            }
            Ok(entry)
        })
        .collect::<Result<Vec<_>, String>>()?;
    let path = std::env::temp_dir().join(format!("omega-boundary-{}", std::process::id()));
    std::fs::create_dir(&path).map_err(|error| error.to_string())?;
    let scratch = Scratch(path);
    let mut batch = (entries.len() > 1).then(OfflineCheckBatch::default);
    let mut violations = Vec::new();
    let mut reused = 0;
    for (index, entry) in entries.iter().enumerate() {
        let directory = scratch.0.join(index.to_string());
        std::fs::create_dir(&directory).map_err(|error| error.to_string())?;
        let before = violations.len();
        let prior = batch.as_ref().map_or(0, OfflineCheckBatch::reused_handoffs);
        if let Err(reason) = audit_entry(
            &root,
            entry,
            &options,
            &directory,
            batch.as_mut(),
            &mut violations,
        ) {
            violations.push(format!("{}: {reason}", entry.display()));
        }
        if let Some(current) = &mut batch {
            reused += current.reused_handoffs().saturating_sub(prior);
            // Reset the shared cache after a failing root so partial or invalid
            // state cannot affect handoff reuse for subsequent roots.
            if violations.len() != before {
                *current = OfflineCheckBatch::default();
            }
        }
    }
    if batch.is_some() {
        println!(
            "Requested {} roots and {} targets. Reused {reused} dependency handoffs.",
            entries.len(),
            options.targets.len()
        );
    }
    if !violations.is_empty() {
        violations.sort();
        violations.dedup();
        return Err(violations.join("\n"));
    }
    Ok(())
}

fn audit_entry(
    root: &Path,
    entry: &Path,
    options: &Options,
    directory: &Path,
    batch: Option<&mut OfflineCheckBatch>,
    violations: &mut Vec<String>,
) -> Result<(), String> {
    let snapshot = (options.profile.is_some() || !options.arguments.is_empty()).then(|| {
        BuildSnapshotRequest::for_activation(false)
            .with_invocation(options.profile.clone(), options.arguments.clone())
    });
    let inputs = RootBuildInputs {
        snapshot,
        ..Default::default()
    };
    let subjects: Box<dyn Iterator<Item = CheckSubject> + '_> = match batch {
        Some(batch) => Box::new(
            batch
                .open(entry, &options.targets, directory, inputs, &|_| Ok(()))
                .map_err(messages)?,
        ),
        None => Box::new(
            open_check_subjects(
                entry,
                &options.targets,
                true,
                false,
                directory,
                inputs,
                &|_| Ok(()),
            )
            .map_err(messages)?,
        ),
    };
    let mut count = 0;
    for subject in subjects {
        count += 1;
        let entry = subject.entry.strip_prefix(root).unwrap_or(&subject.entry);
        let products = match subject.products {
            Ok(products) => products,
            Err(errors) => {
                violations.push(format!("{}: {}", entry.display(), messages(errors)));
                continue;
            }
        };
        for &target in &options.targets {
            let start = violations.len();
            match audit_subject(root, &products, target, violations) {
                Ok(stats) => println!(
                    "Evaluated {} for {}. {stats}",
                    entry.display(),
                    target.target_name()
                ),
                Err(reason) => violations.push(reason),
            }
            for finding in &mut violations[start..] {
                *finding = format!("{} [{}]: {finding}", entry.display(), target.target_name());
            }
        }
    }
    if count == 0 {
        return Err("Build produced no checkable subjects".into());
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
    products: &package_manager::project::ProjectProducts,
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
    fn multi_root_options_keep_build_arguments_and_one_target_selection() {
        let parsed = Options::parse(&[
            "a/build.omg".into(),
            "b/build.omg".into(),
            "--all-hosted".into(),
            "--profile".into(),
            "release".into(),
            "--".into(),
            "--target".into(),
            "app".into(),
        ])
        .unwrap();
        assert_eq!(parsed.entries.len(), 2);
        assert_eq!(
            parsed.targets,
            [
                TargetProfile::LinuxArm64,
                TargetProfile::LinuxX64,
                TargetProfile::MacosArm64,
                TargetProfile::MacosX64,
                TargetProfile::WindowsX64,
                TargetProfile::WindowsArm64
            ]
        );
        assert_eq!(parsed.profile.as_deref(), Some("release"));
        assert_eq!(parsed.arguments, ["--target", "app"]);
        assert!(
            Options::parse(&[
                "a/build.omg".into(),
                "--target".into(),
                "linux_arm64".into(),
                "--all-hosted".into()
            ])
            .is_err()
        );
        assert!(Options::parse(&["--all-hosted".into()]).is_err());
    }

    #[test]
    fn overlapping_roots_keep_each_target_and_invalidate_changed_descendants() {
        let path = std::env::temp_dir().join(format!("omega-audit-batch-{}", std::process::id()));
        fs::create_dir(&path).unwrap();
        let scratch = Scratch(path);
        let root = scratch.0.canonicalize().unwrap();
        let base = root.join("source/subsystems");
        // The captured source records the requested path as well as the
        // canonical directory. Give both roots the identical request so
        // both the parent and its leaf can be reused on each target.
        let shared = base.join("interpreter/instructions/structural/byte-sequences");
        let shared_path = shared.to_str().unwrap().replace('\\', "/");
        for (folder, name, paths) in [
            ("interpreter/first", "first", vec![shared_path.as_str()]),
            ("interpreter/second", "second", vec![shared_path.as_str()]),
            (
                "interpreter/instructions/structural/byte-sequences",
                "interpreter_byte_sequences",
                vec!["../../../memory/memory-extents"],
            ),
            (
                "interpreter/memory/memory-extents",
                "interpreter_memory_extents",
                vec![],
            ),
            ("compiler/source-to-psi", "compiler_source_to_psi", vec![]),
        ] {
            let folder = base.join(folder);
            fs::create_dir_all(&folder).unwrap();
            fs::write(folder.join("build.omg"), build_fixture(name, &paths)).unwrap();
        }
        let leaf = base.join("interpreter/memory/memory-extents/build.omg");
        let original = fs::read_to_string(&leaf).unwrap();
        let targets = [TargetProfile::LinuxX64, TargetProfile::LinuxArm64];
        let mut batch = OfflineCheckBatch::default();
        for (step, (name, source, hits)) in [
            ("first", original.clone(), 0),
            ("second", original.clone(), 4),
            ("second", format!("\n{original}"), 0),
            (
                "second",
                build_fixture(
                    "interpreter_memory_extents",
                    &["../../../compiler/source-to-psi"],
                ),
                0,
            ),
            ("second", original, 4),
        ]
        .into_iter()
        .enumerate()
        {
            fs::write(&leaf, source).unwrap();
            let entry = base.join(format!("interpreter/{name}/build.omg"));
            let independent_directory = root.join(format!("independent-{step}"));
            let shared_directory = root.join(format!("batch-{step}"));
            let before = batch.reused_handoffs();
            let actual = batch
                .open(
                    &entry,
                    &targets,
                    &shared_directory,
                    RootBuildInputs::default(),
                    &|_| Ok(()),
                )
                .unwrap()
                .next()
                .unwrap()
                .products
                .unwrap();
            assert_eq!(batch.reused_handoffs() - before, hits, "{step}");
            for target in targets {
                let standalone = independent_directory.join(target.target_name());
                let expected = open_check_subjects(
                    &entry,
                    &[target],
                    true,
                    false,
                    &standalone,
                    RootBuildInputs::default(),
                    &|_| Ok(()),
                )
                .unwrap()
                .next()
                .unwrap()
                .products
                .unwrap();
                let mut independent = Vec::new();
                let mut shared = Vec::new();
                let control = audit_subject(&root, &expected, target, &mut independent).unwrap();
                assert_eq!(
                    audit_subject(&root, &actual, target, &mut shared).unwrap(),
                    control
                );
                assert!(
                    actual.select(target).unwrap().package_inputs().unwrap()
                        == expected.select(target).unwrap().package_inputs().unwrap()
                );
                assert_eq!(shared, independent);
                if step == 3 {
                    assert!(shared.iter().any(|finding| {
                        finding.contains("forbidden build.omg path dependency")
                            && finding.contains("compiler/source-to-psi")
                    }));
                } else {
                    assert!(shared.is_empty(), "{shared:?}");
                }
            }
        }
    }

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
