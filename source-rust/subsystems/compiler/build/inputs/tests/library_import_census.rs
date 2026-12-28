// Repository-wide integration test auditing bundled-library imports in `.omg`
// sources: standalone `{omega}/language/system/` and `{omega}/language/allocation/`
// mount paths are retired outside those libraries themselves, so package-aware
// consumers must reach them through declared `build.omg` dependency edges
// (excluding fail-tier fixtures and standalone roots without `build.omg`).

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

const SCAN_ROOTS: &[&str] = &["tests", "samples", "source", "bootstrap"];
const SKIPPED_DIRS: &[&str] = &["target", ".git", "node_modules"];
const MOUNTED_LIBRARIES: &[&str] = &["system", "allocation"];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .find(|directory| directory.join("rust-toolchain.toml").is_file())
        .expect("package-compilation lives under the omega-rust workspace")
        .to_path_buf()
}

fn collect_omega_files(root: &Path, out: &mut Vec<PathBuf>) {
    let entries = match fs::read_dir(root) {
        Ok(entries) => entries,
        Err(_) => return,
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            // Skip `build/` output directories next to `build.omg` or under `samples/`
            // so generated artifacts are not scanned as authored `.omg` sources.
            if (path.ends_with("build")
                && (root.join("build.omg").is_file() || root.ends_with("samples")))
                || SKIPPED_DIRS
                    .iter()
                    .any(|name| path.file_name().map(|file| file == *name).unwrap_or(false))
            {
                continue;
            }
            collect_omega_files(&path, out);
        } else if path.extension().map(|ext| ext == "omg").unwrap_or(false) {
            out.push(path);
        }
    }
}

fn bundled_packages(repo: &Path) -> BTreeMap<String, PathBuf> {
    let mut packages = BTreeMap::new();
    let library_root = repo.join("source/library");
    let mut package_dirs = Vec::new();
    if let Ok(entries) = fs::read_dir(&library_root) {
        for entry in entries.flatten() {
            if entry.path().is_dir() {
                package_dirs.push(entry.path());
            }
        }
    }
    for package_dir in package_dirs {
        let build = package_dir.join("build.omg");
        let Ok(text) = fs::read_to_string(&build) else {
            continue;
        };
        if let Some(name) = package_name(&text) {
            packages.insert(name, package_dir);
        }
    }
    packages
}

fn package_name(build_text: &str) -> Option<String> {
    let (_, fields) = build_text.split_once("BuildProduct::Package")?;
    let fields = fields.trim_start().strip_prefix('{')?;
    let name = fields.trim_start().strip_prefix("name")?;
    let rest = name
        .trim_start()
        .strip_prefix(':')?
        .trim_start()
        .strip_prefix('"')?;
    let end = rest.find('"')?;
    Some(rest[..end].to_string())
}

fn imports_of(text: &str) -> Vec<(String, bool)> {
    let mut imports = Vec::new();
    for line in text.lines() {
        let line = line.trim();
        let Some(rest) = line.strip_prefix("use ") else {
            continue;
        };
        let (path, is_mount) = if let Some(path) = rest.strip_prefix("{omega}/language/") {
            (path, true)
        } else if let Some(alias) = rest
            .strip_prefix('{')
            .and_then(|path| path.split_once("}/"))
        {
            (alias.0, false)
        } else {
            continue;
        };
        let head: String = path
            .chars()
            .take_while(|character| character.is_ascii_alphanumeric() || *character == '_')
            .collect();
        imports.push((head, is_mount));
    }
    imports
}

fn owning_build_root(file: &Path, repo: &Path) -> Option<PathBuf> {
    file.parent()?
        .ancestors()
        .take_while(|dir| dir.starts_with(repo))
        .find_map(|dir| {
            let build = dir.join("build.omg");
            if build.is_file()
                && !fs::read_to_string(&build)
                    .map(|text| text.contains("BuildProduct::Workspace"))
                    .unwrap_or(false)
            {
                Some(dir.to_path_buf())
            } else {
                None
            }
        })
}

/// Read the two source constructors which identify bundled packages on disk.
fn dependency_dirs(root: &Path, packages: &BTreeMap<String, PathBuf>) -> Vec<PathBuf> {
    let Ok(text) = fs::read_to_string(root.join("build.omg")) else {
        return Vec::new();
    };
    let mut texts = vec![text.clone()];
    if let Some((_, fields)) = text.split_once("BuildProduct::InterpretedBuild")
        && let Some(entry) = fields
            .trim_start()
            .strip_prefix('{')
            .and_then(|fields| fields.trim_start().strip_prefix("entry"))
            .and_then(|value| value.trim_start().strip_prefix(':'))
            .and_then(|value| value.trim_start().strip_prefix('"'))
            .and_then(|value| value.split_once('"').map(|(value, _)| value))
        && let Ok(entry_text) = fs::read_to_string(root.join(entry))
    {
        texts.push(entry_text);
    }
    let mut dirs = Vec::new();
    for text in &texts {
        for (constructor, field) in [("Source::Path", "location"), ("Source::Bundled", "name")] {
            for source in text.split(constructor).skip(1) {
                let Some(value) = source
                    .trim_start()
                    .strip_prefix('{')
                    .and_then(|fields| fields.trim_start().strip_prefix(field))
                    .and_then(|value| value.trim_start().strip_prefix(':'))
                    .and_then(|value| value.trim_start().strip_prefix('"'))
                    .and_then(|value| value.split_once('"').map(|(value, _)| value))
                else {
                    continue;
                };
                if constructor == "Source::Path" {
                    dirs.push(root.join(value));
                } else if let Some(package_dir) = packages.get(value) {
                    dirs.push(package_dir.clone());
                }
            }
        }
    }
    dirs
}

fn is_under(dir: &Path, ancestor: &Path) -> bool {
    dir.canonicalize()
        .ok()
        .zip(ancestor.canonicalize().ok())
        .map(|(dir, ancestor)| dir.starts_with(ancestor))
        .unwrap_or_else(|| dir.starts_with(ancestor))
}

#[test]
fn library_imports_ride_declared_edges_not_the_mount() {
    let repo = repo_root();
    let packages = bundled_packages(&repo);
    assert_eq!(
        packages.get("system"),
        Some(&repo.join("source/library/system")),
        "the census must see the system package declaration"
    );

    assert_eq!(
        packages.get("allocation"),
        Some(&repo.join("source/library/allocation")),
        "the allocation package must be registered at its declared location"
    );

    let mut sources = Vec::new();
    for root in SCAN_ROOTS {
        collect_omega_files(&repo.join(root), &mut sources);
    }
    for owner in ["source-rust", "tools"] {
        let mut local_sources = Vec::new();
        collect_omega_files(&repo.join(owner), &mut local_sources);
        sources.extend(
            local_sources
                .into_iter()
                .filter(|file| file.ancestors().any(|dir| dir.ends_with("tests/fixtures"))),
        );
    }
    sources.sort();

    let mut mount_path_offenders = Vec::new();
    let mut missing_edge_offenders = Vec::new();
    let mut inventoried = 0usize;

    for source in &sources {
        let Ok(text) = fs::read_to_string(source) else {
            continue;
        };
        let fail_tier = source.ancestors().any(|dir| {
            dir.ends_with("fail")
                && dir
                    .ancestors()
                    .any(|parent| parent.ends_with("tests/fixtures"))
        });
        for (head, is_mount) in imports_of(&text) {
            if is_mount && MOUNTED_LIBRARIES.contains(&head.as_str()) {
                let self_dir = repo.join("source/library").join(&head);
                if !fail_tier && !is_under(source, &self_dir) {
                    mount_path_offenders.push(format!(
                        "{} imports `{{omega}}/language/{head}`",
                        source.display()
                    ));
                }
                continue;
            }
            let Some(package_dir) = packages.get(&head) else {
                continue;
            };
            if is_mount {
                if !fail_tier {
                    mount_path_offenders.push(format!(
                        "{} imports `{{omega}}/language/{head}`",
                        source.display()
                    ));
                }
                continue;
            }
            inventoried += 1;
            if is_under(source, package_dir) {
                continue;
            }
            if fail_tier {
                continue;
            }
            let Some(root) = owning_build_root(source, &repo) else {
                continue;
            };
            let reached = dependency_dirs(&root, &packages)
                .iter()
                .any(|dir| is_under(package_dir, dir) || is_under(dir, package_dir));
            if !reached {
                missing_edge_offenders.push(format!(
                    "{} imports `{head}` but {} declares no edge to {}",
                    source.display(),
                    root.display(),
                    package_dir.display()
                ));
            }
        }
    }

    assert!(
        mount_path_offenders.is_empty(),
        "standalone system/allocation mount imports retired; offending sources:\n{}",
        mount_path_offenders.join("\n")
    );
    assert!(inventoried > 0, "the census inventoried no alias imports");
    assert!(
        missing_edge_offenders.is_empty(),
        "alias imports without a declared dependency edge:\n{}",
        missing_edge_offenders.join("\n")
    );
}

#[test]
fn owning_build_root_does_not_escape_repo_root() {
    let unique = format!(
        "omega-library-import-census-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .expect("clock after epoch")
            .as_nanos()
    );
    let outer = std::env::temp_dir().join(unique);
    let nested_repo = outer.join(".agents/worktree/worker-x");
    let fixture = nested_repo.join("tests/fixtures/standalone/main.omg");
    fs::create_dir_all(fixture.parent().expect("fixture dir")).expect("create fixture dirs");
    fs::write(
        outer.join("build.omg"),
        "machine build(b: @mutable BuildPlan) { b.product = BuildProduct::Package { name: \"outer\" }; }\n",
    )
    .expect("write outer build.omg");
    fs::write(
        nested_repo.join("build.omg"),
        "machine build(b: @mutable BuildPlan) { b.product = BuildProduct::Workspace { name: \"omega\" }; }\n",
    )
    .expect("write nested workspace build.omg");
    fs::write(&fixture, "machine main() {}\n").expect("write fixture");

    let resolved = owning_build_root(&fixture, &nested_repo);
    let _ = fs::remove_dir_all(&outer);
    assert_eq!(resolved, None);
}
