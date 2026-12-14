//! Resolve Omega dependencies using the nearest build file. A package name
//! alone cannot distinguish a stage's own helper from another stage's package.
use super::{normalize_lexical, parse_build_path_location, read_audited_source, source_pipeline};
use std::path::{Path, PathBuf};

struct Package {
    directory: String,
    name: Option<String>,
    dependencies: Vec<String>,
}

pub(super) struct Packages(Vec<Package>);

impl Packages {
    pub(super) fn collect(root: &Path, files: &[PathBuf], violations: &mut Vec<String>) -> Self {
        let mut packages = Vec::new();
        for file in files.iter().filter(|file| file.ends_with("build.omg")) {
            let relative = normalize_lexical(file.strip_prefix(root).unwrap_or(file));
            let Some(source) = read_audited_source(file, &relative, violations) else {
                continue;
            };
            let parent = Path::new(&relative)
                .parent()
                .expect("subsystem build directory");
            let dependencies = source
                .lines()
                .filter_map(parse_build_path_location)
                .map(|location| normalize_lexical(&parent.join(location)))
                .collect();
            packages.push(Package {
                directory: normalize_lexical(parent),
                name: package_name(&source),
                dependencies,
            });
        }
        packages.sort_unstable_by(|left, right| left.directory.cmp(&right.directory));
        Self(packages)
    }

    fn at(&self, directory: &str) -> Option<&Package> {
        let index = self
            .0
            .binary_search_by(|package| package.directory.as_str().cmp(directory))
            .ok()?;
        self.0.get(index)
    }

    pub(super) fn name(&self, directory: &str) -> Option<&str> {
        self.at(directory)?.name.as_deref()
    }

    /// Only a direct, unambiguous dependency can grant a local import.
    /// Never inherit the registrations of a containing package.
    pub(super) fn permits_import(&self, file: &str, name: &str) -> bool {
        let Some(owner) = Path::new(file)
            .ancestors()
            .skip(1)
            .find_map(|parent| self.at(parent.to_str()?))
        else {
            return false;
        };
        let mut matches = owner
            .dependencies
            .iter()
            .filter(|dependency| self.name(dependency) == Some(name));
        let Some(dependency) = matches.next() else {
            return false;
        };
        matches.next().is_none() && permits_dependency(file, dependency)
    }
}

// The audit recognizes the literal product declaration used by the shipped
// packages. An absent or computed name grants no additional permission.
fn package_name(source: &str) -> Option<String> {
    // The formatter wraps long names inside the package record. Keep line
    // boundaries for recognizing assignments and strip comments per line.
    let mut code = String::new();
    for line in source.lines() {
        code.push('\n');
        code.push_str(
            line.split_once("//")
                .map_or(line, |(before, _)| before)
                .trim(),
        );
    }
    let mut assignments = code.split("\nbuilder.product").skip(1);
    let assignment = assignments.next()?;
    if assignments.next().is_some() {
        return None;
    }
    let fields = assignment
        .trim_start()
        .strip_prefix('=')?
        .trim_start()
        .strip_prefix("BuildProduct::Package")?
        .trim_start()
        .strip_prefix('{')?;
    let (name, tail) = fields
        .trim_start()
        .strip_prefix("name:")?
        .trim_start()
        .strip_prefix('"')?
        .split_once('"')?;
    let tail = tail.trim_start();
    tail.strip_prefix(',')
        .unwrap_or(tail)
        .trim_start()
        .strip_prefix('}')?
        .trim_start()
        .strip_prefix(';')?;
    (!name.is_empty()).then(|| name.to_owned())
}

pub(super) fn permits_dependency(file: &str, dependency: &str) -> bool {
    source_pipeline::local_dependency(file, dependency)
        || SHARED_INPUTS
            .iter()
            .any(|&(consumer, provider)| dependency == provider && super::under(file, &[consumer]))
}

// Cross-owner data inputs are explicit. In particular, the build model and
// artifact store are leaf packages, not the Build driver or its evaluators.
const SHARED_INPUTS: &[(&str, &str)] = &[
    (
        "source/subsystems/compiler/psi/artifact/wire",
        "source/subsystems/compiler/psi/semantics/control-graph",
    ),
    (
        "source/subsystems/compiler/source-to-psi/driver/parse_source_batch",
        "source/subsystems/compiler/build/inputs/core-artifact-store",
    ),
    (
        "source/subsystems/compiler/source-to-psi/representations/evaluation-receipts",
        "source/subsystems/compiler/build/model",
    ),
    (
        "source/subsystems/package-manager/bundled-build-store",
        "source/subsystems/compiler/build/inputs/build-declarations-and-library",
    ),
    (
        "source/subsystems/package-manager/bundled-build-store",
        "source/subsystems/package-manager/source-acquisition-local",
    ),
    (
        "source/subsystems/interpreter/host/native-sponsor",
        "source/subsystems/interpreter/host/native-worker",
    ),
    (
        "source/subsystems/source",
        "source/subsystems/source/lexer-literals",
    ),
    (
        "source/subsystems/compiler/source-to-psi/pipeline/00_ingest/00_source-files-to-tokens",
        "source/subsystems/source/lexer-literals",
    ),
    (
        "source/subsystems/compiler/source-to-psi/source-syntax",
        "source/subsystems/source/lexer-literals",
    ),
];

#[cfg(test)]
mod tests {
    use super::package_name;

    #[test]
    fn reads_one_literal_product_even_when_the_formatter_wraps_its_name() {
        let wrapped = r#"builder.product = BuildProduct::Package {
            // builder.product = BuildProduct::Package { name: "ignored" };
            name: "helper"
        };"#;
        assert_eq!(package_name(wrapped).as_deref(), Some("helper"));
        assert_eq!(package_name(&format!("{wrapped}\n{wrapped}")), None);
        assert_eq!(
            package_name(&wrapped.replace("\"helper\"", "\"helper\" + suffix")),
            None
        );
    }
}
