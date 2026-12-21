/*
Support submodule of `boundary` that parses every `.omg` file under
`source/subsystems/` once via `omega_source::parse_text` to extract `use`
imports and statically resolvable `build.omg` dependency registrations.
*/
use super::{collect_files_with_ext, normalize_lexical, read_audited_source};
use std::path::Path;

pub(super) struct Module {
    pub file: String, // Repo-relative slash-separated path.
    pub imports: Vec<Import>,
    pub product: Option<String>, // `Some` only on `build.omg` manifests with one literal `BuildProduct::Package { name }`.
    pub paths: Vec<Dependency>,
}

pub(super) struct Import {
    pub line: usize,             // 1-based line number of the `use` statement.
    pub package: Option<String>, // `None` for local relative imports; `Some(name)` for `{name}/...`.
    pub alias: String,
    pub path: String,
}

#[derive(Clone, Copy)]
pub(super) enum Site {
    Line(usize),
    #[cfg(feature = "evaluated-boundary")]
    Executed(&'static str),
}

impl std::fmt::Display for Site {
    fn fmt(&self, output: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Line(line) => write!(output, "{line}"),
            #[cfg(feature = "evaluated-boundary")]
            Self::Executed(purpose) => write!(output, "executed {purpose} dependency"),
        }
    }
}

pub(super) struct Dependency {
    pub site: Site,
    pub directory: String,
}

pub(super) fn read(root: &Path, violations: &mut Vec<String>) -> Vec<Module> {
    read_tree(root, "source/subsystems", violations)
}

pub(super) fn read_tree(root: &Path, tree: &str, violations: &mut Vec<String>) -> Vec<Module> {
    let directory = root.join(tree);
    if !directory.is_dir() {
        return Vec::new();
    }
    let mut files = Vec::new();
    collect_files_with_ext(&directory, "omg", &mut files, violations);
    let mut modules = Vec::with_capacity(files.len());
    for path in files {
        let file = normalize_lexical(path.strip_prefix(root).unwrap_or(&path));
        let Some(source) = read_audited_source(&path, &file, violations) else {
            continue;
        };
        let parsed = match omega_source::parse_text(&source) {
            Ok(parsed) => parsed,
            Err(error) => {
                violations.push(format!(
                    "{file}: cannot audit invalid Omega syntax: {error:?}"
                ));
                continue;
            }
        };
        let newlines: Vec<_> = source
            .match_indices('\n')
            .map(|(offset, _)| offset)
            .collect();
        let line_at = |offset: usize| 1 + newlines.partition_point(|&newline| newline < offset);
        let imports = parsed
            .imports()
            .map(|import| Import {
                line: line_at(import.span.start),
                package: import.package.map(str::to_owned),
                alias: import.alias.to_owned(),
                path: import.path,
            })
            .collect();
        let mut module = Module {
            file,
            imports,
            product: None,
            paths: Vec::new(),
        };
        let manifest = path.ends_with("build.omg") || path.ends_with("product.omg");
        // Helpers outside the entry file can issue registrations, too. Only
        // an unconditional call in the actual entry grants a static edge.
        if manifest || source.contains("dependency") {
            let stream = &parsed.tokens;
            let tokens: Vec<_> = (0..stream.len())
                .filter(|&index| !stream.is_trivia(index))
                .map(|index| Token {
                    spelling: stream.spelling(index),
                    literal: stream
                        .literal_slice(index)
                        .and_then(|bytes| std::str::from_utf8(bytes).ok()),
                    offset: stream.span(index).start,
                })
                .collect();
            let calls = manifest.then(|| parsed.entry_call_spans("build"));
            module.registrations(
                &tokens,
                |offset| {
                    calls.as_ref().is_some_and(|calls| {
                        calls
                            .binary_search_by_key(&offset, |span| span.start)
                            .is_ok()
                    })
                },
                line_at,
                violations,
            );
        }
        modules.push(module);
    }
    modules.sort_unstable_by(|left, right| left.file.cmp(&right.file));
    modules
}

struct Token<'source> {
    spelling: &'source str,
    literal: Option<&'source str>, // Decoded UTF-8 string literal payload, if this token is a string literal.
    offset: usize,                 // Byte offset in the source file.
}

fn starts_with(tokens: &[Token<'_>], pattern: &[&str]) -> bool {
    tokens.len() >= pattern.len()
        && tokens
            .iter()
            .zip(pattern)
            .all(|(token, spelling)| token.spelling == *spelling)
}

fn record_value<'source>(tokens: &[Token<'source>], prefix: &[&str]) -> Option<&'source str> {
    if !starts_with(tokens, prefix) {
        return None;
    }
    let value = tokens.get(prefix.len())?.literal?;
    let rest = &tokens[prefix.len() + 1..];
    (!value.is_empty() && (starts_with(rest, &["}"]) || starts_with(rest, &[",", "}"])))
        .then_some(value)
}

// Resolve a unique `let <name> = ...;` binding before its point of use.
// Shadowed or repeated bindings return `None` so static resolution stays
// unambiguous without control-flow analysis; a description alone is not a
// registration until passed to `Build::dependency` or `|dependency|::add`.
fn binding<'tokens, 'source>(
    before: &'tokens [Token<'source>],
    name: &str,
) -> Option<&'tokens [Token<'source>]> {
    let mut declarations = before
        .iter()
        .enumerate()
        .filter(|(index, _)| starts_with(&before[*index..], &["let", name]));
    let (index, _) = declarations.next()?;
    if declarations.next().is_some() {
        return None;
    }
    let statement = &before[index + 2..];
    let end = statement.iter().position(|token| token.spelling == ";")?;
    let assignment = statement[..end]
        .iter()
        .position(|token| token.spelling == "=")?;
    Some(&statement[assignment + 1..end])
}

fn resolve_source<'alias>(
    parent: &Path,
    before: &[Token<'_>],
    argument: &[Token<'_>],
    mut dependency_modules: impl Iterator<Item = &'alias str>,
) -> Option<String> {
    let mut value = argument;
    if argument
        .get(1)
        .is_some_and(|token| matches!(token.spelling, "," | ")"))
    {
        value = binding(before, argument.first()?.spelling)?;
    }
    if dependency_modules
        .any(|alias| starts_with(value, &["|", alias, "|", "::", "from_source", "("]))
    {
        value = &value[6..];
    }
    if let Some(name) = record_value(value, &["Source", "::", "Bundled", "{", "name", ":"]) {
        return Some(format!("source/library/{name}"));
    }
    if !starts_with(value, &["Source", "::", "Path", "{", "location", ":"]) {
        return None;
    }
    let location = value.get(6)?;
    let rest = &value[7..];
    if !(starts_with(rest, &["}"]) || starts_with(rest, &[",", "}"])) {
        return None;
    }
    let path = match location.literal {
        Some(literal) => literal,
        None => {
            let [literal] = binding(before, location.spelling)? else {
                return None;
            };
            literal.literal?
        }
    };
    // Reject Windows separators, drive prefixes, absolute paths, and `..`
    // escapes above the repository root so static resolution stays lexical.
    if path.is_empty() || path.contains(['\\', ':']) || Path::new(path).is_absolute() {
        return None;
    }
    let mut directory = parent.to_owned();
    for component in path.split('/') {
        match component {
            "." | "" => (),
            ".." => {
                if !directory.pop() || directory.as_os_str().is_empty() {
                    return None;
                }
            }
            name => directory.push(name),
        }
    }
    Some(normalize_lexical(&directory))
}

impl Module {
    fn registrations(
        &mut self,
        tokens: &[Token<'_>],
        direct_call: impl Fn(usize) -> bool,
        line_at: impl Fn(usize) -> usize,
        violations: &mut Vec<String>,
    ) {
        let parent = Path::new(&self.file)
            .parent()
            .expect("subsystem build root");
        let manifest = self.file.starts_with("source/subsystems/")
            && Path::new(&self.file).ends_with("build.omg");
        let mut has_product = false;
        let dependency_modules = self
            .imports
            .iter()
            .filter(|import| {
                import.package.as_deref() == Some("omega") && import.path == "build/dependency.omg"
            })
            .map(|import| import.alias.as_str());
        for (index, token) in tokens.iter().enumerate() {
            let rest = &tokens[index..];
            if manifest && starts_with(rest, &["builder", ".", "product", "="]) {
                let name = record_value(
                    &rest[4..],
                    &["BuildProduct", "::", "Package", "{", "name", ":"],
                );
                self.product = if has_product {
                    None
                } else {
                    name.map(str::to_owned)
                };
                has_product = true;
                if self.product.is_none() {
                    violations.push(format!(
                        "{}:{}: expected one literal Build package name",
                        self.file,
                        line_at(token.offset)
                    ));
                }
            }
            let target = if starts_with(rest, &["Build", "::", "dependency"]) {
                2
            } else if dependency_modules
                .clone()
                .any(|alias| starts_with(rest, &["|", alias, "|", "::", "add"]))
            {
                4
            } else {
                continue;
            };
            let line = line_at(token.offset);
            let call = &rest[target + 1..];
            if direct_call(token.offset)
                && starts_with(call, &["(", "builder", ","])
                && let Some(directory) = resolve_source(
                    parent,
                    &tokens[..index],
                    &call[3..],
                    dependency_modules.clone(),
                )
            {
                self.paths.push(Dependency {
                    site: Site::Line(line),
                    directory,
                });
            } else {
                violations.push(format!("{}:{line}: cannot resolve Build dependency; expected a local or bundled source with a known location", self.file));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::super::{build_fixture, source_violations};
    use std::fs;
    use std::path::PathBuf;

    struct Project(PathBuf);

    impl Project {
        fn new(name: &str) -> Self {
            let root = std::env::temp_dir()
                .join(format!("omega-package-audit-{}-{name}", std::process::id()));
            if root.exists() {
                fs::remove_dir_all(&root).unwrap();
            }
            Self(root)
        }

        fn write(&self, path: &str, text: &str) {
            let path = self.0.join("source/subsystems").join(path);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, text).unwrap();
        }

        fn package(&self, directory: &str, name: &str, paths: &[&str]) {
            self.write(
                &format!("{directory}/build.omg"),
                &build_fixture(name, paths),
            );
        }

        fn findings(&self) -> Vec<String> {
            source_violations(&self.0)
        }

        fn clean(&self) {
            let findings = self.findings();
            assert!(findings.is_empty(), "{findings:?}");
        }
    }

    impl Drop for Project {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    #[test]
    fn application_cannot_register_storage_or_import_an_inline_stage() {
        let project = Project::new("application");
        project.package("compiler/source-to-psi", "compiler_source_to_psi", &[]);
        project.package(
            "compiler/source-to-psi/representations/syntax-trees",
            "syntax_trees_text",
            &[],
        );
        let application = "../application/commands/rewrite";
        project.write(
            &format!("{application}/product.omg"),
            &build_fixture(
                "example",
                &["../../../subsystems/compiler/source-to-psi/representations/syntax-trees"],
            ),
        );
        project.write(
            &format!("{application}/example.omg"),
            "use {compiler_source_to_psi}/pipeline/00_ingest/01_tokens-to-syntax-trees/parser.omg;\nuse {syntax_trees_text}/storage/owner.omg;",
        );
        let findings = project.findings();
        for expected in ["product.omg:", "example.omg:1:", "example.omg:2:"] {
            assert!(
                findings
                    .iter()
                    .any(|message| message.contains(expected)
                        && message.contains("private compiler")),
                "{findings:?}"
            );
        }
    }

    #[test]
    fn parser_finds_continued_and_adjacent_imports_but_ignores_literals_and_comments() {
        let project = Project::new("parsed");
        project.package("compiler/facade", "compiler_facade", &[]);
        project.write(
            "compiler/facade/example.omg",
            r#"// use {omega_interpreter}/hidden.omg;
machine example() { let text: @[u8] = "use {compiler_psi}/psi.omg;"; }"#,
        );
        project.clean();
        project.write(
            "compiler/facade/example.omg",
            "use\n {compiler_psi}/psi.omg; use {omega_interpreter}/hidden.omg;",
        );
        let findings = project.findings();
        assert!(
            findings
                .iter()
                .any(|error| error.contains("example.omg:2: forbidden import")
                    && error.contains("compiler_psi")),
            "{findings:?}"
        );
        assert!(
            findings
                .iter()
                .any(|error| error.contains("example.omg:2: forbidden import")
                    && error.contains("omega_interpreter")),
            "{findings:?}"
        );
        project.write("compiler/facade/example.omg", "use {missing}/;");
        assert!(
            project
                .findings()
                .iter()
                .any(|error| error.contains("invalid Omega syntax"))
        );
    }

    #[test]
    fn build_resolves_bindings_and_requires_a_real_registration() {
        let project = Project::new("bindings");
        project.package("compiler/build/model", "compiler_build_model", &[]);
        project.write("compiler/build/model/model.omg", "");
        project.write(
            "compiler/build/client.omg",
            "use {compiler_build_model}/model.omg;",
        );
        let manifest = r#"use {omega}/build/dependency.omg as deps;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package {
        // builder.product = BuildProduct::Package { name: "ignored" };
        name: "compiler_build"
    };
    let location_text: @[u8] = "./model";
    let description: DependencyDescription = |deps|::from_source(Source::Path { location:
         location_text });
    _ = |deps|::add(builder, description);
}"#;
        project.write("compiler/build/build.omg", manifest);
        project.clean();
        project.write(
            "compiler/build/build.omg",
            &manifest.replace("_ = |deps|::add(builder, description);", ""),
        );
        let findings = project.findings();
        assert!(
            findings
                .iter()
                .any(|error| error.contains("no unique direct registration")),
            "{findings:?}"
        );
        project.write(
            "compiler/build/build.omg",
            &manifest.replace("\"./model\"", "select_package()"),
        );
        assert!(
            project
                .findings()
                .iter()
                .any(|error| error.contains("cannot resolve Build dependency"))
        );
        project.write(
            "compiler/build/build.omg",
            &manifest.replace("\"compiler_build\"", "select_package()"),
        );
        assert!(
            project
                .findings()
                .iter()
                .any(|error| error.contains("literal Build package name"))
        );
        project.write("compiler/build/build.omg",&manifest.replace("let location_text",r#"builder.product = BuildProduct::Package { name: "duplicate" }; let location_text"#));
        assert!(
            project
                .findings()
                .iter()
                .any(|error| error.contains("literal Build package name"))
        );
    }

    #[test]
    fn nested_source_only_overlaps_when_both_roots_are_active() {
        let project = Project::new("nested");
        project.package("compiler/build", "compiler_build", &[]);
        project.package("compiler/build/model", "compiler_build_model", &[]);
        project.write("compiler/build/model/model.omg", "");
        project.write("compiler/build/client.omg", "use model/model.omg;");
        project.clean();
        project.package("compiler/build", "compiler_build", &["model"]);
        let findings = project.findings();
        assert!(
            findings
                .iter()
                .any(|error| error.contains("crosses active nested package root")),
            "{findings:?}"
        );
        project.write(
            "compiler/build/client.omg",
            "use {compiler_build_model}/model.omg;",
        );
        project.clean();
        project.package("compiler/build/other", "compiler_build_model", &[]);
        project.package("compiler/build", "compiler_build", &["model", "other"]);
        assert!(
            project
                .findings()
                .iter()
                .any(|error| error.contains("ambiguous direct dependency"))
        );
    }

    #[test]
    fn sibling_branches_can_activate_both_package_roots() {
        let project = Project::new("sibling");
        project.package("compiler/build", "compiler_build", &["reader", "registry"]);
        project.package("compiler/build/reader", "reader", &["../model"]);
        project.package("compiler/build/model", "compiler_build_model", &[]);
        project.package("compiler/build/model/records", "model_records", &[]);
        project.package("compiler/build/registry", "registry", &[]);
        project.write("compiler/build/model/records/data.omg", "");
        project.write(
            "compiler/build/reader/read.omg",
            "use {compiler_build_model}/records/data.omg as records;",
        );
        project.clean();
        project.package("compiler/build/registry", "registry", &["../model/records"]);
        let findings = project.findings();
        assert!(
            findings
                .iter()
                .any(|error| error.contains("crosses active nested package root")
                    && error.contains("in `source/subsystems/compiler/build`")),
            "{findings:?}"
        );
        project.package("compiler/build/reader", "reader", &["../model/records"]);
        project.write(
            "compiler/build/reader/read.omg",
            "use {model_records}/data.omg as records;",
        );
        project.clean();
    }

    #[test]
    fn helpers_outside_build_cannot_hide_dependency_registrations() {
        let project = Project::new("separate-helper");
        project.package("interpreter", "omega_interpreter", &[]);
        project.write(
            "interpreter/other.omg",
            r#"use {omega}/build/dependency.omg as deps;
            machine build(builder: @mutable BuildPlan) {
                _ = |deps|::add(builder, |deps|::from_source(Source::Path { location: "child" }));
                _ = Build::dependency(builder, unknown);
            }"#,
        );
        let findings = project.findings();
        assert_eq!(
            findings
                .iter()
                .filter(|row| row.contains("other.omg")
                    && row.contains("cannot resolve Build dependency"))
                .count(),
            2,
            "{findings:?}"
        );
    }

    #[test]
    fn rejects_a_registration_in_an_uninvoked_helper() {
        let project = Project::new("helper-registration");
        project.package("compiler/build/model", "compiler_build_model", &[]);
        let mut source = build_fixture("compiler_build", &[]);
        source.push_str(
            r#"
machine helper(builder: @mutable BuildPlan) {
    _ = Build::dependency(builder, Source::Path { location: "model" });
}"#,
        );
        project.write("compiler/build/build.omg", &source);
        let findings = project.findings();
        assert!(
            findings
                .iter()
                .any(|error| error.contains("cannot resolve Build dependency")),
            "{findings:?}"
        );
    }

    #[test]
    fn psi_root_registration_does_not_grant_its_children_access_to_siblings() {
        let project = Project::new("psi-envelope");
        project.package(
            "compiler/psi",
            "compiler_psi",
            &["types/helper", "types/neighbor"],
        );
        project.package("compiler/psi/types/helper", "helper", &[]);
        project.package("compiler/psi/types/neighbor", "neighbor", &[]);
        project.write("compiler/psi/types/helper/values.omg", "");
        let import = "use {helper}/values.omg;";
        project.write("compiler/psi/envelope.omg", import);
        project.clean();
        project.write("compiler/psi/types/neighbor/user.omg", import);
        let findings = project.findings();
        assert!(
            findings
                .iter()
                .any(|error| error.contains("neighbor/user.omg:1: no unique direct registration")),
            "{findings:?}"
        );
    }

    #[test]
    fn subsystem_roots_can_assemble_their_own_children_only() {
        let project = Project::new("subsystem-roots");
        for (directory, name, child_dir, child) in [
            (
                "interpreter",
                "omega_interpreter",
                "instructions/helpers",
                "interpreter_helpers",
            ),
            (
                "package-manager",
                "omega_package_manager",
                "dependencies/helpers",
                "package_helpers",
            ),
        ] {
            project.package(directory, name, &[child_dir]);
            project.package(&format!("{directory}/{child_dir}"), child, &[]);
            project.write(&format!("{directory}/{child_dir}/values.omg"), "");
            project.write(
                &format!("{directory}/entry.omg"),
                &format!("use {{{child}}}/values.omg;"),
            );
        }
        project.clean();
        project.package(
            "package-manager",
            "omega_package_manager",
            &[
                "dependencies/helpers",
                "../interpreter/instructions/helpers",
            ],
        );
        assert!(project.findings().iter().any(|error| {
            error.contains("forbidden build.omg path dependency")
                && error.contains("interpreter/instructions/helpers")
        }));
    }

    #[test]
    fn source_entry_composes_analysis_without_granting_sibling_access() {
        let project = Project::new("source-composition");
        project.package("source", "omega_source", &["analysis", "lexer-literals"]);
        project.package("source/analysis", "source_analysis", &[]);
        project.package("source/lexer-literals", "source_lexer_literals", &[]);
        project.write("source/analysis/model.omg", "");
        let import = "use {source_analysis}/model.omg;";
        project.write("source/source.omg", import);
        project.clean();

        project.package(
            "source/lexer-literals",
            "source_lexer_literals",
            &["../analysis"],
        );
        project.write("source/lexer-literals/use_analysis.omg", import);
        let findings = project.findings();
        for expected in [
            "lexer-literals/build.omg:1: forbidden build.omg path dependency",
            "use_analysis.omg:1: forbidden import",
        ] {
            assert!(
                findings.iter().any(|finding| finding.contains(expected)),
                "{findings:?}"
            );
        }
    }

    #[test]
    fn interpreter_reads_artifacts_only_at_its_execution_entry() {
        let project = Project::new("reader");
        project.package("compiler/psi/artifact/codec", "psi_artifact_codec", &[]);
        project.write("compiler/psi/artifact/codec/module_inspection.omg", "");
        project.package(
            "interpreter",
            "omega_interpreter",
            &["../compiler/psi/artifact/codec"],
        );
        project.write(
            "interpreter/engine.omg",
            "use {psi_artifact_codec}/module_inspection.omg;",
        );
        project.clean();
        project.package(
            "interpreter/worker",
            "worker",
            &["../../compiler/psi/artifact/codec"],
        );
        project.write(
            "interpreter/worker/work.omg",
            "use {psi_artifact_codec}/module_inspection.omg;",
        );
        let findings = project.findings();
        assert!(
            findings
                .iter()
                .any(|error| error.contains("worker/work.omg:1: forbidden import")),
            "{findings:?}"
        );
        project.package("interpreter/worker", "wire", &[]);
        assert!(
            project
                .findings()
                .iter()
                .any(|error| error.contains("is owned by"))
        );
    }

    #[test]
    fn missing_sources_and_wrong_package_relative_paths_cannot_pass() {
        let project = Project::new("resolution");
        assert!(
            project
                .findings()
                .iter()
                .any(|finding| finding.contains("no auditable Omega packages"))
        );
        project.package("compiler/build", "compiler_build", &[]);
        project.package("compiler/build/planning", "build_planning", &[]);
        project.write("compiler/build/inputs.omg", "");
        project.write("compiler/build/planning/plan.omg", "use inputs.omg;");
        let findings = project.findings();
        assert!(
            findings.iter().any(|finding| finding.contains(
                "unresolved import `source/subsystems/compiler/build/planning/inputs.omg`"
            )),
            "{findings:?}"
        );
        project.write("compiler/build/planning/inputs.omg", "");
        project.clean();
    }

    #[test]
    fn package_manager_cannot_reach_the_interpreter_through_a_helper() {
        let project = Project::new("manager-chain");
        project.package("package-manager", "omega_package_manager", &["adapter"]);
        project.package("package-manager/adapter", "adapter", &["../../interpreter"]);
        project.package("interpreter", "omega_interpreter", &[]);
        let findings = project.findings();
        assert!(findings.iter().any(|finding| finding.contains(
            "forbidden dependency chain: source/subsystems/package-manager -> source/subsystems/package-manager/adapter -> source/subsystems/interpreter"
        )), "{findings:?}");
    }

    #[test]
    fn reports_indirect_dependencies_cycles_and_missing_owners() {
        let project = Project::new("paths");
        project.package("compiler/build", "compiler_build", &["../source-to-psi"]);
        project.package("compiler/source-to-psi", "compiler_source_to_psi", &[]);
        project.package("compiler/psi", "compiler_psi", &["../build"]);
        project.package("unclassified", "unclassified", &[]);
        project.write("compiler/facade/unowned.omg", "");
        let findings = project.findings();
        for expected in [
            "forbidden dependency chain: source/subsystems/compiler/psi -> source/subsystems/compiler/build -> source/subsystems/compiler/source-to-psi",
            "no subsystem ownership rule",
            "no enclosing build.omg",
            "compiler/build/build.omg:1: forbidden build.omg path dependency",
        ] {
            assert!(
                findings.iter().any(|error| error.contains(expected)),
                "{expected}: {findings:?}"
            );
        }
        project.package(
            "compiler/source-to-psi",
            "compiler_source_to_psi",
            &["../psi"],
        );
        assert!(
            project
                .findings()
                .iter()
                .any(|error| error.contains("dependency cycle"))
        );
        project.package("compiler/build", "compiler_build", &["absent"]);
        assert!(
            project
                .findings()
                .iter()
                .any(|error| error.contains("unresolved Build package path"))
        );
    }
}
