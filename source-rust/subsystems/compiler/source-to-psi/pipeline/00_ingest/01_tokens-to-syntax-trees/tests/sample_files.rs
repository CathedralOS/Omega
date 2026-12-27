// Integration tests that parse the full `source/` corpus and dungeon sample project and verify that sample and fixture build directories stay git-ignored.

use std::fs;
use std::path::{Path, PathBuf};

use crate::frontend_fixture::Lexer;
use crate::frontend_fixture::parse_syntax_trees;

#[test]
fn parses_dungeon_sample_project() {
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .find(|directory| directory.join("rust-toolchain.toml").is_file())
        .expect("parser tests need the Omega repository root");
    let sample_root = repo_root.join("samples/programs/games/dungeon_crawler_cli");
    let mut omega_files = Vec::new();

    collect_omega_files(&sample_root, &mut omega_files);
    omega_files.sort();

    assert!(
        !omega_files.is_empty(),
        "expected at least one Omega source file under {}",
        sample_root.display()
    );

    for path in omega_files {
        let source = fs::read_to_string(&path)
            .unwrap_or_else(|error| panic!("failed to read {}: {error}", path.display()));
        let tokens = Lexer::new(&source)
            .tokenize()
            .unwrap_or_else(|error| panic!("failed to tokenize {}: {error:?}", path.display()));

        parse_syntax_trees(&tokens)
            .unwrap_or_else(|error| panic!("failed to parse {}: {error:?}", path.display()));
    }
}

#[test]
fn parses_entire_source_corpus() {
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .find(|directory| directory.join("rust-toolchain.toml").is_file())
        .expect("parser tests need the Omega repository root");
    let source_root = repo_root.join("source");
    let mut omega_files = Vec::new();
    collect_omega_files(&source_root, &mut omega_files);
    omega_files.sort();
    assert!(
        omega_files.len() > 100,
        "expected full source/ corpus, found {} files",
        omega_files.len()
    );

    let mut scratch = tokens::TokenScratch::default();
    for path in omega_files {
        let source = fs::read_to_string(&path)
            .unwrap_or_else(|error| panic!("failed to read {}: {error}", path.display()));
        let tokens = lexing::lex_unit_reusing(&source, &mut scratch)
            .unwrap_or_else(|error| panic!("failed to tokenize {}: {error:?}", path.display()));
        let mut syntax = syntax_trees::SyntaxTrees::new(source_text::SourceId::default());
        parsing::parse_into(&mut syntax, source_text::SourceId::default(), &tokens)
            .unwrap_or_else(|error| panic!("failed to parse {}: {error:?}", path.display()));
        tokens.recycle(&mut scratch);
    }
}

#[test]
fn sample_projects_ignore_local_build_output() {
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .find(|directory| directory.join("rust-toolchain.toml").is_file())
        .expect("parser tests need the Omega repository root");
    let sample_root = repo_root.join("samples");
    let mut sample_projects = Vec::new();

    collect_project_roots(
        &sample_root,
        &mut sample_projects,
        &submodule_roots(repo_root),
    );
    sample_projects.sort();

    assert!(
        !sample_projects.is_empty(),
        "expected at least one sample project under {}",
        sample_root.display()
    );

    // The repository root ignores every sample's build output with one
    // `/samples/**/build/` rule; a project may also ignore its own `/build/`.
    // Either keeps generated output out of git, so a project needs its own
    // file only when the root rule is absent.
    let root_gitignore = fs::read_to_string(repo_root.join(".gitignore"))
        .unwrap_or_else(|error| panic!("failed to read the root .gitignore: {error}"));
    let root_ignores_sample_builds = root_gitignore
        .lines()
        .any(|line| line.trim() == "/samples/**/build/");

    for project_root in sample_projects {
        if root_ignores_sample_builds {
            continue;
        }
        let gitignore_path = project_root.join(".gitignore");
        let gitignore = fs::read_to_string(&gitignore_path).unwrap_or_default();

        assert!(
            gitignore.lines().any(|line| line.trim() == "/build/"),
            "sample project {} should ignore its local build directory, \
             or the root .gitignore should ignore `/samples/**/build/`",
            project_root.display()
        );
    }
}

#[test]
fn canaries_ignore_local_build_output() {
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .find(|directory| directory.join("rust-toolchain.toml").is_file())
        .expect("parser tests need the Omega repository root");
    let ignored = |path: &str| {
        std::process::Command::new("git")
            .args(["check-ignore", "--quiet", "--no-index", "--", path])
            .current_dir(repo_root)
            .status()
            .expect("query fixture output ignore rules")
            .code()
    };
    for root in [
        "tests/fixtures",
        "source-rust/subsystems/compiler/tests/fixtures",
    ] {
        assert_eq!(
            ignored(&format!("{root}/build/pass/example/main.omg")),
            Some(1)
        );
        assert_eq!(
            ignored(&format!("{root}/build/pass/example/build/output")),
            Some(0)
        );
    }
}

fn collect_omega_files(path: &Path, files: &mut Vec<PathBuf>) {
    let entries = fs::read_dir(path)
        .unwrap_or_else(|error| panic!("failed to read directory {}: {error}", path.display()));

    for entry in entries {
        let entry = entry.unwrap_or_else(|error| panic!("failed to read directory entry: {error}"));
        let path = entry.path();

        if path.is_dir() {
            if path
                .file_name()
                .is_some_and(|file_name| file_name == "build")
            {
                continue;
            }
            collect_omega_files(&path, files);
        } else if path.extension().is_some_and(|extension| extension == "omg") {
            files.push(path);
        }
    }
}

/// Paths `.gitmodules` declares, relative to the repository root.
///
/// A submodule is a separate repository vendored under `samples/`. Its files
/// are not this repository's to hold to this repository's conventions, and it
/// need not even be checked out, so a scan that descends into one either
/// enforces a rule against someone else's tree or fails on an absent
/// directory.
fn submodule_roots(repo_root: &Path) -> Vec<PathBuf> {
    let Ok(text) = fs::read_to_string(repo_root.join(".gitmodules")) else {
        return Vec::new();
    };
    text.lines()
        .filter_map(|line| line.trim().strip_prefix("path = "))
        .map(|path| repo_root.join(path.trim()))
        .collect()
}

fn collect_project_roots(path: &Path, projects: &mut Vec<PathBuf>, skip: &[PathBuf]) {
    let entries = fs::read_dir(path)
        .unwrap_or_else(|error| panic!("failed to read directory {}: {error}", path.display()));

    for entry in entries {
        let entry = entry.unwrap_or_else(|error| panic!("failed to read directory entry: {error}"));
        let path = entry.path();

        if path.is_dir() {
            if skip.contains(&path) {
                continue;
            }
            if path.join("main.omg").is_file() {
                projects.push(path);
            } else {
                collect_project_roots(&path, projects, skip);
            }
        }
    }
}

use source_lexer as lexing;
use source_parser as parsing;

#[path = "../../../../../../../../tests/support/frontend_operations.rs"]
mod frontend_fixture;

// Include build roots, bootstrap inputs and negative fixtures. Some fixtures
// deliberately fail to lex or parse. A dispatch error in one of those files
// would mask the diagnostic the fixture was written to exercise.
#[test]
fn tracked_programs_use_local_matches_and_terminal_transitions() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .find(|directory| directory.join("rust-toolchain.toml").is_file())
        .expect("parser tests need the Omega repository root");
    let tracked = std::process::Command::new("git")
        .args(["ls-files", "-z", "--", "*.omg"])
        .current_dir(root)
        .output()
        .expect("enumerate tracked Omega sources");
    assert!(tracked.status.success() && !tracked.stdout.is_empty());
    let mut scratch = tokens::TokenScratch::default();
    let mut failures = Vec::new();
    let source_id = source_text::SourceId::default();
    for path in std::str::from_utf8(&tracked.stdout)
        .unwrap()
        .split_terminator('\0')
    {
        let source = fs::read_to_string(root.join(path))
            .unwrap_or_else(|error| panic!("failed to read {path}: {error}"));
        let Ok(tokens) = lexing::lex_unit_reusing(&source, &mut scratch) else {
            continue;
        };
        let mut syntax = syntax_trees::SyntaxTrees::new(source_id);
        if let Err(error) = parsing::parse_into(&mut syntax, source_id, &tokens)
            && (error.message.starts_with("[transition-")
                || error.message.starts_with("[terminal-match]")
                || error.message.starts_with("[nonterminal-transition]"))
        {
            failures.push(format!(
                "{path}:{} {}",
                error.source_span.span.start, error.message
            ));
        }
        tokens.recycle(&mut scratch);
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}
