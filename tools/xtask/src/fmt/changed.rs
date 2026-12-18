// Support module for `fmt`: restricts `--check --base <rev>` to Rust hunks
// introduced since the merge base (plus untracked `.rs` files) and checks edited
// or untracked `source/**/*.omg` files.
use super::{Invocation, Metadata};
use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};

fn git(root: &Path, args: &[&str]) -> Result<String, String> {
    let output = Command::new("git")
        .current_dir(root)
        .args(args)
        .output()
        .map_err(|error| format!("cannot run git: {error}"))?;
    if !output.status.success() {
        return Err(String::from_utf8_lossy(&output.stderr).trim().to_owned());
    }
    String::from_utf8(output.stdout).map_err(|error| format!("cannot read Git output: {error}"))
}

fn changed_ranges(diff: &str) -> Result<Vec<[usize; 2]>, String> {
    diff.lines()
        .filter(|line| line.starts_with("@@ "))
        .map(|line| {
            let added = line
                .split_ascii_whitespace()
                .nth(2)
                .and_then(|part| part.strip_prefix('+'))
                .ok_or_else(|| format!("invalid Git hunk header: {line}"))?;
            let (start, count) = added.split_once(',').unwrap_or((added, "1"));
            let start = start
                .parse::<usize>()
                .map_err(|_| format!("invalid Git line number: {line}"))?;
            let count = count
                .parse::<usize>()
                .map_err(|_| format!("invalid Git line count: {line}"))?;
            // A deletion can leave two previously separated lines next to one another.
            Ok(if count == 0 {
                [start.max(1), start + 1]
            } else {
                [start, start + count - 1]
            })
        })
        .collect()
}

/// Format the entire file, then intersect formatting hunks with the edited
/// lines. Put the original on the right so both diffs use its line numbers.
pub(super) fn report(output: &[u8], path: &Path, ranges: &[[usize; 2]]) -> Result<bool, String> {
    let original = std::fs::read(path).map_err(|error| error.to_string())?;
    if original == output {
        return Ok(true);
    }
    let mut child = Command::new("git")
        .args([
            "diff",
            "--no-index",
            "--no-ext-diff",
            "--no-textconv",
            "--color=never",
            "--ignore-cr-at-eol",
            "--unified=0",
            "--inter-hunk-context=0",
            "--",
            "-",
        ])
        .arg(path)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|error| error.to_string())?;
    let written = child.stdin.take().unwrap().write_all(output);
    let diff = child
        .wait_with_output()
        .map_err(|error| error.to_string())?;
    written.map_err(|error| error.to_string())?;
    match diff.status.code() {
        Some(0) => return Ok(true),
        Some(1) => {}
        _ => return Err(String::from_utf8_lossy(&diff.stderr).into_owned()),
    }
    let text = String::from_utf8_lossy(&diff.stdout);
    let hunks = changed_ranges(&text)?;
    if hunks.is_empty() {
        return Err(format!(
            "cannot locate formatting differences in {}",
            path.display()
        ));
    }
    let mut clean = true;
    let mut show = false;
    let mut hunks = hunks.into_iter();
    for line in text.lines() {
        if line.starts_with("@@ ") {
            let [first, last] = hunks.next().unwrap();
            show = ranges
                .iter()
                .any(|[start, end]| *start <= last && first <= *end);
            if show {
                clean = false;
                eprintln!(
                    "Diff in {}:{first} (- original, + formatted)",
                    path.display()
                );
            }
        } else if show {
            if let Some(original) = line.strip_prefix('+') {
                eprintln!("-{original}");
            }
            if let Some(formatted) = line.strip_prefix('-') {
                eprintln!("+{formatted}");
            }
        }
    }
    Ok(clean)
}

pub(super) fn invocations(
    metadata: &Metadata,
    base: &str,
    passthrough: &[String],
) -> Result<Vec<Invocation>, String> {
    let root = Path::new(&metadata.workspace_root);
    let commit = git(
        root,
        &[
            "rev-parse",
            "--verify",
            "--end-of-options",
            &format!("{base}^{{commit}}"),
        ],
    )?;
    let ancestor = git(root, &["merge-base", commit.trim(), "HEAD"])?;
    let ancestor = ancestor.trim();
    let tracked = git(
        root,
        &[
            "diff",
            "--name-only",
            "-z",
            "--diff-filter=ACMT",
            "--no-renames",
            ancestor,
            "--",
            "*.rs",
        ],
    )?;
    let untracked = git(
        root,
        &[
            "ls-files",
            "--others",
            "--exclude-standard",
            "-z",
            "--",
            "*.rs",
        ],
    )?;
    let mut paths = BTreeMap::new();
    paths.extend(tracked.split_terminator('\0').map(|path| (path, true)));
    paths.extend(untracked.split_terminator('\0').map(|path| (path, false)));
    let mut invocations = Vec::new();
    for (relative, tracked) in paths {
        let path = root.join(relative);
        let package = metadata
            .packages
            .iter()
            .filter(|package| {
                metadata.workspace_members.contains(&package.id)
                    && Path::new(&package.manifest_path)
                        .parent()
                        .is_some_and(|dir| path.starts_with(dir))
            })
            .max_by_key(|package| package.manifest_path.len());
        let Some(package) = package else { continue };
        if !std::fs::symlink_metadata(&path)
            .map_err(|error| format!("{relative}: {error}"))?
            .is_file()
        {
            continue;
        }
        let ranges = if tracked {
            let diff = git(
                root,
                &[
                    "--literal-pathspecs",
                    "diff",
                    "--no-ext-diff",
                    "--no-textconv",
                    "--no-renames",
                    "--color=never",
                    "--unified=0",
                    "--inter-hunk-context=0",
                    ancestor,
                    "--",
                    relative,
                ],
            )?;
            changed_ranges(&diff)?
        } else {
            let contents =
                std::fs::read_to_string(&path).map_err(|error| format!("{relative}: {error}"))?;
            vec![[1, contents.lines().count().max(1)]]
        };
        // A target may select a different edition from its package. Use the
        // closest target roots, retaining both editions for shared modules.
        let mut editions = BTreeSet::new();
        let mut nearest = None;
        for target in &package.targets {
            let source = Path::new(&target.src_path);
            let Some(dir) = source.parent().filter(|dir| path.starts_with(dir)) else {
                continue;
            };
            let depth = (source == path, dir.components().count());
            if nearest.is_none_or(|previous| depth > previous) {
                nearest = Some(depth);
                editions.clear();
            }
            if nearest == Some(depth) {
                editions.insert(target.edition.as_str());
            }
        }
        if editions.is_empty() {
            editions.insert(package.edition.as_str());
        }
        let filename = path
            .to_str()
            .ok_or_else(|| format!("non-UTF-8 Rust path: {relative}"))?;
        for edition in &editions {
            let mut args = vec!["rustfmt".into(), "--edition".into(), (*edition).into()];
            args.extend_from_slice(passthrough);
            args.extend([
                "--quiet".into(),
                "--config".into(),
                "skip_children=true".into(),
                "--emit".into(),
                "stdout".into(),
                filename.into(),
            ]);
            invocations.push(Invocation {
                args,
                changed_lines: Some((path.clone(), ranges.clone())),
            });
        }
    }
    Ok(invocations)
}

/// Check `.omg` files under `source/` added or modified since `base` (plus
/// untracked `.omg` files under `source/`), excluding test fixtures.
/// Unmodified files are never inspected or modified.
pub(super) fn check_omega_files(root: &Path, base: &str, verbose: bool) -> Result<usize, String> {
    let commit = git(
        root,
        &[
            "rev-parse",
            "--verify",
            "--end-of-options",
            &format!("{base}^{{commit}}"),
        ],
    )?;
    let ancestor = git(root, &["merge-base", commit.trim(), "HEAD"])?;
    let ancestor = ancestor.trim();
    let tracked = git(
        root,
        &[
            "diff",
            "--name-only",
            "-z",
            "--diff-filter=ACMT",
            "--no-renames",
            ancestor,
            "--",
            "*.omg",
        ],
    )?;
    let untracked = git(
        root,
        &[
            "ls-files",
            "--others",
            "--exclude-standard",
            "-z",
            "--",
            "*.omg",
        ],
    )?;

    let mut paths = BTreeSet::new();
    paths.extend(tracked.split_terminator('\0'));
    paths.extend(untracked.split_terminator('\0'));

    let mut failures = 0usize;
    for relative in paths {
        if !is_checked_omega_path(relative) {
            continue;
        }
        let path = root.join(relative);
        let Ok(meta) = std::fs::symlink_metadata(&path) else {
            continue;
        };
        if !meta.is_file() {
            continue;
        }
        if verbose {
            println!("omega source format --check {relative}");
        }
        match omega_source::format_file(&path, true) {
            Ok(omega_source::FormatOutcome::Unchanged) => {}
            Ok(omega_source::FormatOutcome::Changed) => {
                eprintln!(
                    "fmt: needs formatting: {relative} (run `omega source format {relative}`)"
                );
                failures += 1;
            }
            Err(error) => {
                eprintln!("fmt: {error}");
                failures += 1;
            }
        }
    }
    Ok(failures)
}

fn is_checked_omega_path(relative: &str) -> bool {
    let normalized = relative.replace('\\', "/");
    normalized.starts_with("source/")
        && normalized.ends_with(".omg")
        && !normalized.contains("/tests/fixtures/")
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Commit `source` as `src/lib.rs` of a one-package repository and return
    /// that repository, the file and the arguments that check its changes.
    fn committed_fixture(
        name: &str,
        source: &str,
    ) -> (std::path::PathBuf, std::path::PathBuf, [String; 5]) {
        let root = std::env::temp_dir().join(format!("omega-fmt-{name}-{}", std::process::id()));
        std::fs::create_dir_all(root.join("src")).unwrap();
        std::fs::write(
            root.join("Cargo.toml"),
            "[package]\nname='format-fixture'\nversion='0.1.0'\nedition='2024'\n",
        )
        .unwrap();
        let path = root.join("src/lib.rs");
        std::fs::write(&path, source).unwrap();
        git(&root, &["init", "-q"]).unwrap();
        git(&root, &["add", "src/lib.rs", "Cargo.toml"]).unwrap();
        git(
            &root,
            &[
                "-c",
                "user.name=Test",
                "-c",
                "user.email=test@example.invalid",
                "commit",
                "-qm",
                "baseline",
                "--no-gpg-sign",
            ],
        )
        .unwrap();
        let args = [
            "--check",
            "--base",
            "HEAD",
            "--repository",
            root.to_str().unwrap(),
        ]
        .map(String::from);
        (root, path, args)
    }

    #[test]
    fn inherited_drift_is_separate_from_a_changed_line_or_new_file() {
        let old = "pub fn old()->usize{1}\n\npub fn current() -> usize {\n    2\n}\n\npub enum Rows {\n    First ,\n    Second,\n}\n";
        let (root, path, args) = committed_fixture("changes", old);
        assert!(super::super::run(&args).is_ok());
        let changed_enum = old.replace("    Second,", "    Second,\n    Added,");
        std::fs::write(&path, &changed_enum).unwrap();
        assert!(super::super::run(&args).is_ok());
        assert_eq!(std::fs::read_to_string(&path).unwrap(), changed_enum);
        std::fs::write(&path, changed_enum.replace("    Added,", "    Added ,")).unwrap();
        assert!(super::super::run(&args).is_err());
        std::fs::write(&path, old.replace("    2", "    3")).unwrap();
        assert!(super::super::run(&args).is_ok());
        std::fs::write(&path, old.replace("    2", " 3")).unwrap();
        assert!(super::super::run(&args).is_err());
        std::fs::write(&path, old).unwrap();
        let added = root.join("src/new file.rs");
        std::fs::write(&added, "pub fn added( ) {}\n").unwrap();
        assert!(super::super::run(&args).is_err());
        std::fs::write(&added, "pub fn added() {}\n").unwrap();
        assert!(super::super::run(&args).is_ok());
        std::fs::remove_dir_all(root).unwrap();
    }

    /// Given only an interior line range of an enum whose first variant has a
    /// doc comment, rustfmt 1.10.0-nightly `--file-lines` joins the opening
    /// line with that comment (`pub enum Origin {    /// An invocation..`).
    /// `ValueOrigin` and stage 06's `Reached` have this shape. The check
    /// formats the whole file instead, so a clean new variant passes and a
    /// malformed one still fails at its own line.
    #[test]
    fn a_variant_added_after_a_documented_first_variant_reports_only_itself() {
        let old = "pub enum Origin {\n    /// An invocation formal, documented\n    /// across two lines.\n    Parameter { position: u32 },\n    /// The machine result.\n    Result,\n}\n";
        let (root, path, args) = committed_fixture("documented-enum", old);
        let anchor = "    Parameter { position: u32 },\n";
        let added = old.replace(
            anchor,
            &format!("{anchor}    /// A storage case.\n    StorageCase {{ case: u32 }},\n"),
        );
        std::fs::write(&path, &added).unwrap();
        assert!(super::super::run(&args).is_ok());
        assert_eq!(std::fs::read_to_string(&path).unwrap(), added);
        let malformed = added.replace("StorageCase { case: u32 },", "StorageCase{case:u32},");
        std::fs::write(&path, malformed).unwrap();
        assert!(super::super::run(&args).is_err());
        std::fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn omega_check_only_enforces_edited_or_added_source_files() {
        let (root, _, args) = committed_fixture("omega-changed", "pub fn ok() {}\n");
        let source_dir = root.join("source/library");
        let fixture_dir = root.join("source/subsystems/tests/fixtures");
        std::fs::create_dir_all(&source_dir).unwrap();
        std::fs::create_dir_all(&fixture_dir).unwrap();

        // Commit an intentionally unformatted baseline `.omg` file under `source/`.
        let untouched = source_dir.join("untouched.omg");
        let edited = source_dir.join("edited.omg");
        std::fs::write(&untouched, "machine old(a: u64) -> u64 { a }\n").unwrap();
        std::fs::write(&edited, "machine cur(a: u64) -> u64 { a }\n").unwrap();
        git(&root, &["add", "source"]).unwrap();
        git(
            &root,
            &[
                "-c",
                "user.name=Test",
                "-c",
                "user.email=test@example.invalid",
                "commit",
                "-qm",
                "add baseline omg",
                "--no-gpg-sign",
            ],
        )
        .unwrap();

        // Untouched unformatted `.omg` files must not trigger a failure.
        assert!(super::super::run(&args).is_ok());

        // Editing `edited.omg` without formatting must fail.
        std::fs::write(&edited, "machine cur(a: u64) -> u64 { a + 1u64 }\n").unwrap();
        assert!(super::super::run(&args).is_err());

        // Formatting `edited.omg` makes the check pass even while `untouched.omg` stays unformatted.
        omega_source::format_file(&edited, false).unwrap();
        assert!(super::super::run(&args).is_ok());

        // Adding a new unformatted `.omg` file under `source/` must fail until formatted.
        let added = source_dir.join("added.omg");
        std::fs::write(&added, "machine added(x: u64) -> u64 { x }\n").unwrap();
        assert!(super::super::run(&args).is_err());
        omega_source::format_file(&added, false).unwrap();
        assert!(super::super::run(&args).is_ok());

        // Negative fixtures under `tests/fixtures/` are ignored even if unformatted or invalid syntax.
        let fixture = fixture_dir.join("bad.omg");
        std::fs::write(&fixture, "machine broken( {\n").unwrap();
        assert!(super::super::run(&args).is_ok());

        std::fs::remove_dir_all(root).unwrap();
    }
}
