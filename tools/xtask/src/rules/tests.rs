/*
Support module for `rules`: unit and scratch-repository integration tests for
ratchets, PR merge-base scoping, diff hygiene, subset checks, and commit
metadata.
*/

use std::fs;
use std::path::PathBuf;

use crate::repo_root;

use super::board_and_tasks::{
    DANGLING_BASELINE, TASK_BOARDS, board_task_ids, citing_documents, dangling_task_ids,
    dangling_task_violations, read_dangling_baseline,
};
use super::commit_metadata::{
    gate_violations, lanes, proof_violations, provenance_violations, spec_violations,
    subject_violations,
};
use super::diff_hygiene::diff_hygiene_violations;
use super::ratchets::{
    CHECKING_STATE_ROOTS, RATCHET_SPECS, SEMANTIC_RECORDS, checking_interior_state_violations,
    compute_ratchet_counts, count_place_transport, ratchet_violations, read_baseline,
    semantic_id_names,
};
use super::{changed_paths, git, pr_diff_base, show_git_file};

#[test]
fn interior_state_scan_reports_an_unreadable_configured_root() {
    let scratch = std::env::temp_dir().join(format!(
        "omega-interior-state-{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .expect("system clock precedes the unix epoch")
            .as_nanos()
    ));
    fs::create_dir(&scratch).unwrap();
    let missing = checking_interior_state_violations(&scratch);

    for dir in CHECKING_STATE_ROOTS {
        let stage = scratch.join(dir);
        fs::create_dir_all(&stage).unwrap();
        fs::write(stage.join("hidden.rs"), "let cell = RefCell::new(1);\n").unwrap();
    }
    let found = checking_interior_state_violations(&scratch);

    for dir in CHECKING_STATE_ROOTS {
        fs::write(scratch.join(dir).join("hidden.rs"), "fn plain() {}\n").unwrap();
    }
    let clean = checking_interior_state_violations(&scratch);
    let _ = fs::remove_dir_all(&scratch);

    assert_eq!(missing.len(), CHECKING_STATE_ROOTS.len());
    for dir in CHECKING_STATE_ROOTS {
        assert!(
            missing.iter().any(|violation| violation.starts_with(dir)
                && violation.contains("cannot read directory")),
            "{dir} missing from {missing:?}"
        );
    }
    assert!(
        found
            .iter()
            .any(|violation| violation.contains("hidden.rs") && violation.contains("RefCell")),
        "{found:?}"
    );
    assert!(
        found
            .iter()
            .all(|violation| !violation.contains("cannot read directory")),
        "{found:?}"
    );
    assert!(clean.is_empty(), "{clean:?}");
}

#[test]
fn missing_source_roots_cannot_produce_an_empty_count_baseline() {
    let repo = ScratchRepository::new();
    let ids = Default::default();
    for index in [0, 2, 3, 4, 5, 6] {
        let error = compute_ratchet_counts(&repo.root, index, &ids).unwrap_err();
        assert!(
            error.contains("source-rust") && error.contains("cannot read directory"),
            "{error}"
        );
    }
}

#[test]
fn count_rules_refuse_unreadable_text_in_source_and_contracts() {
    let repo = ScratchRepository::new();
    let guide = repo.root.join(super::COMPILER_GUIDE);
    fs::create_dir_all(guide.parent().unwrap()).unwrap();
    fs::write(guide, "").unwrap();
    for (index, relative, text) in [
        (0, "source-rust/reader.rs", "// café\n"),
        (1, "wiki/spec/contract.md", "A café.\n"),
    ] {
        let path = repo.root.join(relative);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(&path, text).unwrap();
        let counts = compute_ratchet_counts(&repo.root, index, &Default::default()).unwrap();
        assert!(counts.is_empty(), "{counts:?}");
        fs::write(&path, [0xff]).unwrap();
        let error = compute_ratchet_counts(&repo.root, index, &Default::default()).unwrap_err();
        let (file, _) = error.rsplit_once(": ").expect("filename and read error");
        assert_eq!(PathBuf::from(file), path);
    }
}

#[test]
fn source_reads_count_the_live_file_after_a_move() {
    let repo = ScratchRepository::new();
    for directory in ["source-rust", "omega-rust", "_recycling/source-rust"] {
        let path = repo.root.join(directory);
        fs::create_dir_all(&path).unwrap();
        fs::write(
            path.join("reader.rs"),
            r#"const CODE: &str = include_str!("main.rs");"#,
        )
        .unwrap();
    }
    let counts = compute_ratchet_counts(&repo.root, 0, &Default::default()).unwrap();
    assert_eq!(
        counts.into_iter().collect::<Vec<_>>(),
        [("source-rust/reader.rs".to_owned(), 1)]
    );
}

#[test]
fn dense_id_scan_requires_a_populated_catalog() {
    let repo = ScratchRepository::new();
    let path = repo.root.join(SEMANTIC_RECORDS).join("identity.rs");
    assert!(
        semantic_id_names(&repo.root)
            .unwrap_err()
            .contains("cannot read")
    );
    fs::create_dir_all(path.parent().unwrap()).unwrap();
    fs::write(&path, "struct MachineId(u32);").unwrap();
    assert!(
        semantic_id_names(&repo.root)
            .unwrap_err()
            .contains("no semantic_id declarations")
    );
    fs::write(
        path.with_file_name("declaration_contracts.rs"),
        "semantic_id!(ServiceReachId);",
    )
    .unwrap();
    fs::write(path, "semantic_id!(MachineId);").unwrap();
    let ids = semantic_id_names(&repo.root).unwrap();
    assert_eq!(ids.len(), 2);
    assert!(ids.contains("ServiceReachId"));
    assert!(ids.contains("MachineId"));
}

#[test]
fn dense_id_maps_catches_backend_selected_ids() {
    let ids = std::collections::BTreeSet::new();
    let sample = r#"
        let virtual_registers: HashSet<VirtualRegisterId> = HashSet::new();
        let block_counts: HashMap<SelectedBlockId, usize> = HashMap::new();
        let selected_instructions: BTreeSet<selected_instructions::SelectedInstructionId> = BTreeSet::new();
        let ok: HashMap<String, usize> = HashMap::new();
    "#;
    assert_eq!(super::ratchets::count_dense_id_maps(sample, &ids), 3);
}

#[test]
fn clause_term_readers_count_new_names_and_multiline_return_types() {
    let source = r#"
pub(crate) fn expression(
    input: ExpressionHandle,
) -> Checked<(ScalarTerm, ValueType)> { todo!() }
fn another(input: ExpressionHandle) -> Option<ClauseTerm> { todo!() }
fn consumes(input: ScalarTerm) -> bool { true }
// fn retired() -> ScalarTerm { todo!() }
"#;
    assert_eq!(super::ratchets::count_clause_term_readers(source), 2);
}

#[test]
fn place_transport_counts_comparisons_rebasers_and_place_types() {
    let text = "\
pub(super) fn owner_path_overlaps(a: u8) -> bool { true }
fn rebase_place(a: u8) {}
pub struct CapturedPlaceSegment;
enum CheckedPath { A }
fn unrelated() {}
struct Ledger;
// fn commented_overlap() {}
";
    assert_eq!(count_place_transport(text), 4);
}

#[test]
fn workspace_crate_count_ratchet_allows_shrinking_and_refuses_growth() {
    let repo = ScratchRepository::new();
    for rel in [
        "source-rust/crate-a/Cargo.toml",
        "source-rust/crate-b/Cargo.toml",
        "source-rust/target/ignored/Cargo.toml",
    ] {
        let path = repo.root.join(rel);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, "[package]\nname = \"x\"\n").unwrap();
    }
    let counts = compute_ratchet_counts(&repo.root, 6, &Default::default()).unwrap();
    assert_eq!(counts.get("source-rust"), Some(&2));

    let spec = &RATCHET_SPECS[6];
    let equal = read_baseline("2 source-rust\n");
    assert!(ratchet_violations(spec, &counts, &equal).is_empty());

    let higher_cap = read_baseline("3 source-rust\n");
    assert!(ratchet_violations(spec, &counts, &higher_cap).is_empty());

    let lower_cap = read_baseline("1 source-rust\n");
    let violations = ratchet_violations(spec, &counts, &lower_cap);
    assert_eq!(violations.len(), 1);
    assert!(violations[0].contains("2 workspace crates, baseline 1"));
}

#[test]
fn ratchets_and_dangling_ids_match_checked_in_baselines() {
    let root = repo_root().expect("test runs in the Omega workspace");
    let semantic_ids = semantic_id_names(&root).expect("the dense-ID catalog must be present");
    for (idx, spec) in RATCHET_SPECS.iter().enumerate() {
        let counts = compute_ratchet_counts(&root, idx, &semantic_ids).unwrap();
        let baseline_text = fs::read_to_string(root.join(spec.baseline)).unwrap();
        let baseline = read_baseline(&baseline_text);
        let violations = ratchet_violations(spec, &counts, &baseline);
        assert!(
            violations.is_empty(),
            "ratchet {} differed from baseline:\n{}",
            spec.baseline,
            violations.join("\n")
        );
    }
    let boards: Vec<String> = TASK_BOARDS
        .iter()
        .map(|b| fs::read_to_string(root.join(b)).unwrap_or_default())
        .collect();
    let dangling = dangling_task_ids(&citing_documents(&root).unwrap(), &board_task_ids(&boards));
    let dangling_baseline =
        read_dangling_baseline(&fs::read_to_string(root.join(DANGLING_BASELINE)).unwrap());
    let violations = dangling_task_violations(&dangling, &dangling_baseline);
    assert!(
        violations.is_empty(),
        "dangling task IDs differed:\n{}",
        violations.join("\n")
    );
}

// Isolated temp git repo with signing and hooks disabled so host git config
// cannot interfere with fixture commits; removed on Drop.
struct ScratchRepository {
    root: PathBuf,
}

impl ScratchRepository {
    fn new() -> Self {
        let nonce = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let root =
            std::env::temp_dir().join(format!("omega-check-rules-{}-{nonce}", std::process::id()));
        fs::create_dir(&root).unwrap();
        git(&root, &["init", "--quiet"]).unwrap();
        for (key, value) in [
            ("user.name", "Check rules test"),
            ("user.email", "check-rules@example.invalid"),
            ("commit.gpgSign", "false"),
            ("core.hooksPath", ".git/empty-hooks"),
        ] {
            git(&root, &["config", key, value]).unwrap();
        }
        Self { root }
    }

    fn commit(&self, files: &[(&str, Option<&str>)]) -> String {
        for (path, contents) in files {
            let path = self.root.join(path);
            if let Some(contents) = contents {
                fs::create_dir_all(path.parent().unwrap()).unwrap();
                fs::write(path, contents).unwrap();
            } else {
                fs::remove_file(path).unwrap();
            }
        }
        git(&self.root, &["add", "--all"]).unwrap();
        git(&self.root, &["commit", "--quiet", "-m", "fixture"]).unwrap();
        git(&self.root, &["rev-parse", "HEAD"])
            .unwrap()
            .trim()
            .to_owned()
    }

    fn changes_since(&self, base: &str) -> Vec<(char, String)> {
        changed_paths(&self.root, base).unwrap()
    }
}

impl Drop for ScratchRepository {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

#[test]
fn measurement_checks_distinguish_empty_contents_from_a_failed_read() {
    let repo = ScratchRepository::new();
    let summary = "wiki/drafts/measurements/empty.md";
    repo.commit(&[(summary, Some(""))]);
    assert!(
        super::diff_hygiene::measurement_violations(&repo.root, &[('A', summary.into())])
            .is_empty()
    );
    let missing = "wiki/drafts/measurements/missing.md";
    let violations =
        super::diff_hygiene::measurement_violations(&repo.root, &[('A', missing.into())]);
    assert!(
        violations.iter().any(|message| message.contains(missing)),
        "{violations:?}"
    );
}

#[test]
fn unreadable_diff_cannot_pass_as_an_empty_change_set() {
    let repo = ScratchRepository::new();
    let base = repo.commit(&[("existing.md", Some("first"))]);
    repo.commit(&[("new.md", Some("second"))]);
    assert_eq!(repo.changes_since(&base), [('A', "new.md".to_owned())]);
    git(
        &repo.root,
        &["config", "diff.orderFile", "missing-order-file"],
    )
    .unwrap();
    let error = changed_paths(&repo.root, &base).unwrap_err();
    assert!(error.contains("missing-order-file"), "{error}");
}

#[test]
fn pr_scope_excludes_files_added_to_main_after_the_topic_forked() {
    let repo = ScratchRepository::new();
    let fork = repo.commit(&[("shared.md", Some("shared\n"))]);
    let main = repo.commit(&[
        ("notes/new_on_main/main.md", Some("fixture\n")),
        (
            "notes/new_on_main/expected.md",
            Some("required diagnostic\n"),
        ),
    ]);
    git(
        &repo.root,
        &["update-ref", "refs/remotes/origin/main", &main],
    )
    .unwrap();
    git(&repo.root, &["checkout", "--quiet", "--detach", &fork]).unwrap();
    repo.commit(&[("topic.md", Some("independent topic change\n"))]);

    let base = pr_diff_base(&repo.root, Some("origin/main")).unwrap();
    let changes = repo.changes_since(&base);
    assert_eq!(changes, [('A', "topic.md".to_owned())]);
    assert_eq!(pr_diff_base(&repo.root, None).unwrap(), fork);
}

#[test]
fn pr_scope_preserves_ancestor_and_admission_merge_parent_diffs() {
    let repo = ScratchRepository::new();
    let fork = repo.commit(&[("shared.md", Some("shared\n"))]);
    let topic = repo.commit(&[("topic.md", Some("topic change\n"))]);
    let ancestor = pr_diff_base(&repo.root, Some(&fork)).unwrap();
    assert_eq!(
        repo.changes_since(&ancestor),
        [('A', "topic.md".to_owned())]
    );
    git(&repo.root, &["checkout", "--quiet", "--detach", &fork]).unwrap();
    let main = repo.commit(&[("main.md", Some("main change\n"))]);
    git(
        &repo.root,
        &[
            "merge",
            "--quiet",
            "--no-ff",
            &topic,
            "-m",
            "admission merge",
        ],
    )
    .unwrap();
    let parent = pr_diff_base(&repo.root, Some("HEAD^1")).unwrap();
    assert_eq!(repo.changes_since(&parent), [('A', "topic.md".to_owned())]);
    assert_eq!(
        show_git_file(&repo.root, &main, "main.md").unwrap(),
        "main change\n"
    );
    // Admission checks a shallow checkout of GitHub's synthetic merge.
    git(
        &repo.root,
        &[
            "clone",
            "--quiet",
            "--no-local",
            "--depth=2",
            ".",
            "shallow",
        ],
    )
    .unwrap();
    let shallow = repo.root.join("shallow");
    assert_eq!(
        git(&shallow, &["rev-parse", "--is-shallow-repository"])
            .unwrap()
            .trim(),
        "true"
    );
    let parent = pr_diff_base(&shallow, Some("HEAD^1")).unwrap();
    assert_eq!(
        git(&shallow, &["diff", "--name-only", &parent, "HEAD"]).unwrap(),
        "topic.md\n"
    );
}

#[test]
fn pr_scope_refuses_invalid_or_unrelated_bases_instead_of_empty_coverage() {
    let repo = ScratchRepository::new();
    repo.commit(&[("shared.md", Some("shared\n"))]);
    assert!(pr_diff_base(&repo.root, Some("missing-reference")).is_err());
    assert!(pr_diff_base(&repo.root, None).is_err());
    let tree = git(&repo.root, &["rev-parse", "HEAD^{tree}"]).unwrap();
    let unrelated = git(
        &repo.root,
        &["commit-tree", tree.trim(), "-m", "unrelated root"],
    )
    .unwrap();
    git(
        &repo.root,
        &["update-ref", "refs/remotes/origin/main", unrelated.trim()],
    )
    .unwrap();
    assert!(pr_diff_base(&repo.root, None).is_err());
}

#[test]
fn pr_scope_requires_an_explicit_ancestor_when_history_has_two_merge_bases() {
    let repo = ScratchRepository::new();
    let fork = repo.commit(&[("shared.md", Some("shared\n"))]);
    let left = repo.commit(&[("left.md", Some("left\n"))]);
    git(&repo.root, &["checkout", "--quiet", "--detach", &fork]).unwrap();
    let right = repo.commit(&[("right.md", Some("right\n"))]);
    let tree = git(&repo.root, &["rev-parse", "HEAD^{tree}"]).unwrap();
    let cross = |first: &str, second: &str| {
        git(
            &repo.root,
            &[
                "commit-tree",
                tree.trim(),
                "-p",
                first,
                "-p",
                second,
                "-m",
                "cross merge",
            ],
        )
        .unwrap()
        .trim()
        .to_owned()
    };
    let main = cross(&left, &right);
    let topic = cross(&right, &left);
    git(
        &repo.root,
        &["update-ref", "refs/remotes/origin/main", &main],
    )
    .unwrap();
    git(&repo.root, &["checkout", "--quiet", "--detach", &topic]).unwrap();
    assert_eq!(
        git(&repo.root, &["merge-base", "--all", "origin/main", "HEAD"])
            .unwrap()
            .lines()
            .count(),
        2
    );
    assert!(pr_diff_base(&repo.root, Some("origin/main")).is_err());
    assert_eq!(pr_diff_base(&repo.root, Some(&left)).unwrap(), left);
}

#[test]
fn validates_commit_titles_and_provenance() {
    let root = repo_root().expect("test runs in the Omega workspace");
    let allowed = lanes(&fs::read_to_string(root.join("AGENTS.md")).unwrap());
    assert!(subject_violations("tools: port repository checks to rust", &allowed).is_empty());
    assert!(!subject_violations("unknownlane: bad", &allowed).is_empty());
    assert!(provenance_violations("Summary\n\nAgent: Antigravity | Model: Gemini 3.1 Pro | Effort: high | Tokens: 1.2M in (1.1M cached), 24k out | Steps: 12 | Time: 8m | Steers: 0\n").is_empty());
    assert!(!provenance_violations("Summary\n\nAgent: Antigravity, main-rs\n").is_empty());
    assert!(!provenance_violations("Summary without agent line\n").is_empty());
}

#[test]
fn retired_corpus_accepts_no_new_files() {
    let added = |path: &str| diff_hygiene_violations(&[('A', path.to_owned())]);
    assert_eq!(added("tests/omega/pass/a/x/main.omg").len(), 1);
    assert_eq!(added("tests/omega/corpus_outcomes.txt").len(), 1);
    assert!(added("samples/spec/language/a/valid/main.omg").is_empty());
    assert!(added("tests/fixtures/pass/a/x/main.omg").is_empty());
    // Deleting from the retired tree is how it goes away.
    assert!(
        diff_hygiene_violations(&[('D', "tests/omega/pass/a/x/main.omg".to_owned())]).is_empty()
    );
}

#[test]
fn moving_scripts_under_tools_only_admits_the_removed_paths() {
    let moved = [
        ('A', "tools/atlas/build_pages.py".to_owned()),
        ('D', "atlas/build_pages.py".to_owned()),
    ];
    assert!(diff_hygiene_violations(&moved).is_empty());
    assert_eq!(diff_hygiene_violations(&moved[..1]).len(), 1);

    let mut changes = moved.to_vec();
    changes.push(('A', "tools/atlas/new_tool.py".to_owned()));
    let violations = diff_hygiene_violations(&changes);
    assert_eq!(violations.len(), 1);
    assert!(violations[0].contains("tools/atlas/new_tool.py"));
}

#[test]
fn proof_line_states_the_tests_and_what_they_showed() {
    let check = |body: &str| proof_violations("psi: keep a bound", body);
    assert!(check("Proof: codec round trips and the two lowered-route tests | clean\n").is_empty());
    // A line written while a blast count was still required stays valid.
    assert!(check("Proof: unit tests | blast: 6 fixtures | clean\n").is_empty());
    // Missing and incomplete.
    assert!(!check("Summary\n").is_empty());
    assert!(!check("Proof: unit tests\n").is_empty());
    assert!(!check("Proof: unit tests | \n").is_empty());
    // Other lanes carry no proof line.
    assert!(proof_violations("docs: explain a page", "Summary\n").is_empty());
}

#[test]
fn spec_line_names_an_existing_page_or_says_why_none_governs() {
    let root = repo_root().expect("test runs in the Omega workspace");
    let check = |body: &str| spec_violations("psi: fix", body, &root);
    assert!(check("Spec: wiki/spec/language/domains.md#domain-only-casts\n").is_empty());
    assert!(
        check("Spec: wiki/spec/language/domains.md, wiki/spec/language/ownership.md\n").is_empty()
    );
    assert!(check("Spec: none | refusal placement is not specified\n").is_empty());
    assert!(!check("Spec: none\n").is_empty());
    assert!(!check("Spec: none | \n").is_empty());
    assert!(!check("Spec: wiki/spec/language/no_such_page.md\n").is_empty());
    assert!(!check("Spec: omega-rust/pipeline.md\n").is_empty());
    assert!(!check("No spec line\n").is_empty());
    assert!(spec_violations("docs: explain", "No spec line\n", &root).is_empty());
}

#[test]
fn gate_line_must_name_a_gate_and_what_the_change_makes_work() {
    let check = |body| gate_violations("psi: fix", body);
    assert!(check("Gate: RC-SOURCE-SEMANTICS | generic bounds carry through a call\n").is_empty());
    // A line written while a red-row count was still required stays valid.
    assert!(check("Gate: RC-NATIVE-MATRIX | red rows: 0 | unlocks: pass/a/x\n").is_empty());
    assert!(!check("Gate: RC-MADE-UP | something\n").is_empty());
    assert!(!check("Gate: RC-NATIVE-MATRIX\n").is_empty());
    assert!(!check("No gate line\n").is_empty());
    assert!(gate_violations("docs: explain", "No gate line\n").is_empty());
}

#[test]
fn bootstrap_subset_allows_live_self_host_closure_and_rejects_disallowed_constructs() {
    use super::bootstrap_subset::{
        SELF_HOST_SUBSET_ROOTS, bootstrap_subset_violations, check_source_text,
    };

    // Live repository self-host compiler closure must stay clean.
    let root = repo_root().expect("test runs in the Omega workspace");
    let live = bootstrap_subset_violations(&root);
    assert!(live.is_empty(), "live repo subset violations: {live:?}");

    // Comments and string literals mentioning full-Omega constructs are allowed.
    let clean_src = r##"
// public trait Foo {} domain u16::Small; machine id<'a>() {}
/* nested /* boundary data Secret; */ conformance X */
public data Pair [copy] { a: u64; b: u64; }
public machine demo(x: @[u8]) -> u64 requires x.length > 0 terminates? {
    let s: [u8; 40] = "trait Foo {} machine id<'a>() {} Unsafe";
    let r: [u8; 30] = r#"domain Bar::Baz; assembly {}"#;
    x.length
}
"##;
    assert!(check_source_text("demo.omg", clean_src).is_empty());

    // Every disallowed construct outside bootstrap/omega/SUBSET.md must be flagged.
    let cases = [
        ("public trait Reader { machine read() -> u8; }", "trait"),
        ("public boundary trait HostIo {}", "boundary trait"),
        ("public boundary data Handle;", "boundary data"),
        ("public domain u16::Small requires self <= 10;", "domain"),
        ("conformance Foo for Bar {}", "conformance"),
        ("Seven satisfies Reading {}", "satisfies"),
        ("public alias Word = u64;", "alias"),
        ("public data Box<T> { value: T; }", "data Box<...>"),
        (
            "public machine id<'a>(x: @'a u64) -> @'a u64 { x }",
            "machine id<...>",
        ),
        ("public data Cb = machine(x: u8) -> u8;", "callable alias"),
        ("public lemma triv() {}", "lemma"),
        ("machine low() { assembly { nop } }", "assembly"),
        (
            "machine b() { Build::enable_unsafe::<Unsafe>(builder); }",
            "enable_unsafe",
        ),
        ("machine u() reaches Unsafe {}", "Unsafe"),
    ];
    for (src, needle) in cases {
        let found = check_source_text("bad.omg", src);
        assert!(
            found
                .iter()
                .any(|v| v.contains(needle) && v.contains("bootstrap/omega/SUBSET.md")),
            "expected violation containing `{needle}` for `{src}`, got {found:?}"
        );
    }

    // Missing configured root directory must fail explicitly rather than pass silently.
    let empty = ScratchRepository::new();
    let missing = bootstrap_subset_violations(&empty.root);
    assert_eq!(missing.len(), SELF_HOST_SUBSET_ROOTS.len());

    // `*_test.omg` modules under guarded roots are exempt from the subset check,
    // while non-test `.omg` files in the same root still fail.
    for dir in SELF_HOST_SUBSET_ROOTS {
        fs::create_dir_all(empty.root.join(dir)).unwrap();
    }
    let compiler_dir = empty.root.join("source/subsystems/compiler/math-kernel");
    fs::create_dir_all(&compiler_dir).unwrap();
    fs::write(
        compiler_dir.join("math_kernel_test.omg"),
        "public trait Tests { machine run() crashes? Trap; }\n\
         public data TestFn = machine() crashes? Trap;\n\
         public machine adapter<const Test: TestFn>() crashes? Trap { Test(); }\n\
         machine g1() satisfies Tests::run crashes? Trap {}\n",
    )
    .unwrap();
    assert!(
        bootstrap_subset_violations(&empty.root).is_empty(),
        "expected *_test.omg to be exempt from bootstrap subset check"
    );

    fs::write(
        compiler_dir.join("prod.omg"),
        "public trait ProdTrait { machine go(); }\n",
    )
    .unwrap();
    let prod_violations = bootstrap_subset_violations(&empty.root);
    assert_eq!(prod_violations.len(), 1, "{prod_violations:?}");
    assert!(
        prod_violations[0].contains("prod.omg") && prod_violations[0].contains("trait"),
        "{prod_violations:?}"
    );
}

#[test]
fn bootstrap_subset_checks_packages_named_target() {
    use super::bootstrap_subset::{SELF_HOST_SUBSET_ROOTS, bootstrap_subset_violations};

    let repository = ScratchRepository::new();
    for directory in SELF_HOST_SUBSET_ROOTS {
        fs::create_dir_all(repository.root.join(directory)).unwrap();
    }
    let package = "source/subsystems/compiler/psi-to-code/targets/target";
    fs::create_dir_all(repository.root.join(package)).unwrap();
    let source = format!("{package}/target_profile.omg");
    fs::write(repository.root.join(&source), "public trait Profile {}").unwrap();

    let violations = bootstrap_subset_violations(&repository.root);
    assert_eq!(violations.len(), 1, "{violations:?}");
    assert!(violations[0].starts_with(&source), "{violations:?}");
}

#[test]
fn ratchet_monotonicity_blocks_increases_and_allows_renames_and_decreases() {
    use super::ratchets::ratchet_baseline_increase_violations;
    use std::collections::BTreeMap;

    let spec = &RATCHET_SPECS[2]; // dense_id_maps (Exact)
    let base = BTreeMap::from([
        ("source-rust/a.rs".to_owned(), 3),
        ("source-rust/b.rs".to_owned(), 2),
    ]);
    let renames = BTreeMap::from([(
        "source-rust/a_moved.rs".to_owned(),
        "source-rust/a.rs".to_owned(),
    )]);

    // Rename preserving or lowering the ceiling is allowed.
    let ok_head = BTreeMap::from([
        ("source-rust/a_moved.rs".to_owned(), 3),
        ("source-rust/b.rs".to_owned(), 1),
    ]);
    assert!(
        ratchet_baseline_increase_violations(spec, &base, &ok_head, &renames).is_empty(),
        "rename + decrease must be allowed"
    );

    // Increasing an existing file's ceiling or adding a brand-new file fails.
    let bad_head = BTreeMap::from([
        ("source-rust/a_moved.rs".to_owned(), 4),
        ("source-rust/new.rs".to_owned(), 1),
    ]);
    let violations = ratchet_baseline_increase_violations(spec, &base, &bad_head, &renames);
    assert_eq!(violations.len(), 2, "{violations:?}");
    assert!(violations[0].contains("a_moved.rs") && violations[0].contains("from 3 to 4"));
    assert!(violations[1].contains("new.rs") && violations[1].contains("from 0 to 1"));
}

#[test]
fn anticheat_diff_scan_flags_ignore_allow_warnings_and_prod_dead_code() {
    use super::diff_hygiene::diff_anticheat_violations;

    let repo = ScratchRepository::new();
    let prod_path = repo.root.join("source-rust/prod.rs");
    fs::create_dir_all(prod_path.parent().unwrap()).unwrap();
    fs::write(
        &prod_path,
        concat!(
            "#[allow(dead_code)]\n",
            "fn unused_prod() {}\n",
            "#[cfg(test)]\n",
            "mod tests {\n",
            "    #[allow(dead_code)]\n",
            "    fn helper() {}\n",
            "}\n",
        ),
    )
    .unwrap();

    let diff = concat!(
        "diff --git a/source-rust/prod.rs b/source-rust/prod.rs\n",
        "--- a/source-rust/prod.rs\n",
        "+++ b/source-rust/prod.rs\n",
        "@@ -0,0 +1,7 @@\n",
        "+#[allow(dead_code)]\n",
        "+fn unused_prod() {}\n",
        "+#[cfg(test)]\n",
        "+mod tests {\n",
        "+    #[allow(dead_code)]\n",
        "+    fn helper() {}\n",
        "+}\n",
        "diff --git a/source-rust/tests/suite.rs b/source-rust/tests/suite.rs\n",
        "--- a/source-rust/tests/suite.rs\n",
        "+++ b/source-rust/tests/suite.rs\n",
        "@@ -10,0 +11,6 @@\n",
        "+#[ignore]\n",
        "+#[allow(warnings)]\n",
        "+#![allow(clippy::all)]\n",
        "+#[allow(dead_code)]\n",
        "+// #[ignore] in a comment must not trigger\n",
        "+let s = \"#[ignore] #[allow(warnings)]\";\n",
    );

    let violations = diff_anticheat_violations(Some(&repo.root), diff);
    assert_eq!(violations.len(), 4, "{violations:?}");
    assert!(
        violations
            .iter()
            .any(|v| v.contains("source-rust/prod.rs:1") && v.contains("dead_code"))
    );
    assert!(
        violations
            .iter()
            .any(|v| v.contains("source-rust/tests/suite.rs:11") && v.contains("ignore"))
    );
    assert!(
        violations
            .iter()
            .any(|v| v.contains("source-rust/tests/suite.rs:12") && v.contains("warnings"))
    );
    assert!(
        violations
            .iter()
            .any(|v| v.contains("source-rust/tests/suite.rs:13") && v.contains("clippy::all"))
    );
}

#[test]
fn anticheat_scanner_handles_char_literals_block_comments_raw_c_strings_and_utf8() {
    use super::diff_hygiene::{diff_anticheat_violations, strip_line_comments_and_strings};

    let diff = concat!(
        "diff --git a/source-rust/tests/edge_cases.rs b/source-rust/tests/edge_cases.rs\n",
        "--- a/source-rust/tests/edge_cases.rs\n",
        "+++ b/source-rust/tests/edge_cases.rs\n",
        "@@ -1,0 +1,11 @@\n",
        "+let quote = '\"'; #[ignore]\n",
        "+let byte_quote = b'\"'; #[allow(warnings)]\n",
        "+/* \" */ #[allow(clippy::all)]\n",
        "+#/* hidden */[ignore]\n",
        "+let escaped = '\\'' ; #[ignore = \"reason with ] bracket\"]\n",
        "+/* #[ignore] /* nested #[allow(warnings)] */ */\n",
        "+let raw_c = cr#\"#[ignore] #[allow(warnings)]\"#;\n",
        "+let raw_bytes = br#\"#[allow(clippy::all)]\"#;\n",
        "+let c_string = c\"#[ignore]\";\n",
        "+fn borrows<'a, 'static_like>(value: &'a str) -> &'a str { value }\n",
        "+let unicode = '🦀'; /* café */ let résumé = 1;\n",
    );

    let violations = diff_anticheat_violations(None, diff);
    assert_eq!(violations.len(), 5, "{violations:?}");
    assert!(
        violations
            .iter()
            .any(|v| v.contains("edge_cases.rs:1") && v.contains("ignore"))
    );
    assert!(
        violations
            .iter()
            .any(|v| v.contains("edge_cases.rs:2") && v.contains("warnings"))
    );
    assert!(
        violations
            .iter()
            .any(|v| v.contains("edge_cases.rs:3") && v.contains("clippy::all"))
    );
    assert!(
        violations
            .iter()
            .any(|v| v.contains("edge_cases.rs:4") && v.contains("ignore"))
    );
    assert!(
        violations
            .iter()
            .any(|v| v.contains("edge_cases.rs:5") && v.contains("ignore"))
    );

    let preserved = strip_line_comments_and_strings(
        "fn borrows<'a>(value: &'a str) -> &'a str { let résumé = '🦀'; value }",
    );
    assert!(preserved.contains("fn borrows<'a>(value: &'a str) -> &'a str"));
    assert!(preserved.contains("résumé"));
    assert!(!preserved.contains('🦀'));
}

#[test]
fn test_module_ranges_ignore_braces_and_fake_headers_in_strings_and_comments() {
    use super::diff_hygiene::diff_anticheat_violations;
    use super::ratchets::test_module_line_ranges;

    let source = concat!(
        "const FAKE_ONE: &str = \"#[cfg(test)] mod fake {\";\n",
        "// #[cfg(test)] mod commented_fake {\n",
        "#[allow(dead_code)]\n",
        "fn leaked_before() {}\n",
        "#[cfg(test)]\n",
        "// comment between attribute and module\n",
        "mod tests {\n",
        "    const OPEN: &str = \"{\";\n",
        "    const CLOSE: &str = \"}\";\n",
        "    const OPEN_CHAR: char = '{';\n",
        "    const CLOSE_BYTE: u8 = b'}';\n",
        "    const RAW_OPEN: &str = r#\"{\"#;\n",
        "    // { unbalanced comment brace\n",
        "    /* } /* nested } */ */\n",
        "    #[allow(dead_code)]\n",
        "    fn allowed_test_helper() {}\n",
        "}\n",
        "#[allow(dead_code)]\n",
        "fn leaked_after() {}\n",
    );

    assert_eq!(test_module_line_ranges(source), vec![(5, 17)]);

    let repo = ScratchRepository::new();
    let product_path = repo.root.join("source-rust/prod_braces.rs");
    fs::create_dir_all(product_path.parent().unwrap()).unwrap();
    fs::write(&product_path, source).unwrap();

    let diff = concat!(
        "diff --git a/source-rust/prod_braces.rs b/source-rust/prod_braces.rs\n",
        "--- a/source-rust/prod_braces.rs\n",
        "+++ b/source-rust/prod_braces.rs\n",
        "@@ -0,0 +1,19 @@\n",
        "+const FAKE_ONE: &str = \"#[cfg(test)] mod fake {\";\n",
        "+// #[cfg(test)] mod commented_fake {\n",
        "+#[allow(dead_code)]\n",
        "+fn leaked_before() {}\n",
        "+#[cfg(test)]\n",
        "+// comment between attribute and module\n",
        "+mod tests {\n",
        "+    const OPEN: &str = \"{\";\n",
        "+    const CLOSE: &str = \"}\";\n",
        "+    const OPEN_CHAR: char = '{';\n",
        "+    const CLOSE_BYTE: u8 = b'}';\n",
        "+    const RAW_OPEN: &str = r#\"{\"#;\n",
        "+    // { unbalanced comment brace\n",
        "+    /* } /* nested } */ */\n",
        "+    #[allow(dead_code)]\n",
        "+    fn allowed_test_helper() {}\n",
        "+}\n",
        "+#[allow(dead_code)]\n",
        "+fn leaked_after() {}\n",
    );

    let violations = diff_anticheat_violations(Some(&repo.root), diff);
    assert_eq!(violations.len(), 2, "{violations:?}");
    assert!(
        violations
            .iter()
            .any(|v| v.contains("prod_braces.rs:3") && v.contains("dead_code"))
    );
    assert!(
        violations
            .iter()
            .any(|v| v.contains("prod_braces.rs:18") && v.contains("dead_code"))
    );
}

#[test]
fn single_pass_ratchet_scan_matches_per_ratchet_counts() {
    use super::ratchets::compute_all_ratchet_counts;

    let root = repo_root().expect("repo root");
    let semantic_ids = semantic_id_names(&root).expect("semantic ids");
    let (all_counts, interior) =
        compute_all_ratchet_counts(&root, &semantic_ids).expect("single-pass scan");

    for index in 0..RATCHET_SPECS.len() {
        let single = compute_ratchet_counts(&root, index, &semantic_ids).expect("per-ratchet scan");
        assert_eq!(
            all_counts[index], single,
            "ratchet index {index} ({}) diverged between single-pass and per-ratchet scans",
            RATCHET_SPECS[index].baseline
        );
    }
    let mut expected_interior = checking_interior_state_violations(&root);
    expected_interior.sort();
    assert_eq!(interior, expected_interior);
}

#[test]
fn fail_open_pattern_ratchet_counts_rust_and_omega_violations() {
    use super::ratchets::{count_fail_open_patterns_omega, count_fail_open_patterns_rust};

    let rust_sample = r#"
        fn check(x: Option<u32>, tag: u8) -> Result<bool, ()> {
            let a = x.unwrap_or(true);
            let b = match x {
                Some(_) => false,
                None => true,
            };
            let c = match tag {
                0 => Ok(false),
                _ => Ok(true),
            };
            // Commented out: None => true, _ => true, .unwrap_or(true)
            let s = "string literal: None => true _ => Ok(())";
            let safe = match tag {
                0 => true,
                _ => false,
            };
            let _ = (a, b, s, safe);
            c
        }
        #[cfg(test)]
        mod tests {
            fn helper(x: Option<u32>) -> bool {
                x.unwrap_or(true)
            }
        }
    "#;
    assert_eq!(count_fail_open_patterns_rust(rust_sample), 3);

    let omega_sample = r#"
        machine check(tag: u8) -> bool8 {
            // comment: _ -> true
            let s = "_ -> true";
            match tag {
                0u8 -> false,
                _ -> true
            }
        }
        machine safe(tag: u8) -> bool8 {
            match tag {
                0u8 -> true,
                _ -> false
            }
        }
    "#;
    assert_eq!(count_fail_open_patterns_omega(omega_sample), 1);
    assert_eq!(
        super::ratchets::count_zero_defaults("_ -> 0u8, _ -> 0u80"),
        1
    );

    use super::ratchets::{count_fail_open_is_none_or_rust, count_fail_open_silent_drops_omega};
    let rust_is_none_or = r#"
        fn f(a: Option<u32>) -> bool {
            // a.is_none_or(|x| x == 0)
            let s = "a.is_none_or(|x| x == 0)";
            let _ = s;
            a.is_none_or(|x| x == 0)
        }
    "#;
    assert_eq!(count_fail_open_is_none_or_rust(rust_is_none_or), 1);

    let omega_silent = r#"
        machine f(tag: u8) -> u32 {
            // _ -> {} _ -> ERR_OK
            match tag {
                0u8 -> {},
                _ -> {}
            };
            match tag {
                0u8 -> ERR_BAD,
                _ -> |tw|::PROVED
            }
        }
    "#;
    assert_eq!(count_fail_open_silent_drops_omega(omega_silent), 2);
    assert_eq!(
        count_fail_open_silent_drops_omega("_ -> proven() _ -> PROVEN _ -> unproven()"),
        2
    );
}
