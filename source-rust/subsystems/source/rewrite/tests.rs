// Unit tests for the rewrite rule registry, span planner, and crash-recovery transaction journal.

use super::{
    FileRewriteCommit, RewriteCandidate, RewriteRule, RewriteTarget, apply_edits,
    commit_file_edits, pending_recovery_journal, plan_file_edits, rollback_recovery_journal,
};
use source_syntax::Span;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

static TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);

fn temp_dir(label: &str) -> PathBuf {
    let fixture_number = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
    std::env::temp_dir().join(format!(
        "omega_source_rewrite_{label}_{}_{fixture_number}",
        std::process::id()
    ))
}

#[test]
fn registry_accepts_only_exact_rule_names() {
    for &rule in RewriteRule::ALL {
        assert_eq!(RewriteRule::from_name(rule.name()), Some(rule));
    }
    assert_eq!(RewriteRule::from_name("all"), None);
    assert_eq!(RewriteRule::from_name("redundant-reaches"), None);
    assert_eq!(RewriteRule::from_name(""), None);
}

#[test]
fn strips_terminates_opt_out_on_own_line_and_inline_while_preserving_comments() {
    let multiline = "\
// Keep doc comment
machine add(
    a: u64,
    b: u64
) -> u64
    terminates?
{
    a + b
}
";
    let machine_header_offset = multiline.find("machine add").unwrap();
    let edits = plan_file_edits(
        multiline,
        &[RewriteCandidate {
            rule: RewriteRule::RedundantTerminates,
            target: RewriteTarget::MachineTerminatesOptOut {
                machine_span: Span {
                    start: machine_header_offset,
                    end: machine_header_offset + 11,
                },
            },
            description: "redundant `terminates?`".to_owned(),
        }],
    )
    .expect("plan multiline terminates?");
    let updated = apply_edits(multiline, &edits).expect("apply");
    assert_eq!(
        updated,
        "\
// Keep doc comment
machine add(
    a: u64,
    b: u64
) -> u64
{
    a + b
}
"
    );

    let inline = "machine f(x: u64) -> u64 terminates? // keep comment\n{ x }\n";
    let edits = plan_file_edits(
        inline,
        &[RewriteCandidate {
            rule: RewriteRule::RedundantTerminates,
            target: RewriteTarget::MachineTerminatesOptOut {
                machine_span: Span { start: 0, end: 9 },
            },
            description: "redundant `terminates?`".to_owned(),
        }],
    )
    .expect("plan inline terminates?");
    let updated = apply_edits(inline, &edits).expect("apply");
    assert_eq!(updated, "machine f(x: u64) -> u64 // keep comment\n{ x }\n");
}

#[test]
fn call_marker_selection_stays_with_the_prefix_inside_the_span() {
    let source = "machine caller() -> u64 { suspends? blocks? work() }\n";
    let start = source.find("blocks?").unwrap();
    let plan = |strip_suspend, strip_block| {
        plan_file_edits(
            source,
            &[RewriteCandidate {
                rule: RewriteRule::RedundantCallMarkers,
                target: RewriteTarget::CallMarker {
                    call_span: Span {
                        start,
                        end: start + "blocks? work()".len(),
                    },
                    strip_suspend,
                    strip_block,
                },
                description: "redundant call marker".to_owned(),
            }],
        )
    };
    let missing = plan(true, false).unwrap_err();
    assert!(missing.contains("cannot locate requested call-site acknowledgement marker"));
    let edits = plan(true, true).unwrap();
    assert_eq!(edits.len(), 1);
    assert_eq!(
        apply_edits(source, &edits).unwrap(),
        "machine caller() -> u64 { suspends? work() }\n"
    );
}

#[test]
fn callee_and_first_marker_anchors_preserve_intervening_comments() {
    let source = "machine caller() -> u64 { suspends? // keep\n    blocks? work() }\n";
    let callee = source.find("work()").unwrap();
    for start in [source.find("suspends?").unwrap(), callee] {
        let edits = plan_file_edits(
            source,
            &[RewriteCandidate {
                rule: RewriteRule::RedundantCallMarkers,
                target: RewriteTarget::CallMarker {
                    call_span: Span {
                        start,
                        end: callee + "work()".len(),
                    },
                    strip_suspend: true,
                    strip_block: true,
                },
                description: "remove both markers".to_owned(),
            }],
        )
        .unwrap();
        assert_eq!(edits.len(), 2);
        assert_eq!((edits[0].line, edits[1].line), (1, 2));
        assert_eq!(
            apply_edits(source, &edits).unwrap(),
            "machine caller() -> u64 { // keep\n    work() }\n"
        );
    }
}

#[test]
fn strips_only_requested_call_marker_and_preserves_the_other_marker() {
    let source = "\
machine caller() -> u64 {
    suspends? blocks? work()
}
";
    let call_start = source.find("work()").unwrap();
    let call_span = Span {
        start: call_start,
        end: call_start + 6,
    };
    let edits = plan_file_edits(
        source,
        &[RewriteCandidate {
            rule: RewriteRule::RedundantCallMarkers,
            target: RewriteTarget::CallMarker {
                call_span,
                strip_suspend: true,
                strip_block: false,
            },
            description: "redundant `suspends?` call marker".to_owned(),
        }],
    )
    .expect("plan call marker");
    let updated = apply_edits(source, &edits).expect("apply");
    assert_eq!(
        updated,
        "\
machine caller() -> u64 {
    blocks? work()
}
"
    );
}

#[test]
fn strips_opt_out_effect_clauses_and_refuses_guaranteed_bare_clauses() {
    let source = "\
machine helper(
    x: u64
) -> u64
    crashes? Trap
    blocks?
    suspends?
    invokes handler
{
    x
}
";
    let crashes_pos = source.find("crashes").unwrap();
    let blocks_pos = source.find("blocks").unwrap();
    let suspends_pos = source.find("suspends").unwrap();
    let invokes_pos = source.find("handler").unwrap();
    let edits = plan_file_edits(
        source,
        &[
            RewriteCandidate {
                rule: RewriteRule::RedundantEffectClauses,
                target: RewriteTarget::MachineCrashesOptOut {
                    keyword_span: Span {
                        start: crashes_pos,
                        end: crashes_pos + 7,
                    },
                },
                description: "redundant `crashes? Trap`".to_owned(),
            },
            RewriteCandidate {
                rule: RewriteRule::RedundantEffectClauses,
                target: RewriteTarget::MachineBlocksOptOut {
                    keyword_span: Span {
                        start: blocks_pos,
                        end: blocks_pos + 6,
                    },
                },
                description: "redundant `blocks?`".to_owned(),
            },
            RewriteCandidate {
                rule: RewriteRule::RedundantEffectClauses,
                target: RewriteTarget::MachineSuspendsOptOut {
                    keyword_span: Span {
                        start: suspends_pos,
                        end: suspends_pos + 8,
                    },
                },
                description: "redundant `suspends?`".to_owned(),
            },
            RewriteCandidate {
                rule: RewriteRule::RedundantInvokes,
                target: RewriteTarget::MachineInvokesClause {
                    clause_span: Span {
                        start: invokes_pos,
                        end: invokes_pos + 7,
                    },
                },
                description: "redundant `invokes handler`".to_owned(),
            },
        ],
    )
    .expect("plan clauses");
    let updated = apply_edits(source, &edits).expect("apply");
    assert_eq!(
        updated,
        "\
machine helper(
    x: u64
) -> u64
{
    x
}
"
    );

    // Guaranteed bare `blocks` (without `?`) must be refused.
    let guaranteed = "machine g() blocks { }\n";
    let blocks_keyword_offset = guaranteed.find("blocks").unwrap();
    let rewrite_error = plan_file_edits(
        guaranteed,
        &[RewriteCandidate {
            rule: RewriteRule::RedundantEffectClauses,
            target: RewriteTarget::MachineBlocksOptOut {
                keyword_span: Span {
                    start: blocks_keyword_offset,
                    end: blocks_keyword_offset + 6,
                },
            },
            description: "should refuse bare blocks".to_owned(),
        }],
    )
    .expect_err("must refuse guaranteed bare blocks");
    assert!(rewrite_error.contains("guaranteed"), "{rewrite_error}");
}

#[test]
fn removing_a_clause_keeps_the_next_stack_demand_intact() {
    for size in ["4_096", "0x1000", "0b1_0000", "0o10000", "4096"] {
        let source = format!(
            "public boundary trait Operations {{ machine read_count() reaches none crashes? Trap stack {size} bytes; }}"
        );
        let start = source.find("crashes").unwrap();
        let candidate = RewriteCandidate {
            rule: RewriteRule::RedundantEffectClauses,
            target: RewriteTarget::MachineCrashesOptOut {
                keyword_span: Span::new(start, start + "crashes".len()),
            },
            description: "remove redundant crash clause".to_owned(),
        };
        let edits = plan_file_edits(&source, &[candidate]).unwrap();
        assert_eq!(
            apply_edits(&source, &edits).unwrap(),
            source.replace("crashes? Trap ", "")
        );
    }
}

#[test]
fn crashes_and_invokes_clause_scanning_handles_comparisons_operands_and_stack_boundaries() {
    // 1. `<` in a `crashes?` proof fact must not swallow the machine body or following clauses,
    //    and a contextual word (`blocks`) in operand position (`blocks < 4u64`) stays inside the
    //    `crashes?` clause while `requires` and the machine body remain intact.
    let source = "\
machine guarded(
    blocks: u64
) -> u64
    crashes? Trap blocks < 4u64
    requires blocks <= 10u64
{
    blocks
}
machine untouched() -> u64 {
    1u64
}
";
    let crashes_pos = source.find("crashes").unwrap();
    let edits = plan_file_edits(
        source,
        &[RewriteCandidate {
            rule: RewriteRule::RedundantEffectClauses,
            target: RewriteTarget::MachineCrashesOptOut {
                keyword_span: Span {
                    start: crashes_pos,
                    end: crashes_pos + 7,
                },
            },
            description: "redundant `crashes? Trap blocks < 4u64`".to_owned(),
        }],
    )
    .expect("plan crashes clause with comparison and operand keyword");
    let updated = apply_edits(source, &edits).expect("apply crashes rewrite");
    assert_eq!(
        updated,
        "\
machine guarded(
    blocks: u64
) -> u64
    requires blocks <= 10u64
{
    blocks
}
machine untouched() -> u64 {
    1u64
}
"
    );

    // 2. Removing `crashes?` or `invokes handler` on a boundary requirement stops before
    //    `stack N bytes` instead of swallowing the stack clause.
    let boundary_source = "\
public boundary trait Ops {
    machine run(x: u64) -> u64
        reaches none
        crashes? Trap x < 10u64
        stack 4096 bytes;
    machine call()
        reaches none
        invokes handler
        stack 2048 bytes;
}
";
    let boundary_crashes_pos = boundary_source.find("crashes").unwrap();
    let boundary_invokes_pos = boundary_source.find("invokes").unwrap();
    let boundary_edits = plan_file_edits(
        boundary_source,
        &[
            RewriteCandidate {
                rule: RewriteRule::RedundantEffectClauses,
                target: RewriteTarget::MachineCrashesOptOut {
                    keyword_span: Span {
                        start: boundary_crashes_pos,
                        end: boundary_crashes_pos + 7,
                    },
                },
                description: "redundant `crashes?` before `stack 4096 bytes`".to_owned(),
            },
            RewriteCandidate {
                rule: RewriteRule::RedundantInvokes,
                target: RewriteTarget::MachineInvokesClause {
                    clause_span: Span {
                        start: boundary_invokes_pos,
                        end: boundary_invokes_pos + 7,
                    },
                },
                description: "redundant `invokes handler` before `stack 2048 bytes`".to_owned(),
            },
        ],
    )
    .expect("plan crashes and invokes before stack");
    let boundary_updated = apply_edits(boundary_source, &boundary_edits).expect("apply boundary");
    assert_eq!(
        boundary_updated,
        "\
public boundary trait Ops {
    machine run(x: u64) -> u64
        reaches none
        stack 4096 bytes;
    machine call()
        reaches none
        stack 2048 bytes;
}
"
    );

    // 3. A `crashes?` fact containing `<` directly before `{` must not eat the body.
    let direct_body_source = "\
machine check(x: u64) -> u64
    crashes? Trap x < 10u64
{
    x
}
";
    let direct_pos = direct_body_source.find("crashes").unwrap();
    let direct_edits = plan_file_edits(
        direct_body_source,
        &[RewriteCandidate {
            rule: RewriteRule::RedundantEffectClauses,
            target: RewriteTarget::MachineCrashesOptOut {
                keyword_span: Span {
                    start: direct_pos,
                    end: direct_pos + 7,
                },
            },
            description: "redundant `crashes?` before body".to_owned(),
        }],
    )
    .expect("plan crashes before body");
    assert_eq!(
        apply_edits(direct_body_source, &direct_edits).expect("apply direct body"),
        "\
machine check(x: u64) -> u64
{
    x
}
"
    );

    // 3. A real following `blocks?` clause still terminates `crashes?` cleanly.
    let adjacent_source = "\
machine check(x: u64) -> u64
    crashes? Trap x < 10u64
    blocks?
{
    x
}
";
    let adjacent_crashes_pos = adjacent_source.find("crashes").unwrap();
    let adjacent_edits = plan_file_edits(
        adjacent_source,
        &[RewriteCandidate {
            rule: RewriteRule::RedundantEffectClauses,
            target: RewriteTarget::MachineCrashesOptOut {
                keyword_span: Span {
                    start: adjacent_crashes_pos,
                    end: adjacent_crashes_pos + 7,
                },
            },
            description: "redundant `crashes?` before `blocks?`".to_owned(),
        }],
    )
    .expect("plan crashes before blocks?");
    assert_eq!(
        apply_edits(adjacent_source, &adjacent_edits).expect("apply adjacent"),
        "\
machine check(x: u64) -> u64
    blocks?
{
    x
}
"
    );
}

#[cfg(unix)]
#[test]
fn transaction_replaces_only_the_selected_name_and_preserves_permissions() {
    use std::os::unix::fs::PermissionsExt;

    let directory = temp_dir("replace");
    std::fs::create_dir_all(&directory).unwrap();
    let path = directory.join("main.omg");
    let other_name = directory.join("other.omg");
    let original = b"machine example() terminates? { }\n";
    let replacement = "machine example() { }\n";
    std::fs::write(&path, original).unwrap();
    std::fs::set_permissions(&path, std::fs::Permissions::from_mode(0o640)).unwrap();
    std::fs::hard_link(&path, &other_name).unwrap();

    commit_file_edits(
        &directory,
        &[FileRewriteCommit {
            path: path.clone(),
            original_bytes: original.to_vec(),
            updated_text: replacement.to_owned(),
        }],
    )
    .unwrap();

    assert_eq!(std::fs::read(&other_name).unwrap(), original);
    assert_eq!(std::fs::read_to_string(&path).unwrap(), replacement);
    let permissions = std::fs::metadata(&path).unwrap().permissions();
    assert_eq!(permissions.mode() & 0o777, 0o640);
    assert_eq!(std::fs::read_dir(&directory).unwrap().count(), 2);
    std::fs::remove_dir_all(directory).unwrap();
}

#[test]
fn transaction_refuses_changed_bytes_and_requires_exact_eof() {
    let directory = temp_dir("exact_contents");
    std::fs::create_dir_all(&directory).unwrap();
    let path = directory.join("main.omg");
    let mut edit = FileRewriteCommit {
        path: path.clone(),
        original_bytes: vec![b'a'; 8192],
        updated_text: "replacement".to_owned(),
    };
    let mut same_length = edit.original_bytes.clone();
    same_length[8191] = b'b';
    for current in [same_length, vec![b'a'; 8191], vec![b'a'; 8193], Vec::new()] {
        std::fs::write(&path, &current).unwrap();
        let error = commit_file_edits(&directory, std::slice::from_ref(&edit)).unwrap_err();
        assert!(error.contains("concurrent edit"), "{error}");
        assert_eq!(std::fs::read(&path).unwrap(), current);
        assert!(pending_recovery_journal(&directory).is_none());
    }
    std::fs::remove_file(&path).unwrap();
    assert!(commit_file_edits(&directory, std::slice::from_ref(&edit)).is_err());
    assert!(!path.exists());
    assert!(pending_recovery_journal(&directory).is_none());

    for size in [0, 8192, 16385] {
        edit.original_bytes.resize(size, b'a');
        std::fs::write(&path, &edit.original_bytes).unwrap();
        commit_file_edits(&directory, std::slice::from_ref(&edit)).unwrap();
        assert_eq!(std::fs::read_to_string(&path).unwrap(), edit.updated_text);
        assert!(pending_recovery_journal(&directory).is_none());
    }
    std::fs::remove_dir_all(directory).unwrap();
}

#[test]
fn transaction_detects_concurrent_edits_and_recovers_interrupted_journals() {
    let dir = temp_dir("txn");
    std::fs::create_dir_all(&dir).unwrap();
    let file = dir.join("main.omg");
    std::fs::write(&file, "machine a() terminates? { }\n").unwrap();

    // Concurrent external modification must be refused without overwriting.
    let concurrent_edit_error = commit_file_edits(
        &dir,
        &[FileRewriteCommit {
            path: file.clone(),
            original_bytes: b"machine stale() { }\n".to_vec(),
            updated_text: "machine a() { }\n".to_owned(),
        }],
    )
    .expect_err("concurrent edit must fail");
    assert!(
        concurrent_edit_error.contains("concurrent edit"),
        "{concurrent_edit_error}"
    );
    assert_eq!(
        std::fs::read_to_string(&file).unwrap(),
        "machine a() terminates? { }\n"
    );

    // Valid transactional commit succeeds and removes recovery journal.
    commit_file_edits(
        &dir,
        &[FileRewriteCommit {
            path: file.clone(),
            original_bytes: b"machine a() terminates? { }\n".to_vec(),
            updated_text: "machine a() { }\n".to_owned(),
        }],
    )
    .expect("clean commit");
    assert_eq!(std::fs::read_to_string(&file).unwrap(), "machine a() { }\n");
    assert!(pending_recovery_journal(&dir).is_none());

    // Simulate an interrupted recovery journal: blocks new commits until rolled back.
    let journal = dir.join(".omega-rewrite-recovery");
    std::fs::create_dir_all(&journal).unwrap();
    std::fs::write(
        journal.join("backup_000000.orig"),
        b"machine restored() { }\n",
    )
    .unwrap();
    std::fs::write(
        journal.join("manifest.txt"),
        format!("backup_000000.orig\t{}\n", file.display()),
    )
    .unwrap();

    let blocked = commit_file_edits(
        &dir,
        &[FileRewriteCommit {
            path: file.clone(),
            original_bytes: b"machine a() { }\n".to_vec(),
            updated_text: "machine b() { }\n".to_owned(),
        }],
    )
    .expect_err("pending journal must block new rewrites");
    assert!(blocked.contains("recovery journal"), "{blocked}");

    let restored = rollback_recovery_journal(&dir).expect("rollback journal");
    assert_eq!(restored, 1);
    assert_eq!(
        std::fs::read_to_string(&file).unwrap(),
        "machine restored() { }\n"
    );
    assert!(pending_recovery_journal(&dir).is_none());

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn transaction_rejects_control_char_paths_and_corrupted_manifest_entries() {
    let dir = temp_dir("txn_manifest_guard");
    std::fs::create_dir_all(&dir).unwrap();

    // Target path containing a tab delimiter must be rejected before creating a journal.
    let bad_path = dir.join("bad\tname.omg");
    let path_error = commit_file_edits(
        &dir,
        &[FileRewriteCommit {
            path: bad_path,
            original_bytes: b"machine a() { }\n".to_vec(),
            updated_text: "machine a() { }\n".to_owned(),
        }],
    )
    .expect_err("control-character target path must fail");
    assert!(path_error.contains("control or delimiter"), "{path_error}");
    assert!(pending_recovery_journal(&dir).is_none());

    // Rollback must reject path-traversal backup names and empty targets.
    let journal = dir.join(".omega-rewrite-recovery");
    std::fs::create_dir_all(&journal).unwrap();
    let target = dir.join("main.omg");
    std::fs::write(&target, "machine a() { }\n").unwrap();

    for bad_manifest in [
        format!("../escape.orig\t{}\n", target.display()),
        format!("sub/backup.orig\t{}\n", target.display()),
        "backup_000000.orig\t\n".to_owned(),
        "missing_tab_line\n".to_owned(),
    ] {
        std::fs::write(journal.join("manifest.txt"), bad_manifest).unwrap();
        let rollback_error = rollback_recovery_journal(&dir)
            .expect_err("corrupted or unsafe manifest entry must fail rollback");
        assert!(
            rollback_error.contains("corrupted rewrite recovery manifest"),
            "{rollback_error}"
        );
    }

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn plans_multiple_call_markers_sorted_and_unsorted_and_commits_multi_file_batch() {
    let source = "\
machine caller() -> u64 {
    let a: u64 = suspends? blocks? first();
    let b: u64 = blocks? second();
    a + b
}
";
    let first_start = source.find("first()").unwrap();
    let second_start = source.find("second()").unwrap();
    // A duplicate and out-of-order candidates must still yield one ordered edit per marker.
    let edits = plan_file_edits(
        source,
        &[
            RewriteCandidate {
                rule: RewriteRule::RedundantCallMarkers,
                target: RewriteTarget::CallMarker {
                    call_span: Span {
                        start: second_start,
                        end: second_start + 8,
                    },
                    strip_suspend: false,
                    strip_block: true,
                },
                description: "strip second".to_owned(),
            },
            RewriteCandidate {
                rule: RewriteRule::RedundantCallMarkers,
                target: RewriteTarget::CallMarker {
                    call_span: Span {
                        start: first_start,
                        end: first_start + 7,
                    },
                    strip_suspend: true,
                    strip_block: true,
                },
                description: "strip first".to_owned(),
            },
            RewriteCandidate {
                rule: RewriteRule::RedundantCallMarkers,
                target: RewriteTarget::CallMarker {
                    call_span: Span {
                        start: second_start,
                        end: second_start + 8,
                    },
                    strip_suspend: false,
                    strip_block: true,
                },
                description: "strip second".to_owned(),
            },
        ],
    )
    .expect("plan multiple call markers");
    assert_eq!(edits.len(), 3);
    let updated = apply_edits(source, &edits).expect("apply");
    assert_eq!(
        updated,
        "\
machine caller() -> u64 {
    let a: u64 = first();
    let b: u64 = second();
    a + b
}
"
    );

    // Multi-file transactional commit + multi-file rollback journal restore.
    let dir = temp_dir("txn_multi");
    std::fs::create_dir_all(&dir).unwrap();
    let file_a = dir.join("a.omg");
    let file_b = dir.join("b.omg");
    std::fs::write(&file_a, "machine a() terminates? { }\n").unwrap();
    std::fs::write(&file_b, "machine b() blocks? { }\n").unwrap();
    commit_file_edits(
        &dir,
        &[
            FileRewriteCommit {
                path: file_a.clone(),
                original_bytes: b"machine a() terminates? { }\n".to_vec(),
                updated_text: "machine a() { }\n".to_owned(),
            },
            FileRewriteCommit {
                path: file_b.clone(),
                original_bytes: b"machine b() blocks? { }\n".to_vec(),
                updated_text: "machine b() { }\n".to_owned(),
            },
        ],
    )
    .expect("multi-file commit");
    assert_eq!(
        std::fs::read_to_string(&file_a).unwrap(),
        "machine a() { }\n"
    );
    assert_eq!(
        std::fs::read_to_string(&file_b).unwrap(),
        "machine b() { }\n"
    );

    let journal = dir.join(".omega-rewrite-recovery");
    std::fs::create_dir_all(&journal).unwrap();
    std::fs::write(journal.join("backup_000000.orig"), b"orig a\n").unwrap();
    std::fs::write(journal.join("backup_000001.orig"), b"orig b\n").unwrap();
    std::fs::write(
        journal.join("manifest.txt"),
        format!(
            "backup_000000.orig\t{}\nbackup_000001.orig\t{}\n",
            file_a.display(),
            file_b.display()
        ),
    )
    .unwrap();
    assert_eq!(rollback_recovery_journal(&dir).unwrap(), 2);
    assert_eq!(std::fs::read_to_string(&file_a).unwrap(), "orig a\n");
    assert_eq!(std::fs::read_to_string(&file_b).unwrap(), "orig b\n");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn transaction_enforces_root_containment_duplicate_rejection_and_atomic_rollback_validation() {
    let base = temp_dir("txn_containment");
    let root = base.join("project");
    std::fs::create_dir_all(&root).unwrap();
    let outside = base.join("outside.omg");
    std::fs::write(&outside, "machine outside() { }\n").unwrap();
    let inside = root.join("inside.omg");
    std::fs::write(&inside, "machine inside() { }\n").unwrap();

    // Commit targeting a file outside `root` must fail before creating any journal.
    let escape_error = commit_file_edits(
        &root,
        &[FileRewriteCommit {
            path: outside.clone(),
            original_bytes: b"machine outside() { }\n".to_vec(),
            updated_text: "machine hijacked() { }\n".to_owned(),
        }],
    )
    .expect_err("commit outside root must fail");
    assert!(
        escape_error.contains("escapes writable root"),
        "{escape_error}"
    );
    assert!(pending_recovery_journal(&root).is_none());
    assert_eq!(
        std::fs::read_to_string(&outside).unwrap(),
        "machine outside() { }\n"
    );

    // Duplicate target paths in one batch must fail before touching disk.
    let duplicate_error = commit_file_edits(
        &root,
        &[
            FileRewriteCommit {
                path: inside.clone(),
                original_bytes: b"machine inside() { }\n".to_vec(),
                updated_text: "machine first() { }\n".to_owned(),
            },
            FileRewriteCommit {
                path: inside.clone(),
                original_bytes: b"machine inside() { }\n".to_vec(),
                updated_text: "machine second() { }\n".to_owned(),
            },
        ],
    )
    .expect_err("duplicate target must fail");
    assert!(
        duplicate_error.contains("duplicate rewrite target"),
        "{duplicate_error}"
    );
    assert!(pending_recovery_journal(&root).is_none());
    assert_eq!(
        std::fs::read_to_string(&inside).unwrap(),
        "machine inside() { }\n"
    );

    // Rollback must validate EVERY entry before mutating ANY file on disk:
    // entry 0 is valid (`inside.omg`), entry 1 escapes `root` (`outside.omg`).
    let journal = root.join(".omega-rewrite-recovery");
    std::fs::create_dir_all(&journal).unwrap();
    std::fs::write(
        journal.join("backup_000000.orig"),
        b"mutated by partial rollback\n",
    )
    .unwrap();
    std::fs::write(journal.join("backup_000001.orig"), b"pwned outside\n").unwrap();
    std::fs::write(
        journal.join("manifest.txt"),
        format!(
            "backup_000000.orig\t{}\nbackup_000001.orig\t{}\n",
            inside.display(),
            outside.display()
        ),
    )
    .unwrap();
    let rollback_escape_error = rollback_recovery_journal(&root)
        .expect_err("rollback targeting path outside root must fail");
    assert!(
        rollback_escape_error.contains("escapes writable root"),
        "{rollback_escape_error}"
    );
    // Neither `inside` nor `outside` may be touched when any manifest entry fails validation.
    assert_eq!(
        std::fs::read_to_string(&inside).unwrap(),
        "machine inside() { }\n"
    );
    assert_eq!(
        std::fs::read_to_string(&outside).unwrap(),
        "machine outside() { }\n"
    );

    // Missing backup in a later entry must also abort before mutating entry 0.
    let second = root.join("second.omg");
    std::fs::write(&second, "machine second() { }\n").unwrap();
    std::fs::write(
        journal.join("manifest.txt"),
        format!(
            "backup_000000.orig\t{}\nbackup_missing.orig\t{}\n",
            inside.display(),
            second.display()
        ),
    )
    .unwrap();
    assert!(rollback_recovery_journal(&root).is_err());
    assert_eq!(
        std::fs::read_to_string(&inside).unwrap(),
        "machine inside() { }\n"
    );

    #[cfg(unix)]
    {
        let link = root.join("escape_link.omg");
        std::os::unix::fs::symlink(&outside, &link).unwrap();
        std::fs::write(
            journal.join("manifest.txt"),
            format!("backup_000000.orig\t{}\n", link.display()),
        )
        .unwrap();
        let symlink_error = rollback_recovery_journal(&root)
            .expect_err("rollback must refuse symbolic link targets");
        assert!(symlink_error.contains("symbolic link"), "{symlink_error}");
        assert_eq!(
            std::fs::read_to_string(&outside).unwrap(),
            "machine outside() { }\n"
        );
    }

    let _ = std::fs::remove_dir_all(&base);
}

#[test]
fn recovery_requires_complete_line_endings_and_all_backup_bytes_before_writing() {
    let root = temp_dir("txn_recovery_rows");
    let journal = root.join(".omega-rewrite-recovery");
    std::fs::create_dir_all(&journal).unwrap();
    let manifest = journal.join("manifest.txt");
    std::fs::create_dir(root.join("src")).unwrap();
    let targets = ["single.omg", "empty.omg", "src/last.omg"];
    for target in targets {
        std::fs::write(root.join(target), b"current").unwrap();
    }
    std::fs::write(journal.join("one"), b"original\n").unwrap();
    std::fs::write(journal.join("two"), b"").unwrap();
    let last_bytes = [0x42; 8193];
    std::fs::write(journal.join("end"), last_bytes).unwrap();
    let interrupted = "one\tsingle.omg\r\n\r\ntwo\tempty.omg\nend\tsrc/last.omg\r";
    std::fs::write(&manifest, interrupted).unwrap();
    let error = rollback_recovery_journal(&root).expect_err("bare CR in final path");
    assert!(
        error.contains("corrupted rewrite recovery manifest entry"),
        "{error}"
    );
    let check_unchanged = || {
        assert!(manifest.exists());
        for target in targets {
            assert_eq!(std::fs::read(root.join(target)).unwrap(), b"current");
        }
    };
    check_unchanged();

    for (rows, reason) in [
        ("one\tsingle.omg\none\tempty.omg", "duplicate backup"),
        ("one\tsingle.omg\ntwo\t./single.omg", "duplicate target"),
    ] {
        std::fs::write(&manifest, rows).unwrap();
        let error = rollback_recovery_journal(&root).expect_err("duplicate manifest row");
        assert!(error.contains(reason), "{error}");
        check_unchanged();
    }

    std::fs::write(&manifest, interrupted.strip_suffix('\r').unwrap()).unwrap();
    std::fs::remove_file(journal.join("end")).unwrap();
    let error = rollback_recovery_journal(&root).expect_err("last backup missing");
    assert!(
        error.contains("cannot read rewrite recovery backup"),
        "{error}"
    );
    check_unchanged();

    std::fs::write(journal.join("end"), last_bytes).unwrap();
    assert_eq!(rollback_recovery_journal(&root).unwrap(), targets.len());
    assert_eq!(
        std::fs::read(root.join("single.omg")).unwrap(),
        b"original\n"
    );
    assert!(std::fs::read(root.join("empty.omg")).unwrap().is_empty());
    assert_eq!(
        std::fs::read(root.join("src/last.omg")).unwrap(),
        last_bytes
    );
    assert!(!journal.exists());
    std::fs::remove_dir_all(root).unwrap();
}

#[test]
fn transaction_rejects_empty_manifest_and_non_directory_or_symlinked_recovery_journals() {
    let base = temp_dir("txn_journal_hardening");
    let root = base.join("project");
    std::fs::create_dir_all(&root).unwrap();
    let target = root.join("main.omg");
    std::fs::write(&target, "machine current() { }\n").unwrap();

    // Empty / blank-line manifest must fail rollback without deleting backups.
    let journal = root.join(".omega-rewrite-recovery");
    std::fs::create_dir_all(&journal).unwrap();
    let backup = journal.join("backup_000000.orig");
    std::fs::write(&backup, b"machine preserved_backup() { }\n").unwrap();
    for empty_manifest in ["", "\n\n"] {
        std::fs::write(journal.join("manifest.txt"), empty_manifest).unwrap();
        let error = rollback_recovery_journal(&root)
            .expect_err("empty recovery manifest must fail rollback");
        assert!(error.contains("contains no entries"), "{error}");
        assert!(backup.exists(), "backup must remain intact after refusal");
    }
    std::fs::remove_dir_all(&journal).unwrap();

    // Regular file at `.omega-rewrite-recovery` must be detected and refused.
    std::fs::write(&journal, b"not a directory").unwrap();
    assert_eq!(pending_recovery_journal(&root), Some(journal.clone()));
    let file_error = rollback_recovery_journal(&root)
        .expect_err("non-directory recovery journal must be refused");
    assert!(
        file_error.contains("must be a directory and not a symbolic link"),
        "{file_error}"
    );
    std::fs::remove_file(&journal).unwrap();

    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;

        // Dangling symlink at `.omega-rewrite-recovery` must still be detected and refused.
        symlink(base.join("missing_journal"), &journal).unwrap();
        assert_eq!(pending_recovery_journal(&root), Some(journal.clone()));
        let dangling_error = rollback_recovery_journal(&root)
            .expect_err("dangling symlink recovery journal must be refused");
        assert!(
            dangling_error.contains("must be a directory and not a symbolic link"),
            "{dangling_error}"
        );
        std::fs::remove_file(&journal).unwrap();

        // Symlink to an external directory with a valid-looking manifest must be refused
        // without restoring from or deleting the external directory.
        let external_journal = base.join("external_journal");
        std::fs::create_dir_all(&external_journal).unwrap();
        std::fs::write(
            external_journal.join("backup_000000.orig"),
            b"machine hijacked() { }\n",
        )
        .unwrap();
        std::fs::write(
            external_journal.join("manifest.txt"),
            format!("backup_000000.orig\t{}\n", target.display()),
        )
        .unwrap();
        symlink(&external_journal, &journal).unwrap();
        assert_eq!(pending_recovery_journal(&root), Some(journal.clone()));
        let symlink_error = rollback_recovery_journal(&root)
            .expect_err("symlinked recovery journal must be refused");
        assert!(
            symlink_error.contains("must be a directory and not a symbolic link"),
            "{symlink_error}"
        );
        assert_eq!(
            std::fs::read_to_string(&target).unwrap(),
            "machine current() { }\n"
        );
        assert!(
            external_journal.join("manifest.txt").exists(),
            "external directory must not be removed"
        );
        std::fs::remove_file(&journal).unwrap();
    }

    let _ = std::fs::remove_dir_all(&base);
}

#[test]
fn coordinates_same_line_clause_deletions_without_conflict_or_blank_lines() {
    // 1. Multiple clauses alone on an indented continuation line delete the whole line
    //    instead of failing with overlapping separator whitespace or leaving a blank line.
    let standalone_group = "\
machine f()
    suspends? blocks? terminates?
{
}
";
    let suspends_pos = standalone_group.find("suspends").unwrap();
    let blocks_pos = standalone_group.find("blocks").unwrap();
    let machine_pos = standalone_group.find("machine f").unwrap();
    let edits = plan_file_edits(
        standalone_group,
        &[
            RewriteCandidate {
                rule: RewriteRule::RedundantEffectClauses,
                target: RewriteTarget::MachineBlocksOptOut {
                    keyword_span: Span {
                        start: blocks_pos,
                        end: blocks_pos + 6,
                    },
                },
                description: "redundant `blocks?`".to_owned(),
            },
            RewriteCandidate {
                rule: RewriteRule::RedundantEffectClauses,
                target: RewriteTarget::MachineSuspendsOptOut {
                    keyword_span: Span {
                        start: suspends_pos,
                        end: suspends_pos + 8,
                    },
                },
                description: "redundant `suspends?`".to_owned(),
            },
            RewriteCandidate {
                rule: RewriteRule::RedundantTerminates,
                target: RewriteTarget::MachineTerminatesOptOut {
                    machine_span: Span {
                        start: machine_pos,
                        end: machine_pos + 9,
                    },
                },
                description: "redundant `terminates?`".to_owned(),
            },
        ],
    )
    .expect("same-line clause group must plan without conflict");
    assert_eq!(edits.len(), 3);
    assert_eq!(
        apply_edits(standalone_group, &edits).expect("apply standalone group"),
        "machine f()\n{\n}\n"
    );

    // 2. Indented same-line clauses followed by a trailing comment preserve indentation and comment.
    let with_comment = "\
machine f()
    suspends? blocks? // keep note
{
}
";
    let suspends_pos = with_comment.find("suspends").unwrap();
    let blocks_pos = with_comment.find("blocks").unwrap();
    let comment_edits = plan_file_edits(
        with_comment,
        &[
            RewriteCandidate {
                rule: RewriteRule::RedundantEffectClauses,
                target: RewriteTarget::MachineSuspendsOptOut {
                    keyword_span: Span {
                        start: suspends_pos,
                        end: suspends_pos + 8,
                    },
                },
                description: "redundant `suspends?`".to_owned(),
            },
            RewriteCandidate {
                rule: RewriteRule::RedundantEffectClauses,
                target: RewriteTarget::MachineBlocksOptOut {
                    keyword_span: Span {
                        start: blocks_pos,
                        end: blocks_pos + 6,
                    },
                },
                description: "redundant `blocks?`".to_owned(),
            },
        ],
    )
    .expect("same-line clauses before comment must plan cleanly");
    assert_eq!(
        apply_edits(with_comment, &comment_edits).expect("apply with comment"),
        "\
machine f()
    // keep note
{
}
"
    );

    // 3. Two removed clauses separated by a kept clause or block comment keep the middle content.
    let split_line = "\
machine f(x: u64)
    suspends? requires x > 0 blocks?
{
}
";
    let suspends_pos = split_line.find("suspends").unwrap();
    let blocks_pos = split_line.find("blocks").unwrap();
    let split_edits = plan_file_edits(
        split_line,
        &[
            RewriteCandidate {
                rule: RewriteRule::RedundantEffectClauses,
                target: RewriteTarget::MachineSuspendsOptOut {
                    keyword_span: Span {
                        start: suspends_pos,
                        end: suspends_pos + 8,
                    },
                },
                description: "redundant `suspends?`".to_owned(),
            },
            RewriteCandidate {
                rule: RewriteRule::RedundantEffectClauses,
                target: RewriteTarget::MachineBlocksOptOut {
                    keyword_span: Span {
                        start: blocks_pos,
                        end: blocks_pos + 6,
                    },
                },
                description: "redundant `blocks?`".to_owned(),
            },
        ],
    )
    .expect("split same-line clauses must plan cleanly");
    assert_eq!(
        apply_edits(split_line, &split_edits).expect("apply split line"),
        "\
machine f(x: u64)
    requires x > 0
{
}
"
    );

    // 4. Inline header clauses combined with a same-line call marker in the body.
    let single_line = "machine f() suspends? blocks? { suspends? work(); }\n";
    let header_suspends = single_line.find("suspends").unwrap();
    let header_blocks = single_line.find("blocks").unwrap();
    let call_pos = single_line.find("work()").unwrap();
    let single_line_edits = plan_file_edits(
        single_line,
        &[
            RewriteCandidate {
                rule: RewriteRule::RedundantEffectClauses,
                target: RewriteTarget::MachineSuspendsOptOut {
                    keyword_span: Span {
                        start: header_suspends,
                        end: header_suspends + 8,
                    },
                },
                description: "redundant `suspends?`".to_owned(),
            },
            RewriteCandidate {
                rule: RewriteRule::RedundantEffectClauses,
                target: RewriteTarget::MachineBlocksOptOut {
                    keyword_span: Span {
                        start: header_blocks,
                        end: header_blocks + 6,
                    },
                },
                description: "redundant `blocks?`".to_owned(),
            },
            RewriteCandidate {
                rule: RewriteRule::RedundantCallMarkers,
                target: RewriteTarget::CallMarker {
                    call_span: Span {
                        start: call_pos,
                        end: call_pos + 6,
                    },
                    strip_suspend: true,
                    strip_block: false,
                },
                description: "redundant call `suspends?`".to_owned(),
            },
        ],
    )
    .expect("inline header clauses and call marker must plan cleanly");
    assert_eq!(
        apply_edits(single_line, &single_line_edits).expect("apply single line"),
        "machine f() { work(); }\n"
    );

    // 5. Negative twin: overlapping raw clause spans are still rejected, and a guaranteed
    //    clause on the same line as an opt-out is still refused.
    let overlapping = "machine f(blocks: u64)\n    crashes? Trap blocks < 1u64\n{\n}\n";
    let crashes_pos = overlapping.find("crashes").unwrap();
    let inner_blocks_pos = overlapping.rfind("blocks").unwrap();
    let overlap_error = plan_file_edits(
        overlapping,
        &[
            RewriteCandidate {
                rule: RewriteRule::RedundantEffectClauses,
                target: RewriteTarget::MachineCrashesOptOut {
                    keyword_span: Span {
                        start: crashes_pos,
                        end: crashes_pos + 7,
                    },
                },
                description: "redundant `crashes?`".to_owned(),
            },
            RewriteCandidate {
                rule: RewriteRule::RedundantEffectClauses,
                target: RewriteTarget::MachineBlocksOptOut {
                    keyword_span: Span {
                        start: inner_blocks_pos,
                        end: inner_blocks_pos + 6,
                    },
                },
                description: "bogus guaranteed blocks".to_owned(),
            },
        ],
    )
    .expect_err("guaranteed operand inside crashes? must be refused");
    assert!(overlap_error.contains("guaranteed"), "{overlap_error}");
}

#[test]
fn rollback_rejects_trailing_dot_and_separator_targets_and_restores_missing_root_file() {
    let base = temp_dir("txn_missing_target");
    let root = base.join("project");
    std::fs::create_dir_all(root.join("sub")).unwrap();
    let journal = root.join(".omega-rewrite-recovery");
    std::fs::create_dir_all(&journal).unwrap();
    std::fs::write(
        journal.join("backup_000000.orig"),
        b"machine restored() { }\n",
    )
    .unwrap();

    // Missing target ending in `/.` or `/` must be rejected instead of synthesizing
    // a bogus child filename under a directory.
    let sub_dir = root.join("sub");
    for bad_target in [
        format!("{}/missing/.", sub_dir.display()),
        format!("{}/missing/", sub_dir.display()),
    ] {
        std::fs::write(
            journal.join("manifest.txt"),
            format!("backup_000000.orig\t{bad_target}\n"),
        )
        .unwrap();
        let error = rollback_recovery_journal(&root)
            .expect_err("non-normal missing rollback target must fail");
        assert!(
            error.contains("must end in a normal file name"),
            "bad_target={bad_target} error={error}"
        );
    }

    // Bare relative filename in a rollback manifest resolves inside `root`, not ambient CWD.
    std::fs::write(
        journal.join("manifest.txt"),
        "backup_000000.orig\trestored.omg\n",
    )
    .unwrap();
    assert_eq!(rollback_recovery_journal(&root).unwrap(), 1);
    assert_eq!(
        std::fs::read_to_string(root.join("restored.omg")).unwrap(),
        "machine restored() { }\n"
    );
    assert!(pending_recovery_journal(&root).is_none());

    let _ = std::fs::remove_dir_all(&base);
}

#[cfg(unix)]
#[test]
fn transaction_rejects_fifos_without_blocking_and_retries_past_staging_symlinks() {
    let base = temp_dir("txn_fifo_and_staging");
    let root = base.join("project");
    std::fs::create_dir_all(&root).unwrap();

    // Named pipe target must be rejected immediately without blocking on open.
    let fifo_target = root.join("pipe.omg");
    let status = std::process::Command::new("mkfifo")
        .arg(&fifo_target)
        .status()
        .unwrap();
    assert!(status.success());
    let target_error = commit_file_edits(
        &root,
        &[FileRewriteCommit {
            path: fifo_target.clone(),
            original_bytes: Vec::new(),
            updated_text: "machine m() { }\n".to_owned(),
        }],
    )
    .expect_err("FIFO rewrite target must be refused");
    assert!(
        target_error.contains("not a regular file"),
        "unexpected FIFO target error: {target_error}"
    );
    let _ = std::fs::remove_file(&fifo_target);

    // Named pipe backup in a recovery journal must also be rejected without blocking.
    let journal = root.join(".omega-rewrite-recovery");
    std::fs::create_dir_all(&journal).unwrap();
    let fifo_backup = journal.join("backup_000000.orig");
    let status = std::process::Command::new("mkfifo")
        .arg(&fifo_backup)
        .status()
        .unwrap();
    assert!(status.success());
    std::fs::write(
        journal.join("manifest.txt"),
        "backup_000000.orig\trestored.omg\n",
    )
    .unwrap();
    let backup_error =
        rollback_recovery_journal(&root).expect_err("FIFO recovery backup must be refused");
    assert!(
        backup_error.contains("not a regular file"),
        "unexpected FIFO backup error: {backup_error}"
    );
    let _ = std::fs::remove_dir_all(&journal);

    // Preexisting staging regular files and symlinks must be skipped without touching symlink targets.
    let victim = base.join("victim.omg");
    std::fs::write(&victim, "machine victim() { }\n").unwrap();
    let target = root.join("main.omg");
    let original = "machine main() -> u64 terminates? { 1 }\n";
    let updated = "machine main() -> u64 { 1 }\n";
    std::fs::write(&target, original).unwrap();
    let pid = std::process::id();
    let next_seq = super::transaction::TEMP_FILE_COUNTER.load(Ordering::Relaxed);
    for offset in 0..8u64 {
        let colliding = root.join(format!(".omega-rewrite-tmp-{pid}-{}", next_seq + offset));
        if offset % 2 == 0 {
            std::fs::write(&colliding, b"stale").unwrap();
        } else {
            std::os::unix::fs::symlink(&victim, &colliding).unwrap();
        }
    }
    commit_file_edits(
        &root,
        &[FileRewriteCommit {
            path: target.clone(),
            original_bytes: original.as_bytes().to_vec(),
            updated_text: updated.to_owned(),
        }],
    )
    .expect("commit must retry past colliding staging files and symlinks");
    assert_eq!(std::fs::read_to_string(&target).unwrap(), updated);
    assert_eq!(
        std::fs::read_to_string(&victim).unwrap(),
        "machine victim() { }\n"
    );

    let _ = std::fs::remove_dir_all(&base);
}
