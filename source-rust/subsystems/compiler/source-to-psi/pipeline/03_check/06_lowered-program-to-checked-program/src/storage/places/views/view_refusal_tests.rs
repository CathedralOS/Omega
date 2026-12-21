// Positive and negative twins for indirect reference backing, runtime-indexed view arrays, and byte-predicate refusal classification.

use crate::RouteVerdict;

fn judge_source(source: &str) -> RouteVerdict {
    crate::judge(crate::test_pipeline::lower_source_with_core_checked(
        source, None,
    ))
    .expect("checker must return a route verdict")
}

fn judge_with_byte_observation(source: &str) -> RouteVerdict {
    crate::test_pipeline::judge_with_byte_observation(source)
}

#[test]
fn indirect_reference_backing_supports_subslice_and_write_and_refuses_access_escalation() {
    let shared_subslice = r#"
data Holder<'a> { bytes: @'a [u8; 4]; }
machine slice_head(holder: @Holder) -> u8 {
    let view: @[u8] = @holder.bytes[0..2];
    view[0]
}
"#;
    let verdict = judge_source(shared_subslice);
    assert!(
        matches!(verdict, RouteVerdict::Accepted(_)),
        "expected shared subslice through reference field to be accepted: {verdict:?}"
    );

    let mutable_write = r#"
data MutHolder<'a> { bytes: @'a mutable [u8; 4]; }
machine write_head(holder: @mutable MutHolder) -> u8 {
    let view: @mutable [u8] = @mutable holder.bytes[0..2];
    view[0] = 7u8;
    view[0]
}
"#;
    let verdict = judge_source(mutable_write);
    assert!(
        matches!(verdict, RouteVerdict::Accepted(_)),
        "expected mutable subslice write through mutable reference field to be accepted: {verdict:?}"
    );

    // Negative twin: a shared reference field cannot supply a mutable subslice.
    let escalated = r#"
data Holder<'a> { bytes: @'a [u8; 4]; }
machine write_head(holder: @mutable Holder) {
    let view: @mutable [u8] = @mutable holder.bytes[0..2];
    view[0] = 7u8;
}
"#;
    let verdict = judge_source(escalated);
    assert!(
        matches!(verdict, RouteVerdict::Rejected { .. }),
        "expected access escalation through shared reference field to be rejected, not fallback: {verdict:?}"
    );
}

#[test]
fn runtime_indexed_fixed_array_of_views_supports_subslice_and_invalidates_backing() {
    // Negative twin: writing through a runtime-indexed bucket view must retire
    // a fact proved about either element's backing buffer.
    let stale_fact = r#"
data MutBucket<'a> { bytes: @'a mutable [u8]; }
machine need_one(v: u8) requires v == 1u8 {}
machine write_then_assume(i: u64) requires i < 2 {
    mutable left: [u8; 2] = [1u8, 2u8];
    mutable right: [u8; 2] = [1u8, 3u8];
    mutable buckets: [MutBucket; 2] = [
        MutBucket { bytes: @mutable left[..] },
        MutBucket { bytes: @mutable right[..] }
    ];
    buckets[i].bytes[0] = 9u8;
    need_one(left[0]);
}
"#;
    let verdict = judge_source(stale_fact);
    assert!(
        matches!(verdict, RouteVerdict::Rejected { .. }),
        "expected stale fact after runtime-indexed bucket write to be rejected: {verdict:?}"
    );
}

#[test]
fn unproved_byte_predicate_on_mutable_view_rejects_rather_than_falling_back() {
    let guarded = r#"
machine need_ascii(bytes: @[u8]) requires |byte_observation|::ascii_only(bytes) {}
machine check_first() {
    mutable buf: [u8; 2] = [65u8, 66u8];
    let view: @mutable [u8] = @mutable buf[0..2];
    let ok: bool8 = |byte_observation|::ascii_only(view);
    transition ok {
        true -> need_ascii(view),
        false -> done()
    }
    machine done() {}
}
"#;
    let verdict = judge_with_byte_observation(guarded);
    assert!(
        matches!(verdict, RouteVerdict::Accepted(_)),
        "expected guarded mutable byte predicate to be accepted: {verdict:?}"
    );

    // Negative twin: without a dominating predicate check, passing a mutable
    // view to a callee requiring `ascii_only` must reject as unproved, never
    // fall back as unsupported.
    let unguarded_local = r#"
machine need_ascii(bytes: @[u8]) requires |byte_observation|::ascii_only(bytes) {}
machine skip_check() {
    mutable buf: [u8; 2] = [65u8, 66u8];
    let view: @mutable [u8] = @mutable buf[0..2];
    need_ascii(view);
}
"#;
    let verdict = judge_with_byte_observation(unguarded_local);
    assert!(
        matches!(verdict, RouteVerdict::Rejected { ref unproved, .. } if !unproved.is_empty()),
        "expected unproved byte predicate on local mutable view to reject as unproved, not fallback: {verdict:?}"
    );

    let unguarded_param = r#"
machine need_ascii(bytes: @[u8]) requires |byte_observation|::ascii_only(bytes) {}
machine skip_check(bytes: @mutable [u8]) {
    need_ascii(bytes);
}
"#;
    let verdict = judge_with_byte_observation(unguarded_param);
    assert!(
        matches!(verdict, RouteVerdict::Rejected { ref unproved, .. } if !unproved.is_empty()),
        "expected unproved byte predicate on mutable parameter to reject as unproved, not fallback: {verdict:?}"
    );
}

#[test]
fn a_checked_subslice_proves_only_its_own_byte_predicate() {
    let guarded = r#"
machine require_path(path: @[u8]) requires |byte_observation|::no_nul(path) {}
machine inspect(buffer: @[u8; 12], count: u64) requires count <= 12 {
    let path: @[u8] = @buffer[0..count];
    let suffix: @[u8] = @buffer[count..12];
    transition |byte_observation|::no_nul(path) {
        true -> require_path(path),
        false -> {}
    }
}
"#;
    let verdict = judge_with_byte_observation(guarded);
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");

    for invalid in [
        guarded.replace("true -> require_path(path)", "true -> require_path(suffix)"),
        guarded.replace(
            "transition |byte_observation|::no_nul(path)",
            "transition count < 12",
        ),
        guarded.replace(
            "true -> require_path(path),\n        false -> {}",
            "true -> {},\n        false -> require_path(path)",
        ),
    ] {
        let verdict = judge_with_byte_observation(&invalid);
        assert!(
            matches!(verdict, RouteVerdict::Rejected { ref unproved, .. } if !unproved.is_empty()),
            "{invalid}: {verdict:?}"
        );
    }
}

#[test]
fn evaluating_a_window_keeps_its_inherited_and_previous_facts() {
    let inherited = r#"
machine require_path(path: @[u8]) requires |byte_observation|::no_nul(path) {}
machine inspect(buffer: @[u8], count: u64) requires count <= buffer.length {
    transition |byte_observation|::no_nul(buffer) {
        true -> {
            let path: @[u8] = @buffer[0..count];
            _ = |byte_observation|::no_nul(path);
            require_path(path);
        },
        false -> {}
    }
}
"#;
    let verdict = judge_with_byte_observation(inherited);
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
}

#[test]
fn checked_local_byte_window_requires_an_unchanged_payload() {
    let guarded = r#"
machine require_path(path: @[u8]) requires |byte_observation|::no_nul(path) {}
machine inspect(count: u64) requires count <= 12 {
    mutable buffer: [u8; 12] = "project.json";
    let path: @[u8] = @buffer[0..count];
    transition |byte_observation|::no_nul(path) {
        true -> require_path(path),
        false -> {}
    }
}
"#;
    let verdict = judge_with_byte_observation(guarded);
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
    let qualified = guarded.replace(
        "machine require_path(path: @[u8]) requires |byte_observation|::no_nul(path) {}",
        "domain[u8]::Path requires |byte_observation|::no_nul(@self [..]);\nmachine require_path(path: @[u8] in Path) {}",
    ).replace("require_path(path)", "require_path(path as + Path)");
    let verdict = judge_with_byte_observation(&qualified);
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");

    let modified = guarded.replace(
        "true -> require_path(path)",
        "true -> { buffer[0] = 0u8; require_path(path); }",
    );
    let verdict = judge_with_byte_observation(&modified);
    assert!(
        matches!(verdict, RouteVerdict::Rejected { .. }),
        "{verdict:?}"
    );
}

#[test]
fn nested_slice_bounds_use_the_parent_extent_after_a_call() {
    let valid = r#"
machine observe(view: @[u8]) {}
machine require_empty(view: @[u8]) requires view.length == 0 {}
machine nested(bytes: @[u8; 8]) -> u64 {
    let parent: @[u8] = @bytes[2..5];
    observe(parent);
    let empty: @[u8] = @parent[3..3];
    require_empty(empty);
    empty.length
}
"#;
    let verdict = judge_source(valid);
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
    let outside = valid.replace("3..3", "4..4");
    let verdict = judge_source(&outside);
    assert!(
        matches!(verdict, RouteVerdict::Rejected { .. }),
        "{verdict:?}"
    );
}

#[test]
fn runtime_indexed_element_window_rejects_its_exclusive_end() {
    let valid = r#"
machine read_cell(cell: @u32) -> u32 { $cell }
machine selected(values: @[u32; 6], index: u64) -> u32 requires index < 2 {
    let parent: @[u32] = @values[1..5];
    let child: @[u32] = @parent[1..3];
    read_cell(@child[index])
}
"#;
    let verdict = judge_source(valid);
    assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
    let outside = valid.replace("index < 2", "index <= 2");
    let verdict = judge_source(&outside);
    assert!(
        matches!(verdict, RouteVerdict::Rejected { .. }),
        "{verdict:?}"
    );
}
