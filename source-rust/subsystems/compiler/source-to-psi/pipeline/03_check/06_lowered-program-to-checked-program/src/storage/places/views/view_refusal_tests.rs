//! Positive and negative twins for byte/element view backing, indirect
//! references, runtime-indexed view arrays, and view refusal classification.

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
    let ok: bool = |byte_observation|::ascii_only(view);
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
