//! Positive and negative twins for byte/element view backing, indirect
//! references, runtime-indexed view arrays, and view refusal classification.

use crate::RouteVerdict;
use std::path::PathBuf;
use std::sync::Arc;

fn judge_source(source: &str) -> RouteVerdict {
    let typed = crate::prepare_fixture(crate::tests::rankings::typed_with_ranking_catalog(source));
    let prepared = crate::lowering::prepare_compilation(
        &typed,
        crate::lowering::Compilation {
            calling: None,
            providers: None,
            declaration_metadata: &[],
            entries: &[],
            subjects: &[None],
            purpose: source_provenance::DependencyScope::Product,
            selected: &[],
            bindings: &[],
            supplies: &[],
        },
        terminal_codec::TerminalPublication::Invocation,
    )
    .expect("fixture must lower")
    .program;
    let terminal_check_tables::compilation::TerminalCompilation::Prepared(prepared) = prepared
    else {
        panic!("expected prepared compilation");
    };
    crate::judge(prepared.closure).expect("checker must return a route verdict")
}

fn judge_with_byte_observation(source: &str) -> RouteVerdict {
    let text =
        format!("use {{omega}}/language/core/byte_observation/byte_observation.omg;\n{source}");
    let root = PathBuf::from("fixture");
    let core_root = PathBuf::from("{omega}/language/core");
    let mut sources = crate::source_inputs::SourceMap::default();
    let main_id = sources
        .add_checked_instance(
            root.join("main.omg"),
            text.clone(),
            root,
            None,
            source_admission::SourceOrigin::User,
            source_admission::SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Product,
        )
        .source_id;
    let obs_text = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../../../../../source/library/core/byte_observation/byte_observation.omg"
    ));
    let obs_id = sources
        .add_checked_instance(
            core_root.join("byte_observation/byte_observation.omg"),
            obs_text,
            core_root.clone(),
            None,
            source_admission::SourceOrigin::Toolchain,
            source_admission::SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Product,
        )
        .source_id;
    let indexing_text = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../../../../../../../source/library/core/indexing/indexing.omg"
    ));
    let indexing_id = sources
        .add_checked_instance(
            core_root.join("indexing/indexing.omg"),
            indexing_text,
            core_root.clone(),
            None,
            source_admission::SourceOrigin::Toolchain,
            source_admission::SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Product,
        )
        .source_id;
    let main_tokens = crate::frontend_fixture::Lexer::new(&text)
        .tokenize()
        .unwrap();
    let mut syntax =
        crate::frontend_fixture::parse_syntax_trees_with_id(main_id, &main_tokens).unwrap();
    let obs_tokens = crate::frontend_fixture::Lexer::new(obs_text)
        .tokenize()
        .unwrap();
    crate::frontend_fixture::parse(&mut syntax, obs_id, &obs_tokens).unwrap();
    let indexing_tokens = crate::frontend_fixture::Lexer::new(indexing_text)
        .tokenize()
        .unwrap();
    crate::frontend_fixture::parse(&mut syntax, indexing_id, &indexing_tokens).unwrap();
    let bindings = crate::resolution::test_support::fixture_local_and_core_imports(
        &syntax, &sources, &core_root,
    );
    let resolved =
        crate::resolution::test_support::resolve_complete(crate::resolution::ResolutionRequest {
            syntax,
            sources: Some(Arc::new(sources)),
            top_level_bindings: bindings,
            retained_base: None,
        })
        .unwrap();
    let typed =
        crate::prepare_fixture(crate::typing::lower_symbol_resolved_trees(&resolved).unwrap());
    let prepared = crate::lowering::prepare_compilation(
        &typed,
        crate::lowering::Compilation {
            calling: None,
            providers: None,
            declaration_metadata: &[],
            entries: &[],
            subjects: &[None],
            purpose: source_provenance::DependencyScope::Product,
            selected: &[],
            bindings: &[],
            supplies: &[],
        },
        terminal_codec::TerminalPublication::Invocation,
    )
    .expect("fixture must lower")
    .program;
    let terminal_check_tables::compilation::TerminalCompilation::Prepared(prepared) = prepared
    else {
        panic!("expected prepared compilation");
    };
    crate::judge(prepared.closure).expect("checker must return a route verdict")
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
    let shared_subslice = r#"
data Bucket<'a> { bytes: @'a [u8]; }
machine slice_bucket(buckets: @[Bucket; 2], i: u64) -> u8
requires i < 2 && buckets[i].bytes.length > 1
{
    let view: @[u8] = @buckets[i].bytes[0..1];
    view[0]
}
"#;
    let verdict = judge_source(shared_subslice);
    assert!(
        matches!(verdict, RouteVerdict::Accepted(_)),
        "expected runtime-indexed fixed-array view subslice to be accepted: {verdict:?}"
    );

    let mutable_write = r#"
data MutBucket<'a> { bytes: @'a mutable [u8]; }
machine write_bucket(buckets: @mutable [MutBucket; 2], i: u64)
requires i < 2 && buckets[i].bytes.length > 0
{
    buckets[i].bytes[0] = 9u8;
}
"#;
    let verdict = judge_source(mutable_write);
    assert!(
        matches!(verdict, RouteVerdict::Accepted(_)),
        "expected runtime-indexed fixed-array view write to be accepted: {verdict:?}"
    );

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
