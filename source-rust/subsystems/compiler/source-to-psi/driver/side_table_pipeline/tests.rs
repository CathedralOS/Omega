use std::sync::Arc;

use super::{SideTableLoweredCompilation, SideTablePipelineRequest, check_syntax_via_side_tables};
use crate::driver::frontend_stats::FrontendStageStats;
use crate::test_support::frontend_fixture::Lexer;
use lowered_program_to_checked_program::{ProofWorkPolicy, judge_publication};
use optimization::PsiOptimizationSelections;

fn parse_fixture(
    source_text: &str,
) -> (
    syntax_trees::SyntaxTrees,
    Arc<crate::source_inputs::SourceMap>,
) {
    let mut sources = crate::source_inputs::SourceMap::default();
    let source_id = sources
        .add_checked_instance(
            "side_table_diff/main.omg".into(),
            source_text,
            "side_table_diff".into(),
            Some(
                semantic_vocabulary::PackageKeyIdentity::from_digest([0x55; 32])
                    .expect("fixture package identity"),
            ),
            source_admission::SourceOrigin::User,
            source_admission::SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Product,
        )
        .source_id;
    let sources = Arc::new(sources);
    let tokens = Lexer::new(source_text).tokenize().expect("lex fixture");
    let mut syntax = syntax_trees::SyntaxTrees::new(source_id);
    source_parser::parse_with_origin(
        &mut syntax,
        source_id,
        Arc::from(source_text),
        None,
        &tokens,
    )
    .expect("parse fixture");
    (syntax, sources)
}

fn check_legacy_pipeline(
    source_text: &str,
) -> Result<FrontendStageStats, Vec<diagnostics::Diagnostic>> {
    let (syntax, sources) = parse_fixture(source_text);
    let mut stats = FrontendStageStats::default();
    stats.record_syntax(&syntax);

    let mut request = syntax_trees_to_symbol_resolved_trees::ResolutionRequest::new(syntax);
    request.sources = Some(sources);
    let resolved = syntax_trees_to_symbol_resolved_trees::test_support::resolve_complete(request)?;
    stats.record_resolved_table(&resolved.symbols);

    let typed = symbol_resolved_trees_to_typed_trees::lower_symbol_resolved_trees(&resolved)
        .map_err(|diagnostic| vec![diagnostic])?;
    stats.record_typed(&typed);

    let prepared = typed_trees_to_prepared_typed_trees::prepare_typed_trees(typed, &[], &[])?;
    stats.record_prepared(&prepared);

    let entry = prepared
        .trees()
        .realized_machine_named("main")
        .expect("main entry")
        .symbol;
    let lowered = prepared_typed_trees_to_lowered_program::lower(
        prepared_typed_trees_to_lowered_program::CompilationLowering {
            owner: prepared,
            compilation: prepared_typed_trees_to_lowered_program::Compilation {
                declaration_metadata: &[],
                entries: &[entry],
                subjects: &[None],
                purpose: source_provenance::DependencyScope::Product,
                selected: &[],
                bindings: &[],
                calling: None,
                providers: None,
                supplies: &[],
            },
            publication: terminal_codec::TerminalPublication::default(),
        },
    )
    .map_err(|refusal| {
        vec![diagnostics::Diagnostic::error(format!(
            "legacy lowering failed: {refusal:?}"
        ))]
    })?;

    let terminal_check_tables::TerminalCompilation::Prepared(prepared_compilation) =
        lowered.program()
    else {
        panic!("expected prepared legacy compilation");
    };
    let elaboration = prepared_compilation
        .closure
        .as_ref()
        .map_err(|refusal| {
            vec![diagnostics::Diagnostic::error(format!(
                "legacy lowered elaboration refused: {refusal:?}"
            ))]
        })?
        .clone();
    stats.record_lowered_elaboration(&elaboration);

    let compilation = SideTableLoweredCompilation::from_elaboration(elaboration);
    let (_checked, _advisories) = judge_publication(
        compilation,
        PsiOptimizationSelections::default(),
        ProofWorkPolicy::default(),
    )?;
    Ok(stats)
}

fn check_additive_pipeline(
    source_text: &str,
) -> Result<super::SideTableCheckedProgram, Vec<diagnostics::Diagnostic>> {
    let (syntax, sources) = parse_fixture(source_text);
    let mut request = SideTablePipelineRequest::from_syntax_trees(syntax);
    request.resolution.sources = Some(sources);
    check_syntax_via_side_tables(request)
}

#[test]
fn differential_arithmetic_constants_and_helper_call_match_verified_psi() {
    let source_text = "\
const BASE: u64 = 10;

machine add(left: u64, right: u64) -> u64 {
    left +% right
}

machine main() -> u64 {
    add(BASE, 5)
}
";
    let legacy_stats =
        check_legacy_pipeline(source_text).expect("legacy pipeline should pass Stage 06");
    let additive =
        check_additive_pipeline(source_text).expect("additive pipeline should pass Stage 06");

    assert_eq!(additive.stats.syntax, legacy_stats.syntax);
    assert!(additive.stats.resolved.symbol_count >= 3);
    assert_eq!(additive.stats.typed.machine_count, 2);
    assert_eq!(additive.stats.prepared.specialization_count, 2);
    assert!(additive.stats.prepared.constant_count >= 1);
    assert!(additive.stats.baseline.is_some());

    assert_eq!(
        additive.stats.lowered_psi.machine_count,
        legacy_stats.lowered_psi.machine_count
    );
    assert_eq!(
        additive.stats.lowered_psi.block_count,
        legacy_stats.lowered_psi.block_count
    );
    assert_eq!(
        additive.stats.lowered_psi.operation_count,
        legacy_stats.lowered_psi.operation_count
    );
}

#[test]
fn differential_records_and_field_projection_match_verified_psi() {
    let source_text = "\
data Pair {
    first: u64;
    second: u64;
}

machine sum_pair(pair: Pair) -> u64 {
    pair.first +% pair.second
}

machine main() -> u64 {
    let pair: Pair = Pair { first: 7, second: 11 };
    sum_pair(pair)
}
";
    let legacy_stats =
        check_legacy_pipeline(source_text).expect("legacy records should pass Stage 06");
    let additive =
        check_additive_pipeline(source_text).expect("additive records should pass Stage 06");

    assert_eq!(additive.stats.syntax, legacy_stats.syntax);
    assert_eq!(additive.stats.typed.machine_count, 2);
    assert_eq!(
        additive.stats.lowered_psi.machine_count,
        legacy_stats.lowered_psi.machine_count
    );
    assert_eq!(
        additive.stats.lowered_psi.block_count,
        legacy_stats.lowered_psi.block_count
    );
}

#[test]
fn differential_control_flow_and_locals_pass_stage_06_checking() {
    let source_text = "\
machine choose(flag: bool, left: u64, right: u64) -> u64 {
    let fallback: u64 = right;
    transition {
        flag -> left,
        _ -> fallback,
    }
}

machine main() -> u64 {
    choose(true, 10, 20)
}
";
    let legacy_stats =
        check_legacy_pipeline(source_text).expect("legacy control flow should pass Stage 06");
    let additive =
        check_additive_pipeline(source_text).expect("additive control flow should pass Stage 06");

    assert_eq!(additive.stats.syntax, legacy_stats.syntax);
    assert_eq!(
        additive.stats.lowered_psi.machine_count,
        legacy_stats.lowered_psi.machine_count
    );
    assert!(additive.stats.lowered_psi.block_count >= 2);
    assert!(additive.stats.lowered_psi.operation_count > 0);
}

#[test]
fn differential_refusals_fail_closed_on_both_pipelines() {
    let undeclared_source = "\
machine main() -> u64 {
    missing_value + 1
}
";
    assert!(check_legacy_pipeline(undeclared_source).is_err());
    assert!(check_additive_pipeline(undeclared_source).is_err());

    let type_mismatch_source = "\
machine main() -> bool {
    let value: bool = 42;
    value
}
";
    assert!(check_legacy_pipeline(type_mismatch_source).is_err());
    assert!(check_additive_pipeline(type_mismatch_source).is_err());
}
