// Lowers a prepared Stage 04 side-table frontier to Terminal Psi, runs Stage 06 checking, and hands accepted judgments to Stage 07 publication.

use crate::driver::prepare_typed_source;
use artifacts::compile_timings::{BoundaryCounts, CompileTimings, source as stages};
use checked_program_to_psi as production;
use diagnostics::{Diagnostic, DiagnosticStage};
use lowered_program_to_checked_program::{
    AcceptedAdvisories, ProofWorkPolicy, judge_publication, judge_publication_check_only,
    with_slow_check_timings,
};
use optimization::PsiOptimizationSelections;

#[cfg(test)]
#[derive(Debug)]
enum PublicationKind {
    SideTable {
        stats: crate::driver::frontend_stats::FrontendStageStats,
    },
}

/// Source preparation may judge a new roster before the fixed product is published.
#[derive(Debug)]
pub struct SourcePublication {
    #[cfg(test)]
    kind: PublicationKind,
    advisories: AcceptedAdvisories, // Computed lazily on first `advisories()` read.
}

impl SourcePublication {
    pub(crate) fn from_side_table(
        advisories: AcceptedAdvisories,
        stats: crate::driver::frontend_stats::FrontendStageStats,
    ) -> Self {
        #[cfg(not(test))]
        let _ = stats;
        Self {
            #[cfg(test)]
            kind: PublicationKind::SideTable { stats },
            advisories,
        }
    }

    #[cfg(test)]
    pub(crate) fn side_table_stats(
        &self,
    ) -> Option<crate::driver::frontend_stats::FrontendStageStats> {
        match &self.kind {
            PublicationKind::SideTable { stats } => Some(*stats),
        }
    }

    /// Lower a prepared Stage 04 side-table frontier across the Stage 05 translation
    /// cliff and judge it through Stage 06 without `TypedTrees` or `PreparedTypedTrees`.
    pub fn judge_prepared_side_table_with_timings(
        source: prepare_typed_source::PreparedSideTableSource,
        entry_specialization: Option<prepared_source::side_table::SpecId>,
        policy: ProofWorkPolicy,
        timings: &mut CompileTimings,
    ) -> Result<
        (
            Self,
            crate::compile_time_invocations::SourceCompletionAccounting,
        ),
        prepare_typed_source::SourcePreparationFailure,
    > {
        let prepare_typed_source::PreparedSideTableSource {
            typed,
            prepared,
            accounting,
        } = source;
        let mut stats = crate::driver::frontend_stats::FrontendStageStats::default();
        stats.record_syntax(&typed.ast);
        stats.record_resolved_side_table(&typed.resolved);
        stats.record_typed_side_table(&typed.typed);
        stats.record_prepared_side_table(&prepared);

        let lowered = timings
            .record_result(stages::LOWER, || {
                prepared_typed_trees_to_lowered_program::side_table_lowering::lower_with_mathematics(
                    prepared_typed_trees_to_lowered_program::SideTableLoweringInput {
                        syntax: &typed.ast,
                        dense_index: &typed.dense_index,
                        resolved: &typed.resolved,
                        typed: &typed.typed,
                        prepared: &prepared,
                        entry_specialization,
                    },
                )
                .map_err(crate::driver::side_table_pipeline::lowering_diagnostics)
            })
            .map_err(|rows| DiagnosticStage::Lowering.attribute(rows));

        let (elaboration, mathematics) = match lowered {
            Ok(compilation) => compilation,
            Err(diagnostics) => {
                return Err(prepare_typed_source::SourcePreparationFailure {
                    diagnostics,
                    accounting,
                });
            }
        };
        stats.record_lowered_elaboration(&elaboration);

        // :TranslationCliff — release all frontend AST and side-table allocations
        // before Stage 06 allocates proof-checking state.
        drop(prepared);
        drop(typed);

        let program = terminal_check_tables::TerminalCompilation::Prepared(
            terminal_check_tables::PreparedCompilation {
                root_purpose: terminal_check_tables::RootPurpose::Execution,
                synchronization_providers: Vec::new(),
                closure: Ok(elaboration),
                further: Vec::new(),
                arrivals: Vec::new(),
                forms: Vec::new(),
                witnesses: Vec::new(),
                specializations: arena::IdTable::default(),
                selection_witnesses: Vec::new(),
                mathematics,
            },
        );
        match Self::judge_lowered_check_only(program, policy, timings) {
            Ok(advisories) => Ok((Self::from_side_table(advisories, stats), accounting)),
            Err(diagnostics) => Err(prepare_typed_source::SourcePreparationFailure {
                diagnostics,
                accounting,
            }),
        }
    }

    /// Lower a prepared Stage 04 side-table frontier across the Stage 05 translation
    /// cliff, judge it through Stage 06, and seal it via Stage 07's source-free
    /// publisher without retaining `TypedTrees` or `PreparedTypedTrees`.
    pub fn judge_and_publish_prepared_side_table(
        source: prepare_typed_source::PreparedSideTableSource,
        entry_specialization: Option<prepared_source::side_table::SpecId>,
        optimizations: PsiOptimizationSelections,
        policy: ProofWorkPolicy,
        publication_kind: terminal_codec::TerminalPublication,
        timings: &mut CompileTimings,
    ) -> Result<
        (
            production::ProducedTerminalProgram,
            Self,
            crate::compile_time_invocations::SourceCompletionAccounting,
        ),
        prepare_typed_source::SourcePreparationFailure,
    > {
        let prepare_typed_source::PreparedSideTableSource {
            typed,
            prepared,
            accounting,
        } = source;
        let mut stats = crate::driver::frontend_stats::FrontendStageStats::default();
        stats.record_syntax(&typed.ast);
        stats.record_resolved_side_table(&typed.resolved);
        stats.record_typed_side_table(&typed.typed);
        stats.record_prepared_side_table(&prepared);

        let lowered = timings
            .record_result(stages::LOWER, || {
                prepared_typed_trees_to_lowered_program::side_table_lowering::lower_with_mathematics(
                    prepared_typed_trees_to_lowered_program::SideTableLoweringInput {
                        syntax: &typed.ast,
                        dense_index: &typed.dense_index,
                        resolved: &typed.resolved,
                        typed: &typed.typed,
                        prepared: &prepared,
                        entry_specialization,
                    },
                )
                .map_err(crate::driver::side_table_pipeline::lowering_diagnostics)
            })
            .map_err(|rows| DiagnosticStage::Lowering.attribute(rows));

        let (elaboration, mathematics) = match lowered {
            Ok(compilation) => compilation,
            Err(diagnostics) => {
                return Err(prepare_typed_source::SourcePreparationFailure {
                    diagnostics,
                    accounting,
                });
            }
        };
        stats.record_lowered_elaboration(&elaboration);

        let declaration_forms = if matches!(
            publication_kind,
            terminal_codec::TerminalPublication::Portable
        ) {
            match prepared_typed_trees_to_lowered_program::lower_side_table_declaration_forms(
                prepared_typed_trees_to_lowered_program::SideTableLoweringInput {
                    syntax: &typed.ast,
                    dense_index: &typed.dense_index,
                    resolved: &typed.resolved,
                    typed: &typed.typed,
                    prepared: &prepared,
                    entry_specialization,
                },
                prepared_typed_trees_to_lowered_program::SideTableTarget::default(),
            ) {
                Ok(forms) => forms,
                Err(refusal) => {
                    return Err(prepare_typed_source::SourcePreparationFailure {
                        diagnostics: DiagnosticStage::Lowering.attribute(
                            crate::driver::side_table_pipeline::lowering_diagnostics(refusal),
                        ),
                        accounting,
                    });
                }
            }
        } else {
            Vec::new()
        };

        // :TranslationCliff
        drop(prepared);
        drop(typed);

        let compilation =
            crate::driver::side_table_pipeline::SideTableLoweredCompilation::with_mathematics_and_forms(
                elaboration,
                mathematics,
                declaration_forms,
            );
        let checked = timings
            .record_result(stages::CHECK, || {
                judge_publication(compilation, optimizations, policy)
            })
            .map_err(|rows| DiagnosticStage::Checking.attribute(rows));
        let (checked_program, advisories) = match checked {
            Ok(pair) => pair,
            Err(diagnostics) => {
                return Err(prepare_typed_source::SourcePreparationFailure {
                    diagnostics,
                    accounting,
                });
            }
        };
        let produced = match production::publish_checked_program(
            checked_program.program(),
            publication_kind,
            timings,
        ) {
            Ok(produced) => produced,
            Err(diagnostics) => {
                return Err(prepare_typed_source::SourcePreparationFailure {
                    diagnostics,
                    accounting,
                });
            }
        };
        Ok((
            produced,
            Self::from_side_table(advisories, stats),
            accounting,
        ))
    }

    pub fn judge_lowered_check_only(
        program: terminal_check_tables::TerminalCompilation,
        policy: ProofWorkPolicy,
        timings: &mut CompileTimings,
    ) -> Result<AcceptedAdvisories, Vec<Diagnostic>> {
        let lowered_instructions = timings
            .is_enabled()
            .then(|| program.lowered_instruction_count());
        let slow_check = timings.is_enabled();
        let (_, advisories) = timings
            .record_result_counted(
                stages::CHECK,
                || {
                    #[cfg(feature = "publication-profile")]
                    let _window = super::profile::start(slow_check, "check_only");
                    with_slow_check_timings(slow_check, || {
                        judge_publication_check_only(program, policy)
                    })
                },
                |result| {
                    let input = lowered_instructions.unwrap_or(0);
                    match result {
                        Ok((checked_instructions, _)) => BoundaryCounts::new(
                            input,
                            "lowered_instructions",
                            *checked_instructions,
                            "checked_instructions",
                        ),
                        Err(_) => BoundaryCounts::input(input, "lowered_instructions"),
                    }
                },
            )
            .map_err(|rows| DiagnosticStage::Checking.attribute(rows))?;
        Ok(advisories)
    }

    /// What the checker says about the accepted source without refusing it:
    /// warnings and their notes, in the order the parts were judged. The
    /// checker computes them on the first read.
    pub fn advisories(&self) -> &[Diagnostic] {
        self.advisories.get()
    }

    /// Check the package selections against the module the source judgment owns,
    /// then return the source judgment's advisories.
    pub fn check(
        &self,
        _authority: Option<&dyn declaration_scope::DeclarationSelectionAuthority>,
        timings: &mut CompileTimings,
    ) -> Result<Vec<Diagnostic>, Vec<Diagnostic>> {
        timings.record_result(stages::ADVISORIES, || Ok(self.advisories().to_vec()))
    }
}

#[test]
fn judge_prepared_side_table_checks_positive_and_refuses_invalid_without_typed_trees() {
    let positive =
        prepare_test_source("machine main(x: u64) -> u64 requires x > 0 reaches none { x }");
    let (publication, _accounting) = SourcePublication::judge_prepared_side_table_with_timings(
        positive,
        None,
        ProofWorkPolicy::default(),
        &mut CompileTimings::default(),
    )
    .expect("valid side-table program should pass Stage 05 + Stage 06");
    assert!(publication.side_table_stats().is_some());

    let invalid =
        prepare_test_source("machine main(x: u64) -> u64 ensures result > 10 reaches none { x }");
    let refusal = SourcePublication::judge_prepared_side_table_with_timings(
        invalid,
        None,
        ProofWorkPolicy::default(),
        &mut CompileTimings::default(),
    )
    .expect_err("unproved postcondition must fail closed in Stage 06");
    assert!(!refusal.diagnostics.is_empty());
}

#[test]
fn judge_and_publish_prepared_side_table_seals_valid_and_refuses_invalid() {
    let positive = prepare_test_source("machine main() -> u64 reaches none { 42u64 }");
    let (produced, publication, _accounting) =
        SourcePublication::judge_and_publish_prepared_side_table(
            positive,
            None,
            PsiOptimizationSelections::default(),
            ProofWorkPolicy::default(),
            terminal_codec::TerminalPublication::Portable,
            &mut CompileTimings::default(),
        )
        .expect("valid side-table program should publish sealed Psi");
    let sealed = produced
        .into_portable_publication()
        .expect("portable Psi seal");
    assert!(sealed.semantic_bytes().starts_with(b"PSITERM\0"));
    assert!(publication.side_table_stats().is_some());

    let invalid =
        prepare_test_source("machine main(x: u64) -> u64 ensures result > 10 reaches none { x }");
    let refusal = SourcePublication::judge_and_publish_prepared_side_table(
        invalid,
        None,
        PsiOptimizationSelections::default(),
        ProofWorkPolicy::default(),
        terminal_codec::TerminalPublication::Portable,
        &mut CompileTimings::default(),
    )
    .expect_err("invalid side-table program must fail closed before publication");
    assert!(!refusal.diagnostics.is_empty());
}

#[cfg(test)]
fn prepare_test_source(source: &str) -> prepare_typed_source::PreparedSideTableSource {
    let request =
        crate::driver::side_table_pipeline::SideTablePipelineRequest::from_cached_bundled_core_files(
            &[],
            &[("main.omg", source)],
        )
        .expect("inline source parses");
    let resolved = syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(request.resolution);
    assert!(resolved.is_ok(), "Stage 02 resolution should succeed");
    let typed = symbol_resolved_trees_to_typed_trees::type_resolved_syntax_program(resolved);
    assert!(typed.is_ok(), "Stage 03 typing should succeed");
    prepare_typed_source::SideTablePreparationRequest {
        typed,
        specialization_requests: Vec::new(),
        compile_time_requests: Vec::new(),
        accounting: Default::default(),
    }
    .prepare()
    .expect("Stage 04 side-table preparation should succeed")
}

#[cfg(test)]
fn check_and_publish(
    source: &str,
) -> [Result<(), prepare_typed_source::SourcePreparationFailure>; 2] {
    let check = SourcePublication::judge_prepared_side_table_with_timings(
        prepare_test_source(source),
        None,
        ProofWorkPolicy::default(),
        &mut CompileTimings::default(),
    )
    .map(|_| ());
    let publish = SourcePublication::judge_and_publish_prepared_side_table(
        prepare_test_source(source),
        None,
        PsiOptimizationSelections::default(),
        ProofWorkPolicy::default(),
        terminal_codec::TerminalPublication::Portable,
        &mut CompileTimings::default(),
    )
    .map(|_| ());
    [check, publish]
}

#[test]
fn prepared_contract_call_refusal_points_to_the_nested_call() {
    let source = "machine above(x: u64) -> bool reaches none {
        mutable flag: bool = false;
        flag = x > 0;
        flag
    }
    machine main(x: u64) -> u64 requires x < 10 && above(x) reaches none { x }";
    for result in check_and_publish(source) {
        let failure =
            result.expect_err("the predicate uses an assignment outside the inline subset");
        let [error] = failure.diagnostics.as_slice() else {
            panic!("{:?}", failure.diagnostics);
        };
        assert!(
            error
                .message
                .contains("unsupported call expression in contract proposition")
        );
        let span = error.source_span.expect("predicate call").span;
        assert_eq!(span.start, source.rfind("above(x)").unwrap());
    }
}

#[test]
fn prepared_unused_result_keeps_the_rule_and_call_site() {
    let source = "machine read() -> u64 { 1 } machine main() { read(); }";
    for result in check_and_publish(source) {
        let failure = result.expect_err("a call result needs an explicit discard");
        let [error] = failure.diagnostics.as_slice() else {
            panic!("{:?}", failure.diagnostics);
        };
        assert_eq!(
            error.refusal_kind,
            Some(diagnostics::CheckingRefusalKind::RuleViolation.into())
        );
        assert_eq!(
            error.message,
            "use the returned value or explicitly discard it with `_ =`"
        );
        assert_eq!(
            error.source_span.expect("call site").span.start,
            source.rfind("read()").unwrap()
        );
    }
}

#[test]
fn prepared_indexed_constructors_reach_their_law_in_check_and_publication() {
    use diagnostics::{CheckingRefusalKind, RefusalKind};
    let family = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../../samples/spec/language/source_indexed_type_parameter");
    for variant in ["local", "invalid_local"] {
        let source = std::fs::read_to_string(family.join(variant).join("main.omg")).unwrap();
        for result in check_and_publish(&source) {
            if variant == "local" {
                result.expect("the constructor adds seven to the total");
            } else {
                let failure = result.expect_err("adding eight cannot establish the same total");
                assert!(
                    failure
                        .diagnostics
                        .iter()
                        .any(|diagnostic| diagnostic.refusal_kind
                            == Some(RefusalKind::Checking(CheckingRefusalKind::UnprovedLaw))),
                    "{:?}",
                    failure.diagnostics
                );
            }
        }
    }
}

#[test]
fn nested_inductive_citation_uses_the_actual_arguments() {
    use diagnostics::{CheckingRefusalKind, RefusalKind};

    for arguments in ["right, left", "right, right"] {
        let source = format!(
            "data Count {{ case Zero; case Next(previous: Count); }}
             boundary machine equal(first: Count, second: Count) -> Count
             reaches none ensures first == second;
             machine lemma(first: Count, second: Count) -> Count
             ensures first == second {{
                 transition {{ _ -> step(second, first) }}
                 machine step(left: Count, right: Count) -> Count {{
                     equal({arguments});
                     transition {{ _ -> Count::Zero }}
                 }}
             }}
             machine main() -> u64 {{ 0u64 }}"
        );
        let verdict = SourcePublication::judge_prepared_side_table_with_timings(
            prepare_test_source(&source),
            None,
            ProofWorkPolicy::default(),
            &mut CompileTimings::default(),
        );
        if arguments == "right, left" {
            verdict.expect("the helper substitutes the two caller arguments");
        } else {
            let failure = verdict.expect_err("a reflexive citation cannot establish equality");
            assert!(
                failure
                    .diagnostics
                    .iter()
                    .any(|diagnostic| diagnostic.refusal_kind
                        == Some(RefusalKind::Checking(CheckingRefusalKind::UnprovedLaw))),
                "{:?}",
                failure.diagnostics
            );
        }
    }
}

#[test]
fn recursive_runtime_parameter_still_requires_finite_storage() {
    let source = prepare_test_source(
        "data Count { case Zero; case Next(previous: Count); }
         machine main(value: Count) -> Count { value }",
    );
    use terminal_check_tables::{Construct, RefusalReason, RefusalSite};
    let typed = &source.typed;
    let Err(refusal) =
        prepared_typed_trees_to_lowered_program::side_table_lowering::lower_with_mathematics(
            prepared_typed_trees_to_lowered_program::SideTableLoweringInput {
                syntax: &typed.ast,
                dense_index: &typed.dense_index,
                resolved: &typed.resolved,
                typed: &typed.typed,
                prepared: &source.prepared,
                entry_specialization: None,
            },
        )
    else {
        panic!("a recursive runtime parameter cannot have a finite layout")
    };
    assert_eq!(refusal.reason, RefusalReason::Unsupported);
    assert!(matches!(
        refusal.site,
        RefusalSite::Machine(_, Construct::Machine)
    ));
    let failure = SourcePublication::judge_prepared_side_table_with_timings(
        source,
        None,
        ProofWorkPolicy::default(),
        &mut CompileTimings::default(),
    )
    .expect_err("recursive runtime storage must be refused");
    assert_eq!(
        failure.diagnostics[0].message,
        format!("unsupported construct: {}", refusal.detail)
    );
}

#[test]
fn conditional_boundary_is_not_an_unconditional_inductive_axiom() {
    let source = prepare_test_source(
        "data Count { case Zero; case Next(previous: Count); }
         boundary machine conditional(first: Count, second: Count) -> Count
         reaches none requires first == second ensures first == second;
         machine lemma(first: Count, second: Count) -> Count
         ensures first == second {
             conditional(first, second);
             transition { _ -> Count::Zero }
         }
         machine main() -> u64 { 0u64 }",
    );
    let failure = SourcePublication::judge_prepared_side_table_with_timings(
        source,
        None,
        ProofWorkPolicy::default(),
        &mut CompileTimings::default(),
    )
    .expect_err("the citation has no evidence for its precondition");
    assert!(
        failure
            .diagnostics
            .iter()
            .any(|diagnostic| diagnostic.stage == Some(DiagnosticStage::Lowering))
    );
}

#[test]
fn internal_inductive_citation_requires_the_instantiated_premise() {
    for premise in ["left == right", "left == left"] {
        let source = format!(
            "data Count {{ case Zero; case Next(previous: Count); }}
             machine first(left: Count, right: Count) -> Count {{
                 transition {{ _ -> left }}
             }}
             machine equal(left: Count, right: Count) -> Count
             requires left == right ensures left == right {{
                 transition {{ _ -> first(left, right) }}
             }}
             machine cite(left: Count, right: Count) -> Count
             requires {premise} ensures first(left, left) == first(left, right) {{
                 _ = equal(left, right);
                 transition {{ _ -> first(left, right) }}
             }}
             machine main() {{}}"
        );
        let verdict = SourcePublication::judge_prepared_side_table_with_timings(
            prepare_test_source(&source),
            None,
            ProofWorkPolicy::default(),
            &mut CompileTimings::default(),
        );
        if premise == "left == right" {
            verdict.expect("the caller establishes the premise");
        } else {
            let failure = verdict.expect_err("reflexivity cannot discharge the citation");
            assert!(
                failure
                    .diagnostics
                    .iter()
                    .any(|diagnostic| diagnostic.message.contains("premise")),
                "{:?}",
                failure.diagnostics
            );
        }
    }
}

#[test]
fn borrowed_array_predicate_checks_the_referent() {
    for last in [0, 1] {
        let source = format!(
            "domain [u16; 2]::Terminated requires self[1] == 0;
             data Name<'scope> {{ words: @'scope [u16; 2] in Terminated; }}
             machine main() {{
                 mutable words: [u16; 2];
                 words[0] = 5;
                 words[1] = {last};
                 let name: Name = Name {{ words: (@words) as +Terminated }};
             }}"
        );
        let verdict = SourcePublication::judge_prepared_side_table_with_timings(
            prepare_test_source(&source),
            None,
            ProofWorkPolicy::default(),
            &mut CompileTimings::default(),
        );
        if last == 0 {
            verdict.expect("the final word establishes the predicate");
        } else {
            let failure = verdict.expect_err("the last element is nonzero");
            assert!(
                failure
                    .diagnostics
                    .iter()
                    .any(|diagnostic| diagnostic.message.contains("Terminated")),
                "{:?}",
                failure.diagnostics
            );
        }
    }
}

#[test]
fn selected_decoder_preserves_the_proved_payload_field() {
    let source = "data Pair [copy] { first: u8; last: u8; }
        data Result [copy] { case Ok(value: Pair); case Invalid; }
        trait Decoder {
            machine valid(input: Pair) -> bool reaches none;
            machine decode(input: Pair) -> Result reaches none;
        }
        Local satisfies Decoder {
            machine valid(input: Pair) -> bool reaches none { input.first == 1u8 }
            machine decode(input: Pair) -> Result reaches none {
                transition input.first == 1u8 {
                    true -> Result::Ok { value: Pair { first: input.first, last: input.FIELD } },
                    false -> Result::Invalid
                }
            }
        }
        machine read(input: Pair) -> Result
        requires input.first == 1u8
        ensures result in Result::Ok
        ensures result.value.last == input.last { Local::decode(input) }
        machine inspect(input: Pair) -> Result {
            transition Local::valid(input) { true -> read(input), false -> Result::Invalid }
        }
        machine main() {}";
    for field in ["last", "first"] {
        let verdict = SourcePublication::judge_prepared_side_table_with_timings(
            prepare_test_source(&source.replace("FIELD", field)),
            None,
            ProofWorkPolicy::default(),
            &mut CompileTimings::default(),
        );
        if field == "last" {
            verdict.expect("validity implies the decoder returns both fields");
        } else {
            let failure = verdict.expect_err("the first field cannot stand in for the last");
            assert!(
                failure
                    .diagnostics
                    .iter()
                    .any(|diagnostic| diagnostic.message.contains("ensures")),
                "{:?}",
                failure.diagnostics
            );
        }
    }
}
