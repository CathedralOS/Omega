//! Publish one checked source roster once. Product and policy consumers share
//! the canonical Psi artifact and the source's fixed optimization choices.

use crate::SourceCompilationRoster;
use diagnostics::{Diagnostic, PublicationRefusalKind};
use optimization::PsiOptimizationSelections;
use std::sync::{Arc, OnceLock};
use terminal_codec::CanonicalTerminalArtifact;

/// Check the package selections against a lowered source publication before
/// Stage 06 runs, so unoptimized check-only compilations can release frontend
/// typed trees before Stage 06 allocates its checking structures.
pub fn check_lowered_selections(
    lowered: &lowered_source_publication::LoweredSourcePublication,
    authority: Option<&dyn declaration_scope::DeclarationSelectionAuthority>,
    timings: &mut artifacts::compile_timings::CompileTimings,
) -> Option<Result<(), Vec<Diagnostic>>> {
    let terminal_check_tables::TerminalCompilation::Prepared(prepared) = lowered.program() else {
        return None;
    };
    let elaboration = prepared.closure.as_ref().ok()?;
    lowered.source().correspondence.forms.first()?.as_ref()?;
    let context = crate::source::selection_publication::TypedTreesSelectionContext::new(
        lowered.source().owner.trees(),
    );
    let view = crate::source::selection_publication::SelectionSourceView::with_context(
        &context,
        elaboration,
        &lowered.source().correspondence,
    );
    let module = &elaboration.module;
    Some(check_selection_view(view, module, authority, timings))
}

fn check_selection_view(
    view: crate::source::selection_publication::SelectionSourceView<'_>,
    module: &terminal_psi::TerminalModule,
    authority: Option<&dyn declaration_scope::DeclarationSelectionAuthority>,
    timings: &mut artifacts::compile_timings::CompileTimings,
) -> Result<(), Vec<Diagnostic>> {
    timings.record_result(artifacts::compile_timings::source::CHECK_SELECTIONS, || {
        let selections = crate::source::selection_publication::prepare_view(view, module, None)
            .map_err(|diagnostic| vec![diagnostic])?;
        psi_authorization::selection_questions::admit_selection_questions(
            module,
            &selections.questions,
            &psi_authorization::selection_questions::SelectionAuthorities {
                build: None,
                product: authority,
            },
        )
        .map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(PublicationRefusalKind::DeclarationSelectionAdmissionFailed),
            ]
        })
    })
}

use checked_program::PublicationPurpose;

struct RetainedPublication {
    purpose: PublicationPurpose,
    result: Result<Arc<CanonicalTerminalArtifact>, Vec<Diagnostic>>,
}

pub struct SourcePublication {
    optimizations: PsiOptimizationSelections,
    program: OnceLock<RetainedPublication>,
    accepted: Option<(Arc<crate::AcceptedTerminalSource>, SourceCompilationRoster)>,
}

impl std::fmt::Debug for SourcePublication {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("SourcePublication")
            .field("optimizations", &self.optimizations)
            .field(
                "published",
                &self.program.get().map(|record| record.result.is_ok()),
            )
            .field("accepted", &self.accepted.is_some())
            .finish()
    }
}

impl SourcePublication {
    pub fn new(optimizations: PsiOptimizationSelections) -> Self {
        Self {
            optimizations,
            program: OnceLock::new(),
            accepted: None,
        }
    }

    /// The checker returns the exact lowered roster alongside its own verdicts.
    pub fn from_judgment(
        judgment: checked_program::CheckedPublication<
            lowered_source_publication::LoweredSourcePublication,
        >,
    ) -> Result<Self, Vec<Diagnostic>> {
        let (accepted, roster) = crate::AcceptedTerminalSource::accept_judgment(judgment)?;
        let roster = roster.ok_or_else(|| {
            vec![
                Diagnostic::error("source publication requires the checked product roster")
                    .with_refusal_kind(PublicationRefusalKind::PublicationLifecycleViolation),
            ]
        })?;
        let optimizations = accepted
            .closure()
            .optimization()
            .map(|record| record.selections().clone())
            .unwrap_or_default();
        let mut publication = Self::new(optimizations);
        publication.accepted = Some((Arc::new(accepted), roster));
        Ok(publication)
    }

    /// Read the original roster for a fresh judgment before any publication attempt.
    pub fn unpublished_roster(&self) -> Result<&SourceCompilationRoster, Vec<Diagnostic>> {
        if self.program.get().is_some() {
            return Err(vec![
                Diagnostic::error(
                    "declaration metadata must be judged before Terminal publication",
                )
                .with_refusal_kind(PublicationRefusalKind::PublicationLifecycleViolation),
            ]);
        }
        self.roster()
    }

    /// The roster the retained judgment accepted.
    pub fn roster(&self) -> Result<&SourceCompilationRoster, Vec<Diagnostic>> {
        self.accepted
            .as_ref()
            .map(|(_, roster)| roster)
            .ok_or_else(|| {
                vec![
                    Diagnostic::error(
                        "no product route yet: this root selection has no accepted source",
                    )
                    .with_refusal_kind(PublicationRefusalKind::PublicationLifecycleViolation),
                ]
            })
    }

    pub fn accepted(&self) -> Result<&crate::AcceptedTerminalSource, Vec<Diagnostic>> {
        self.accepted_owner().map(Arc::as_ref)
    }

    pub(crate) fn accepted_owner(
        &self,
    ) -> Result<&Arc<crate::AcceptedTerminalSource>, Vec<Diagnostic>> {
        self.accepted
            .as_ref()
            .map(|(accepted, _)| accepted)
            .ok_or_else(|| {
                vec![
                    Diagnostic::error(
                        "no product route yet: this root selection has no accepted source",
                    )
                    .with_refusal_kind(PublicationRefusalKind::PublicationLifecycleViolation),
                ]
            })
    }

    /// Check the package selections against the module the source judgment owns.
    /// This stopping point needs neither a portable envelope nor a native target.
    pub fn check_selections(
        &self,
        authority: Option<&dyn declaration_scope::DeclarationSelectionAuthority>,
        timings: &mut artifacts::compile_timings::CompileTimings,
    ) -> Result<(), Vec<Diagnostic>> {
        let accepted = self.accepted()?;
        check_selection_view(
            accepted.selection_view(),
            accepted.module(),
            authority,
            timings,
        )
    }

    /// Publish the accepted source once, with the declaration authority admitted
    /// for this request. Consumers receive code and evidence, never a producer
    /// callback capable of replacing a failed result.
    pub fn publish(
        &self,
        optimizations: &PsiOptimizationSelections,
        authority: Option<&dyn declaration_scope::DeclarationSelectionAuthority>,
        timings: &mut artifacts::compile_timings::CompileTimings,
    ) -> Result<Arc<CanonicalTerminalArtifact>, Vec<Diagnostic>> {
        self.publish_for(
            PublicationPurpose::Program,
            optimizations,
            authority,
            timings,
        )
    }

    pub fn review_package(
        &self,
        optimizations: &PsiOptimizationSelections,
        authority: Option<&dyn declaration_scope::DeclarationSelectionAuthority>,
        timings: &mut artifacts::compile_timings::CompileTimings,
    ) -> Result<Arc<CanonicalTerminalArtifact>, Vec<Diagnostic>> {
        self.publish_for(
            PublicationPurpose::PackageReview,
            optimizations,
            authority,
            timings,
        )
    }

    fn publish_for(
        &self,
        purpose: PublicationPurpose,
        optimizations: &PsiOptimizationSelections,
        authority: Option<&dyn declaration_scope::DeclarationSelectionAuthority>,
        timings: &mut artifacts::compile_timings::CompileTimings,
    ) -> Result<Arc<CanonicalTerminalArtifact>, Vec<Diagnostic>> {
        self.retain(purpose, optimizations, || {
            let produced = self.accepted()?.prepare_for(purpose, None, timings)?.publish(timings)?;
            let artifact =
                produced.artifact().map_err(|error| {
                    vec![Diagnostic::error(error.to_string()).with_refusal_kind(
                        PublicationRefusalKind::PortableArtifactPublicationFailed,
                    )]
                })?;
            let packet = produced.source_selections().ok_or_else(|| {
                vec![
                    Diagnostic::error("Product publication lost its source declaration selections")
                        .with_refusal_kind(
                            PublicationRefusalKind::PortableArtifactPublicationFailed,
                        ),
                ]
            })?;
            timings.record_result(artifacts::compile_timings::source::CHECK_SELECTIONS, || {
                packet
                    .admit(
                        artifact.view().into(),
                        &psi_authorization::selection_questions::SelectionAuthorities {
                            build: None,
                            product: authority,
                        },
                    )
                    .map_err(|reason| {
                        vec![Diagnostic::error(reason).with_refusal_kind(
                            PublicationRefusalKind::DeclarationSelectionAdmissionFailed,
                        )]
                    })
            })?;
            let accepted = self.accepted()?;
            let roster = self.roster()?;
            let mut exported_data = Vec::with_capacity(roster.exported_data.len());
            for data in &roster.exported_data {
                let mut relocations = Vec::with_capacity(data.relocations.len());
                for reloc in &data.relocations {
                    let target_machine = accepted.machine_of(reloc.target_symbol).ok_or_else(|| {
                        vec![
                            Diagnostic::error(format!(
                                "exported data `{}` callback target was not lowered into Terminal Psi",
                                data.declaration_path
                            ))
                            .with_refusal_kind(
                                PublicationRefusalKind::PortableArtifactPublicationFailed,
                            ),
                        ]
                    })?;
                    relocations.push(psi_publication_records::ExportedDataRelocation {
                        offset: reloc.offset,
                        target_machine,
                    });
                }
                exported_data.push(psi_publication_records::ExportedDataObject {
                    target: data.target.clone(),
                    declaration_path: data.declaration_path.clone(),
                    bytes: data.bytes.clone(),
                    align: data.align,
                    relocations,
                });
            }
            let artifact = produced
                .with_exported_data(exported_data)
                .into_portable_publication()
                .map_err(|error| {
                    vec![Diagnostic::error(error.to_string()).with_refusal_kind(
                        PublicationRefusalKind::PortableArtifactPublicationFailed,
                    )]
                })?;
            Ok(Arc::new(artifact))
        })
    }

    pub fn optimizations(&self) -> &PsiOptimizationSelections {
        &self.optimizations
    }

    pub(crate) fn require_published(&self) -> Result<&CanonicalTerminalArtifact, Vec<Diagnostic>> {
        self.program
            .get()
            .ok_or_else(|| {
                vec![Diagnostic::error(
                    "target compilation requires the shared Terminal program to be published first",
                )
                .with_refusal_kind(PublicationRefusalKind::PublicationLifecycleViolation)]
            })?
            .result
            .as_deref()
            .map_err(Clone::clone)
    }

    fn retain(
        &self,
        purpose: PublicationPurpose,
        optimizations: &PsiOptimizationSelections,
        produce: impl FnOnce() -> Result<Arc<CanonicalTerminalArtifact>, Vec<Diagnostic>>,
    ) -> Result<Arc<CanonicalTerminalArtifact>, Vec<Diagnostic>> {
        if &self.optimizations != optimizations {
            return Err(
                vec![Diagnostic::error(
                "Terminal publication differs from the Product's fixed Psi optimization selection",
            )
            .with_refusal_kind(PublicationRefusalKind::OptimizationSelectionMismatch)],
            );
        }
        let retained = self.program.get_or_init(|| RetainedPublication {
            purpose,
            result: produce(),
        });
        if retained.purpose != purpose {
            return Err(vec![
                Diagnostic::error(
                    "package review and program publication cannot share a cached decision",
                )
                .with_refusal_kind(PublicationRefusalKind::PublicationLifecycleViolation),
            ]);
        }
        retained.result.clone()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use diagnostics::RefusalKind;
    use optimization::PsiOptimization;

    #[test]
    fn package_review_cannot_supply_the_program_cache() {
        let opts = PsiOptimizationSelections::default();
        let publication = SourcePublication::new(opts.clone());
        let _ = publication.retain(PublicationPurpose::PackageReview, &opts, || Err(Vec::new()));
        let error = publication
            .retain(PublicationPurpose::Program, &opts, || {
                panic!("must not retry")
            })
            .unwrap_err();
        assert_eq!(
            error[0].refusal_kind,
            Some(RefusalKind::Publication(
                PublicationRefusalKind::PublicationLifecycleViolation
            ))
        );
    }

    #[test]
    fn publication_keeps_its_projection_and_one_refusal_without_retry() {
        let publication = SourcePublication::new(PsiOptimizationSelections::default());
        let mut attempts = 0;
        for _ in 0..2 {
            let result = publication.retain(
                PublicationPurpose::Program,
                &PsiOptimizationSelections::default(),
                || {
                    attempts += 1;
                    Err(vec![
                        Diagnostic::error("fixed source refusal").with_refusal_kind(
                            PublicationRefusalKind::PortableArtifactPublicationFailed,
                        ),
                    ])
                },
            );
            let error = result.unwrap_err();
            assert_eq!(
                error[0].refusal_kind,
                Some(RefusalKind::Publication(
                    PublicationRefusalKind::PortableArtifactPublicationFailed
                ))
            );
            assert_eq!(error[0].message, "fixed source refusal");
        }
        assert_eq!(attempts, 1);
        let different =
            PsiOptimizationSelections::new([PsiOptimization::ControlFlowCleanup]).unwrap();
        let error = publication
            .retain(PublicationPurpose::Program, &different, || {
                attempts += 1;
                Err(Vec::new())
            })
            .unwrap_err();
        assert_eq!(
            error[0].refusal_kind,
            Some(RefusalKind::Publication(
                PublicationRefusalKind::OptimizationSelectionMismatch
            ))
        );
        assert_eq!(
            attempts, 1,
            "a different projection cannot replace published code or its refusal"
        );
    }

    #[test]
    fn stage06_to_07_publication_preserves_tag2_firewall_b_and_byte_identity() {
        use psi_authorization::{
            ArtifactTrustError, HostProducerTrust, authorize_terminal_artifact,
        };
        use semantic_vocabulary::{FactOriginStage, StageBoundary};
        use terminal_codec::CanonicalTerminalArtifact;

        let source = "
            machine helper(value: u64) -> u64
            requires value > 0u64 && value < 50u64
            ensures result > 0u64 && result < 50u64
            {
                value
            }
            machine entry(input: u64) -> u64
            requires input > 0u64 && input < 50u64
            {
                let checked: u64 = helper(input);
                match input == 0u64 {
                    true -> 0u64,
                    false -> checked + 1u64,
                }
            }
        ";
        let lower_fixture = || {
            let (typed, _) = crate::fixture_trees(
                &[crate::FixtureFile {
                    path: "f6_pub/source.omg",
                    text: source,
                    root: "f6_pub",
                    package: Some(
                        semantic_vocabulary::PackageKeyIdentity::from_digest([0x29; 32]).unwrap(),
                    ),
                    origin: source_admission::SourceOrigin::User,
                    scope: source_provenance::DependencyScope::Product,
                }],
                |_| Vec::new(),
            );
            let prepared = crate::preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
            let entry = prepared
                .trees()
                .realized_machine_named("entry")
                .unwrap()
                .symbol;
            crate::lowering::lower(crate::lowering::CompilationLowering {
                owner: prepared,
                compilation: crate::lowering::Compilation {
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
                publication: terminal_codec::TerminalPublication::Portable,
            })
            .unwrap()
        };

        // Default path: judge_publication -> AcceptedTerminalSource::produce -> into_portable_publication.
        let (default_judgment, _) = crate::checking::judge_publication(
            lower_fixture(),
            PsiOptimizationSelections::default(),
            Default::default(),
        )
        .unwrap();
        let default_accepted =
            crate::AcceptedTerminalSource::from_judgment(default_judgment).unwrap();
        let default_produced = default_accepted
            .produce(Default::default(), &mut Default::default())
            .unwrap();
        let default_artifact = default_produced.into_portable_publication().unwrap();
        let default_bytes = default_artifact.to_bytes();

        // Audited path: judge_publication_with_fact_accounting -> produce -> into_portable_publication + account_publication_boundary.
        let (audited_judgment, _) = crate::checking::judge_publication_with_fact_accounting(
            lower_fixture(),
            PsiOptimizationSelections::default(),
            Default::default(),
        )
        .unwrap();
        let audited_accepted =
            crate::AcceptedTerminalSource::from_judgment(audited_judgment).unwrap();
        let audited_produced = audited_accepted
            .produce(Default::default(), &mut Default::default())
            .unwrap();
        let audited_artifact = audited_produced.into_portable_publication().unwrap();
        let audited_bytes = audited_artifact.to_bytes();

        // Byte-identity invariant: default and audited builds produce byte-identical `.psi`.
        assert_eq!(
            default_bytes, audited_bytes,
            "default and audited publications MUST emit byte-identical .psi bytes"
        );

        // Decoded `.psi` requires host trust (Firewall B).
        let decoded = Arc::new(
            CanonicalTerminalArtifact::from_bytes(&default_bytes)
                .expect("published .psi must decode cleanly"),
        );
        assert!(decoded.requires_host_trust());

        // Stage 06 -> 07 opt-in boundary accounting passes with zero UnexplainedLoss!
        let accounting = audited_accepted
            .closure()
            .account_publication_boundary(&decoded)
            .expect("Stage 06 -> 07 boundary accounting must pass on intact published .psi");
        assert!(!accounting.is_empty());
        for (ledger, report) in &accounting {
            assert_eq!(
                ledger.boundary,
                StageBoundary::new(
                    FactOriginStage::SourceCheck06,
                    FactOriginStage::PsiPublish07
                )
            );
            assert!(report.is_accounting_clean());
            assert_eq!(report.unexplained_loss, 0);
            assert_eq!(report.invalidated_reused_count, 0);
            assert_eq!(report.silent_substitution_count, 0);
        }

        // Firewall B + fail-closed accounting test: stripping PSIOEVD seals changes manifest
        // identity -> ArtifactMismatch AND fails Stage 06 -> 07 accounting with UnexplainedFactLoss!
        let trust = HostProducerTrust::accept("stage07 firewall b test");
        let authorized = authorize_terminal_artifact(Arc::clone(&decoded), Some(&trust)).unwrap();

        let stripped_artifact = CanonicalTerminalArtifact::from_closed_parts(
            decoded.closed_module().clone(),
            decoded.optimization().clone(),
            None,
        )
        .unwrap()
        .with_publication(
            decoded
                .publication_metadata()
                .cloned()
                .expect("published .psi carries publication metadata"),
            None,
        )
        .unwrap();
        assert_ne!(
            stripped_artifact.manifest().identity(),
            decoded.manifest().identity(),
            "stripping PSIOEVD seals must change manifest identity"
        );
        let trust_error = authorized
            .require_artifact(&stripped_artifact)
            .expect_err("authorized handle must reject artifact with stripped PSIOEVD seals");
        assert!(matches!(
            trust_error,
            ArtifactTrustError::ArtifactMismatch { .. }
        ));
        let boundary_errors = audited_accepted
            .closure()
            .account_publication_boundary(&stripped_artifact)
            .expect_err("boundary accounting must fail closed when PSIOEVD seals are stripped");
        assert!(boundary_errors.iter().any(|error| matches!(
            error,
            semantic_vocabulary::FactTransportValidationError::UnexplainedFactLoss { .. }
        )));
    }

    #[test]
    fn stage07_emits_modular_psi_section6_source_free_with_aligned_view() {
        let source = "
            machine helper(value: u64) -> u64
            requires value > 0u64 && value < 50u64
            ensures result > 0u64 && result < 50u64
            {
                value
            }
            machine entry(input: u64) -> u64
            requires input > 0u64 && input < 50u64
            {
                helper(input)
            }
        ";
        let (typed, _) = crate::fixture_trees(
            &[crate::FixtureFile {
                path: "sec6_pub/source.omg",
                text: source,
                root: "sec6_pub",
                package: Some(
                    semantic_vocabulary::PackageKeyIdentity::from_digest([0x31; 32]).unwrap(),
                ),
                origin: source_admission::SourceOrigin::User,
                scope: source_provenance::DependencyScope::Product,
            }],
            |_| Vec::new(),
        );
        let prepared = crate::preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
        let entry = prepared
            .trees()
            .realized_machine_named("entry")
            .unwrap()
            .symbol;
        let lowered = crate::lowering::lower(crate::lowering::CompilationLowering {
            owner: prepared,
            compilation: crate::lowering::Compilation {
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
            publication: terminal_codec::TerminalPublication::Portable,
        })
        .unwrap();
        let (judgment, _) = crate::checking::judge_publication(
            lowered,
            PsiOptimizationSelections::default(),
            Default::default(),
        )
        .unwrap();
        let accepted = crate::AcceptedTerminalSource::from_judgment(judgment).unwrap();

        // Source-free emission directly from CheckedProgram:
        let (checked_modular_bytes, checked_summary) =
            crate::emit_modular_psi_from_checked_program(accepted.closure())
                .expect("emit modular PSIMOD from CheckedProgram");

        // Source-free emission from ProducedTerminalProgram:
        let produced = accepted
            .produce(Default::default(), &mut Default::default())
            .unwrap();
        let (produced_modular_bytes, produced_summary) = produced
            .emit_modular_psi_with_summary()
            .expect("emit modular PSIMOD from ProducedTerminalProgram");

        assert_eq!(checked_summary, produced_summary);
        assert_eq!(checked_modular_bytes, produced_modular_bytes);
        assert!(produced_summary.machine_summaries.len() >= 2);

        // O(summary size) load without decoding PSITERM bodies + explicit host trust admission.
        let summary_slice = terminal_codec::slice_interface_summary_bytes(&produced_modular_bytes)
            .expect("slice Section 6");
        let policy =
            terminal_codec::InterfaceSummaryTrustPolicy::authorize_summary(&produced_summary);
        let admitted = terminal_codec::load_psi_interface_summary(
            &produced_modular_bytes,
            &policy,
            terminal_codec::PsiLoadLimits {
                max_input_bytes: Some((summary_slice.len() + 64) as u64),
                work_units: terminal_codec::DEFAULT_LOAD_WORK_UNITS,
            },
        )
        .expect("admit Section 6 summary from Stage 07 PSIMOD container");
        assert_eq!(admitted.section(), &produced_summary);

        // Untrusted policy fails closed (`stage_trust.md`).
        assert!(matches!(
            terminal_codec::load_psi_interface_summary(
                &produced_modular_bytes,
                &terminal_codec::InterfaceSummaryTrustPolicy::default(),
                terminal_codec::PsiLoadLimits::default(),
            ),
            Err(terminal_codec::InterfaceSummaryError::UntrustedArtifact(_))
        ));

        // Zero-copy 64-byte-aligned view over the emitted machines.
        let aligned = terminal_codec::encode_aligned_machine_summaries(&produced_summary)
            .expect("encode aligned view");
        let aligned_policy = terminal_codec::InterfaceSummaryTrustPolicy::authorize_exact(
            aligned.trusted_artifact(),
        );
        let view =
            terminal_codec::AlignedMachineSummaryView::open(aligned.as_bytes(), &aligned_policy)
                .expect("open zero-copy aligned view");
        assert_eq!(view.len(), produced_summary.machine_summaries.len());
        for expected in &produced_summary.machine_summaries {
            assert_eq!(view.lookup(expected.decl_id), Some(*expected));
        }
    }
}
