//! Check the complete Build program before its activation. The host may
//! inspect the checked program to admit filesystem access before publishing it.
use crate::compile_time_invocations::{InvocationSourceConsent, SourceCompletionAccounting};
use crate::driver::judge_lowered_source;
use crate::driver::prepare_typed_source::{
    InvocationProviders, SourceAdmission, SourcePreparationFailure, SourcePreparationRequest,
};
use crate::driver::resolve_and_type::ResolveAndTypeRequest;
use crate::source_state::TypedTrees;
use crate::{CompileTimings, ParsedStageSources, SourcePreparation};
use checked_program_to_psi as production;
use checked_program_to_psi::{
    AcceptedTerminalSource, PreparedTerminalPublication, ProducedTerminalProgram,
};
use declaration_scope::PackageDeclarationScope;
use diagnostics::{Diagnostic, DriverRefusalKind};
use lowered_source_publication::Compilation as TerminalSourceCompilation;
use prepared_source::ConstantRead;
use semantic_vocabulary::PackageKeyIdentity;
pub(super) mod imports;
use source_text::{SourceId, Span};
use std::sync::Arc;
use symbols::SymbolHandle;

/// A Build import without a supplied module binding for this invocation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PendingBuildImport {
    pub source: SourceId,
    pub span: Span,
    pub target: crate::SourceImportTarget,
    pub declarations: Vec<Span>,
}

/// The parsed files selected by the package capture, including an explicit Build entry.
pub struct BuildStageSource {
    pub parsed: ParsedStageSources,
    pub build_sources: Vec<SourceId>,
    pub pending_imports: Vec<PendingBuildImport>,
    pub entry: source_text::SourceSpan,
}

/// Body and provider roots fixed for one Build activation or its recheck.
#[derive(Clone, Copy)]
pub struct BuildSourceCheck<'a> {
    pub providers: &'a crate::InterpretedProviderSelections,
    /// A directly checked Build owns every declaration in its entry file.
    /// A dependency activation checks only the entry and what it reaches.
    pub check_entry_file: bool,
}

/// The complete typed source of one Build invocation.
pub struct TypedBuildInterval {
    pub program: Arc<TypedTrees>,
}

/// Source selected for declaration queries issued by a suspended Build.
pub struct ProductDeclarationSource(BuildStageSource);

/// Exact assembled input frontier of a `ProductDeclarationSource`.
///
/// Two assembled declaration queries with the same base inputs and identical
/// frontiers feed identical inputs into `ProductDeclarationSource::prepare`.
#[derive(Clone, PartialEq, Eq)]
pub struct ProductDeclarationFrontier {
    roots: Vec<SourceId>,
    selected_files: Vec<(
        SourceId,
        std::path::PathBuf,
        source_provenance::DependencyScope,
        Option<PackageKeyIdentity>,
    )>,
    imports: Vec<crate::representations::source_symbols::SourceScopedTopLevelBinding>,
    build_sources: Vec<SourceId>,
    pending_imports: Vec<PendingBuildImport>,
    entry: source_text::SourceSpan,
}

impl ProductDeclarationSource {
    pub fn new(source: BuildStageSource) -> Self {
        Self(source)
    }

    pub fn parsed(&self) -> &ParsedStageSources {
        &self.0.parsed
    }

    pub fn frontier(&self) -> ProductDeclarationFrontier {
        let mut selected_files: Vec<_> = self
            .0
            .parsed
            .files
            .selected_files()
            .map(|file| {
                (
                    file.source_id,
                    file.path.clone(),
                    file.dependency_scope,
                    file.package_identity,
                )
            })
            .collect();
        if selected_files.len() > 1
            && !selected_files.is_sorted_by_key(|(source_id, _, _, _)| source_id.0)
        {
            selected_files.sort_unstable_by_key(|(source_id, _, _, _)| source_id.0);
        }
        let mut build_sources = self.0.build_sources.clone();
        if build_sources.len() > 1 {
            if !build_sources.is_sorted_by_key(|source_id| source_id.0) {
                build_sources.sort_unstable_by_key(|source_id| source_id.0);
            }
            build_sources.dedup();
        }
        ProductDeclarationFrontier {
            roots: self.0.parsed.roots.clone(),
            selected_files,
            imports: self.0.parsed.imports.clone(),
            build_sources,
            pending_imports: self.0.pending_imports.clone(),
            entry: self.0.entry,
        }
    }

    pub fn prepare(
        self,
        preparation: &SourcePreparation,
        host: &'static str,
        authority: Option<Arc<PackageDeclarationScope>>,
    ) -> Result<crate::compile_product::ProductDeclarations, Vec<Diagnostic>> {
        self.prepare_with_timings(preparation, host, authority, &mut CompileTimings::default())
    }

    pub fn prepare_with_timings(
        self,
        preparation: &SourcePreparation,
        host: &'static str,
        authority: Option<Arc<PackageDeclarationScope>>,
        timings: &mut CompileTimings,
    ) -> Result<crate::compile_product::ProductDeclarations, Vec<Diagnostic>> {
        self.prepare_for_entry_files_with_timings(preparation, host, authority, Vec::new(), timings)
    }

    /// Resolve and type declarations for Product queries, completing machine
    /// bodies only in `entry_files` (such as Build files carrying executed
    /// provider selection occurrences for successor admission).
    pub fn prepare_for_entry_files(
        self,
        preparation: &SourcePreparation,
        host: &'static str,
        authority: Option<Arc<PackageDeclarationScope>>,
        entry_files: Vec<SourceId>,
    ) -> Result<crate::compile_product::ProductDeclarations, Vec<Diagnostic>> {
        self.prepare_for_entry_files_with_timings(
            preparation,
            host,
            authority,
            entry_files,
            &mut CompileTimings::default(),
        )
    }

    pub fn prepare_for_entry_files_with_timings(
        self,
        _preparation: &SourcePreparation,
        host: &'static str,
        authority: Option<Arc<PackageDeclarationScope>>,
        entry_files: Vec<SourceId>,
        timings: &mut CompileTimings,
    ) -> Result<crate::compile_product::ProductDeclarations, Vec<Diagnostic>> {
        let entry = self.0.entry_declaration();
        let _ = imports::DeferredBuildImports::new(self.0.pending_imports)?;
        let mut request = self.0.parsed.into_request(
            host,
            source_provenance::DependencyScope::Build,
            self.0.entry.source_id,
        )?;
        request.selection_authority = authority;
        request.body_demand =
            crate::driver::resolve_and_type::BodyDemandRequest::DeclarationEntryFiles(entry_files);
        let checkpoint = request
            .with_build_entry(entry.as_ref())
            .prepare_declarations(timings)?;
        Ok(crate::compile_product::ProductDeclarations::new(
            checkpoint.shared_typed(),
        ))
    }
}

impl BuildStageSource {
    /// Only free machines in the initial entry file declare profiles.
    pub const PROFILE_PREFIX: &'static str = "build_profile_";

    pub fn prepare(
        self,
        preparation: &SourcePreparation,
        host: &'static str,
        authority: Option<Arc<PackageDeclarationScope>>,
        check: BuildSourceCheck<'_>,
    ) -> Result<TypedBuildInterval, Vec<Diagnostic>> {
        self.prepare_with_timings(
            preparation,
            host,
            authority,
            check,
            &mut CompileTimings::default(),
        )
    }

    pub fn prepare_with_timings(
        self,
        preparation: &SourcePreparation,
        host: &'static str,
        authority: Option<Arc<PackageDeclarationScope>>,
        check: BuildSourceCheck<'_>,
        timings: &mut CompileTimings,
    ) -> Result<TypedBuildInterval, Vec<Diagnostic>> {
        let program =
            self.typed_source_scoped(&preparation.frontends, host, authority, check, timings)?;
        program
            .check_build_provider_declarations()
            .map_err(|error| vec![error])?;
        Ok(TypedBuildInterval { program })
    }

    /// Rejoin the selected Build entry in the assembled Product sources so the
    /// Build evaluator can check the constants demanded by that entry.
    pub fn rejoin_build_entry(
        self,
        frontends: &crate::SourceFrontends,
        host: &'static str,
        authority: Option<Arc<PackageDeclarationScope>>,
        subject: Option<PackageKeyIdentity>,
        declaration: &source_admission::RetainedDeclaration,
        check: BuildSourceCheck<'_>,
        timings: &mut CompileTimings,
    ) -> Result<(Arc<TypedTrees>, SymbolHandle), Vec<Diagnostic>> {
        let typed = self.typed_source_scoped(frontends, host, authority, check, timings)?;
        let entry = crate::source_state::source_subjects::rejoin_build_activation(
            &typed,
            subject,
            declaration,
        )
        .map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(DriverRefusalKind::BuildActivationInvalid),
            ]
        })?;
        Ok((typed, entry))
    }

    fn entry_declaration(&self) -> Option<source_admission::RetainedDeclaration> {
        self.parsed.files.get(self.entry.source_id).map(|file| {
            source_admission::RetainedDeclaration::from_source_occurrence(
                file.clone(),
                self.entry.span,
                symbols::SymbolKind::Machine,
            )
        })
    }

    fn typed_source_scoped(
        self,
        frontends: &crate::SourceFrontends,
        host: &'static str,
        authority: Option<Arc<PackageDeclarationScope>>,
        check: BuildSourceCheck<'_>,
        timings: &mut CompileTimings,
    ) -> Result<Arc<TypedTrees>, Vec<Diagnostic>> {
        let checkpoint = self
            .request(frontends, host, authority, check)?
            .prepare(timings)?;
        Ok(checkpoint.shared_typed())
    }

    fn request(
        self,
        frontends: &crate::SourceFrontends,
        host: &'static str,
        authority: Option<Arc<PackageDeclarationScope>>,
        check: BuildSourceCheck<'_>,
    ) -> Result<ResolveAndTypeRequest, Vec<Diagnostic>> {
        let entry_span = self.entry;
        let subject_files: Vec<_> = self
            .parsed
            .files
            .selected_files()
            .filter(|file| {
                file.dependency_scope == source_provenance::DependencyScope::Build
                    && ((file.origin == source_admission::SourceOrigin::User
                        && check.check_entry_file
                        && file.source_id == entry_span.source_id)
                        || (file.origin == source_admission::SourceOrigin::Toolchain
                            && source_admission::source_identity::is_build_prelude_path(
                                &file.path,
                            )))
            })
            .map(|file| file.source_id)
            .collect();
        let entry = self.entry_declaration();
        let pending = imports::DeferredBuildImports::new(self.pending_imports)?;
        let providers = check.providers;
        let mut provider_conformances =
            Vec::with_capacity(providers.overrides.len() + providers.defaults.len());
        for choice in &providers.overrides {
            provider_conformances.push((
                choice.provider.source().path.clone(),
                choice.provider.span(),
            ));
        }
        for choice in &providers.defaults {
            if !providers.overrides.is_empty()
                && providers
                    .overrides
                    .iter()
                    .any(|selected| selected.subject == choice.subject)
            {
                continue;
            }
            provider_conformances.push((
                choice.provider.source().path.clone(),
                choice.provider.span(),
            ));
        }
        let mut request = self.parsed.into_request(
            host,
            source_provenance::DependencyScope::Build,
            self.entry.source_id,
        )?;
        request.frontends = frontends.clone();
        request.core_scope = crate::driver::resolve_and_type::PrecheckedCoreScope {
            optimizations: Default::default(),
            target_profiles: vec![host.to_owned()],
        };
        request.selection_authority = authority;
        request.body_demand = crate::driver::resolve_and_type::BodyDemandRequest::BuildDemand {
            entry_machine: entry_span,
            subject_files,
            provider_conformances,
            pending,
        };
        Ok(request.with_build_entry(entry.as_ref()))
    }
}

pub struct BuildInvocationJudgment {
    pub invocation: CheckedBuildInvocation,
    pub constants: Vec<ConstantRead>,
    pub accounting: SourceCompletionAccounting,
    pub declaration_usage: crate::DeclarationUsageAdvisories,
}

/// Carries the source consent used to check this invocation through publication.
pub struct CheckedBuildInvocation {
    accepted: AcceptedTerminalSource,
    invocation_sources: Option<Arc<dyn InvocationSourceConsent>>,
}

impl CheckedBuildInvocation {
    pub fn judge(
        typed: &TypedTrees,
        entry: SymbolHandle,
        subjects: &[Option<PackageKeyIdentity>],
        declaration_scope: Option<Arc<PackageDeclarationScope>>,
        invocation_sources: Option<Arc<dyn InvocationSourceConsent>>,
        providers: &crate::InterpretedProviderSelections,
    ) -> Result<BuildInvocationJudgment, SourcePreparationFailure> {
        Self::judge_with_timings(
            typed,
            entry,
            subjects,
            declaration_scope,
            invocation_sources,
            providers,
            &mut CompileTimings::default(),
        )
    }

    pub fn judge_with_timings(
        typed: &TypedTrees,
        entry: SymbolHandle,
        subjects: &[Option<PackageKeyIdentity>],
        declaration_scope: Option<Arc<PackageDeclarationScope>>,
        invocation_sources: Option<Arc<dyn InvocationSourceConsent>>,
        providers: &crate::InterpretedProviderSelections,
        timings: &mut CompileTimings,
    ) -> Result<BuildInvocationJudgment, SourcePreparationFailure> {
        use crate::compile_product::provider_declarations;
        use source_provenance::DependencyScope;

        let uncharged = |diagnostics| SourcePreparationFailure {
            diagnostics,
            accounting: Default::default(),
        };
        // The complete entry file belongs to a subject Build. Other files enter
        // this private program through the declarations the entry and its selected
        // providers actually need. Product checks have their own full subjects.
        let build_invocation_entry = typed
            .symbols
            .symbol_provenance_source_span(entry)
            .ok_or_else(|| {
                uncharged(vec![
                    Diagnostic::error("Build entry has no matching source declaration")
                        .with_refusal_kind(DriverRefusalKind::BuildActivationInvalid),
                ])
            })?;
        let mut program = typed.clone();
        program.build_invocation_entry = Some(build_invocation_entry);
        let overrides = provider_declarations::rejoin_in_scope(
            &mut program,
            &providers.overrides,
            DependencyScope::Build,
            false,
        )
        .map_err(uncharged)?;
        let defaults = provider_declarations::rejoin_in_scope(
            &mut program,
            &providers.defaults,
            DependencyScope::Build,
            true,
        )
        .map_err(uncharged)?;
        let mut roots = Vec::with_capacity(overrides.len() + defaults.len());
        roots.extend(
            overrides
                .iter()
                .chain(&defaults)
                .map(|choice| choice.provider_type.symbol),
        );
        let compilation = TerminalSourceCompilation {
            declaration_metadata: &[],
            entries: &[entry],
            subjects,
            purpose: DependencyScope::Build,
            selected: &roots,
            calling: None,
            providers: None,
            bindings: &[],
            supplies: &[],
        };
        let request = SourcePreparationRequest {
            program,
            accounting: Default::default(),
            admission: SourceAdmission {
                invocation_sources: invocation_sources.clone(),
                layout_selection_authority: declaration_scope,
                ..Default::default()
            },
            compilation,
        };
        let judged = request.judge_with_timings(
            terminal_codec::TerminalPublication::Invocation,
            InvocationProviders {
                targets: &[
                    semantic_vocabulary::source_selections::ProductTarget::Interpreter
                        .canonical_name(),
                ],
                overrides: &overrides,
                defaults: &defaults,
            },
            timings,
        )?;
        let constants = judged.accepted.constants_read();
        let mut build_roots = Vec::with_capacity(1 + roots.len());
        build_roots.push(entry);
        build_roots.extend(roots);
        let mut declaration_usage = crate::DeclarationUsageAdvisories::default();
        timings.record_result(
            artifacts::compile_timings::StageMeta::new(
                "Build/declaration usage",
                "AcceptedTerminalSource",
                "DeclarationUsageAdvisories",
            ),
            || {
                declaration_usage
                    .observe(
                        judged.accepted.source(),
                        subjects,
                        DependencyScope::Build,
                        &build_roots,
                        &[],
                    )
                    .map_err(|reason| {
                        uncharged(vec![Diagnostic::error(reason).with_refusal_kind(
                            DriverRefusalKind::DeclarationUsageObservationFailed,
                        )])
                    })
            },
        )?;
        Ok(BuildInvocationJudgment {
            invocation: Self {
                accepted: judged.accepted,
                invocation_sources,
            },
            constants,
            accounting: judged.accounting,
            declaration_usage,
        })
    }

    pub fn accepted(&self) -> &AcceptedTerminalSource {
        &self.accepted
    }

    pub fn prepare_publication(self) -> Result<PreparedBuildInvocation, Vec<Diagnostic>> {
        self.prepare_publication_with_timings(&mut CompileTimings::default())
    }

    pub fn prepare_publication_with_timings(
        self,
        timings: &mut CompileTimings,
    ) -> Result<PreparedBuildInvocation, Vec<Diagnostic>> {
        let publication = self
            .accepted
            .prepare_publication_timed(self.invocation_sources.as_deref(), timings)?;
        Ok(PreparedBuildInvocation {
            accepted: self.accepted,
            publication,
        })
    }
}

/// Keeps the host operations inspected during admission with the code that will run.
pub struct PreparedBuildInvocation {
    accepted: AcceptedTerminalSource,
    publication: PreparedTerminalPublication,
}

impl PreparedBuildInvocation {
    pub fn uses_build_filesystem(&self) -> bool {
        self.publication.uses_build_filesystem()
    }

    pub fn publish(
        self,
    ) -> Result<(AcceptedTerminalSource, ProducedTerminalProgram), Vec<Diagnostic>> {
        self.publish_with_timings(&mut CompileTimings::default())
    }

    pub fn publish_with_timings(
        self,
        timings: &mut CompileTimings,
    ) -> Result<(AcceptedTerminalSource, ProducedTerminalProgram), Vec<Diagnostic>> {
        let produced = self.publication.publish(timings)?;
        Ok((self.accepted, produced))
    }
}

impl crate::StageSource<'_> {
    /// Check the selected package and the declared implementation before installing its code in Build.
    pub fn produce_build_provider(
        self,
        deployment: &str,
        declaration_path: &str,
    ) -> Result<production::ProducedBuildProvider, Vec<Diagnostic>> {
        let package = self.product.subject.ok_or_else(|| {
            vec![
                Diagnostic::error("Build provider production requires an acquired package")
                    .with_refusal_kind(DriverRefusalKind::MissingNamedPackage),
            ]
        })?;
        if !self.product.calling_targets.contains(&deployment) {
            return Err(vec![
                Diagnostic::error(format!(
                    "Build provider source did not select deployment target `{deployment}`"
                ))
                .with_refusal_kind(DriverRefusalKind::UnselectedDeploymentTarget),
            ]);
        }
        let mut timings = crate::CompileTimings::default();
        let (product, resolved) = self.resolve(&mut timings)?;
        let checked = product.judge(
            resolved,
            crate::compile_product::ProductEntry::BuildBindings,
            &mut SourceCompletionAccounting::default(),
            &mut timings,
        )?;
        let publication = checked.terminal_publication();
        let accepted = publication.accepted()?;
        let supply = AcceptedTerminalSource::build_backing_supply(
            accepted.source(),
            package,
            declaration_path,
        )?;
        let mut roster = publication.unpublished_roster()?.clone();
        if !roster.supplies.contains(&supply) {
            roster.supplies.push(supply);
        }
        let supplied = judge_lowered_source::SourcePublication::judge(
            accepted.prepared().clone(),
            roster,
            publication.optimizations()?.clone(),
            &mut timings,
        )?;
        supplied
            .accepted()?
            .produce_build_provider(package, declaration_path)
    }
}
