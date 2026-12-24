// Rejoins dependency-owned default provider selections from a completed `PackageBuildHandoff` after verifying source custody and deployment target match.

use crate::package::provider_selections::VerifiedSourceTable;
use crate::package::{PackageBuildHandoff, PackageCompilationInputs, SelectedPaths};
use diagnostics::Diagnostic;
use retained_product_selections::{
    RetainedOperatorFamily, RetainedProviderSelection, RetainedProviderSubject,
};
use source_admission::RetainedDeclaration;
use source_admission::SourceFile;
use source_admission::SourceResolutionStratum;

pub(in crate::package) struct CompletedProviderDefaults<'a> {
    supplier: &'a PackageBuildHandoff, // Guaranteed to have non-empty `provider_selections` and a present `selection_observation`.
}

impl<'a> CompletedProviderDefaults<'a> {
    pub(in crate::package) fn from_package(
        bundle: &'a PackageBuildHandoff,
    ) -> Result<Option<Self>, &'static str> {
        if bundle.provider_selections().is_empty() {
            return Ok(None);
        }
        bundle
            .selection_observation()
            .ok_or("package defaults have no completed Build observation")?;
        Ok(Some(Self { supplier: bundle }))
    }

    fn selections(&self) -> &[RetainedProviderSelection] {
        self.supplier.provider_selections()
    }

    // The consumer may check entries for other targets. It can only
    // install defaults from the deployment that supplied these sources.
    fn applies_to_deployment(&self, selection: &RetainedProviderSelection) -> bool {
        selection.target.is_none_or(|target| {
            target.canonical_name() == self.supplier.target().target_name()
                || target == semantic_vocabulary::source_selections::ProductTarget::Interpreter
        })
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn reached_source_seeds_into(
        &self,
        inputs: &PackageCompilationInputs,
        toolchain_filesystem: &build_consent::source_acquisition::capture::SourceFileSystem,
        package_sliced: bool,
        selected_paths: Option<&SelectedPaths<'_>>,
        verified_sources: &mut VerifiedSourceTable,
        needed_sources: &mut Vec<source_text::SourceId>,
        seed_indices: &mut Vec<usize>,
    ) -> Result<(), Vec<Diagnostic>> {
        for selection in self.selections() {
            // Reachability controls seed emission only. Even an unreached
            // selection must pass every declaration and application check.
            let start = seed_indices.len();
            let mut subject_reached = !package_sliced || selected_paths.is_none();
            let mut admit = |source: &SourceFile,
                             is_subject: bool|
             -> Result<(), Vec<Diagnostic>> {
                let entry_index = inputs.admit_retained_product_source_entry_index_in(
                    self.supplier,
                    source,
                    toolchain_filesystem,
                    verified_sources,
                )?;
                if verified_sources.admitted_stratum(entry_index) == SourceResolutionStratum::Base {
                    if is_subject && !subject_reached {
                        let path = verified_sources.admitted_path(entry_index);
                        subject_reached =
                            selected_paths.is_some_and(|selected| selected.contains(path));
                    }
                    seed_indices.push(entry_index);
                }
                Ok(())
            };
            for declaration in selection.subject.declarations() {
                admit(declaration.source(), true)?;
            }
            for declaration in selection.record_declarations() {
                admit(declaration.source(), false)?;
            }
            for (is_subject, application) in [
                (true, selection.subject.application()),
                (false, selection.provider_application.as_ref()),
            ] {
                let Some(application) = application else {
                    continue;
                };
                needed_sources.clear();
                needed_sources.extend(application.declaration_spans().map(|span| span.source_id));
                if needed_sources.len() > 1 {
                    if !needed_sources.is_sorted_by_key(|source_id| source_id.0) {
                        needed_sources.sort_unstable_by_key(|source_id| source_id.0);
                    }
                    needed_sources.dedup();
                }
                for &source_id in needed_sources.iter() {
                    let file = application.sources.get(source_id).ok_or_else(|| {
                        vec![
                            Diagnostic::error(
                                "internal compiler error: saved application references a foreign source location",
                            )
                            .with_refusal_kind(
                                diagnostics::BuildRefusalKind::PackageConstructionInvalid,
                            ),
                        ]
                    })?;
                    admit(file, is_subject)?;
                }
            }
            // Drop the seeds we pushed for this selection if its subject wasn't reached or
            // targets another deployment, after all custody checks above have already run.
            if !subject_reached || !self.applies_to_deployment(selection) {
                seed_indices.truncate(start);
            }
        }
        Ok(())
    }

    pub(in crate::package) fn admit_with_cache(
        &self,
        inputs: &PackageCompilationInputs,
        verified_sources: &mut VerifiedSourceTable,
    ) -> Result<Vec<RetainedProviderSelection>, Vec<Diagnostic>> {
        self.admit_with_cache_for_targets(inputs, verified_sources, &[])
    }

    pub(in crate::package) fn admit_with_cache_for_targets(
        &self,
        inputs: &PackageCompilationInputs,
        verified_sources: &mut VerifiedSourceTable,
        peer_handoff_targets: &[&str],
    ) -> Result<Vec<RetainedProviderSelection>, Vec<Diagnostic>> {
        inputs.admit_provider_activation(self.supplier)?;
        let mut selections = Vec::with_capacity(self.selections().len());
        for selection in self.selections() {
            let mut selected = selection.clone();
            match &mut selected.subject {
                RetainedProviderSubject::Declaration {
                    declaration,
                    application,
                    ..
                } => {
                    *declaration = self.admit_declaration(inputs, declaration, verified_sources)?;
                    if let Some(application) = application {
                        *application = inputs.admit_retained_product_application_indexed(
                            self.supplier,
                            application,
                            verified_sources,
                        )?;
                    }
                }
                RetainedProviderSubject::OperatorFamily(family) => {
                    let mut members = family.coordinates().to_vec();
                    for member in &mut members {
                        member.declaration =
                            self.admit_declaration(inputs, &member.declaration, verified_sources)?;
                    }
                    *family = RetainedOperatorFamily::new(family.canonical_path.clone(), members)
                        .map_err(|reason| {
                        vec![Diagnostic::error(reason).with_refusal_kind(
                            diagnostics::BuildRefusalKind::PackageConstructionInvalid,
                        )]
                    })?;
                }
            }
            for declaration in selected
                .record_constants
                .iter_mut()
                .chain(std::iter::once(&mut selected.provider))
            {
                *declaration = self.admit_declaration(inputs, declaration, verified_sources)?;
            }
            if let Some(application) = &mut selected.provider_application {
                *application = inputs.admit_retained_product_application_indexed(
                    self.supplier,
                    application,
                    verified_sources,
                )?;
            }
            let covered_by_peer_handoff = selected.target.is_some_and(|target| {
                let name = target.canonical_name();
                name != self.supplier.target().target_name() && peer_handoff_targets.contains(&name)
            });
            let same_source_as_subject = selected
                .subject
                .declarations()
                .any(|subject| subject.source().path == selected.provider.source().path);
            if self.applies_to_deployment(&selected)
                || (!peer_handoff_targets.is_empty()
                    && !covered_by_peer_handoff
                    && same_source_as_subject)
            {
                selections.push(selected);
            }
        }
        Ok(selections)
    }

    fn admit_declaration(
        &self,
        inputs: &PackageCompilationInputs,
        anchor: &RetainedDeclaration,
        verified_sources: &mut VerifiedSourceTable,
    ) -> Result<RetainedDeclaration, Vec<Diagnostic>> {
        inputs.admit_retained_product_declaration_indexed(self.supplier, anchor, verified_sources)
    }
}
