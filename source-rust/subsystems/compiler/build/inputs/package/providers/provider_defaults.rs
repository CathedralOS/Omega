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

#[derive(Clone, Copy)]
pub(crate) struct ReachedSourceSeedContext<'a, 'b> {
    pub(crate) inputs: &'a PackageCompilationInputs,
    pub(crate) toolchain_filesystem:
        &'a build_consent::source_acquisition::capture::SourceFileSystem,
    pub(crate) package_sliced: bool,
    pub(crate) selected_paths: Option<&'a SelectedPaths<'b>>,
    pub(crate) custody_verified: bool,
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

    pub(crate) fn reached_source_seeds_into(
        &self,
        ctx: ReachedSourceSeedContext<'_, '_>,
        verified_sources: &mut VerifiedSourceTable,
        needed_sources: &mut Vec<source_text::SourceId>,
        seed_indices: &mut Vec<usize>,
    ) -> Result<(), Vec<Diagnostic>> {
        let ReachedSourceSeedContext {
            inputs,
            toolchain_filesystem,
            package_sliced,
            selected_paths,
            custody_verified,
        } = ctx;
        for selection in self.selections() {
            let applies = self.applies_to_deployment(selection);
            if custody_verified && !applies {
                continue;
            }
            // Reachability controls seed emission only. Even an unreached
            // selection must pass every declaration and application check on
            // the first sweep.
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
        let mut needed_sources = Vec::new();
        let mut subject_indices = Vec::new();
        for selection in self.selections() {
            let covered_by_peer_handoff = selection.target.is_some_and(|target| {
                let name = target.canonical_name();
                name != self.supplier.target().target_name() && peer_handoff_targets.contains(&name)
            });
            let keep_by_target = self.applies_to_deployment(selection);
            let needs_peer_check =
                !keep_by_target && !peer_handoff_targets.is_empty() && !covered_by_peer_handoff;
            if !keep_by_target && !needs_peer_check {
                match &selection.subject {
                    RetainedProviderSubject::Declaration {
                        declaration,
                        application,
                        ..
                    } => {
                        let _ = inputs.verify_retained_product_declaration_indexed(
                            self.supplier,
                            declaration,
                            verified_sources,
                        )?;
                        if let Some(application) = application {
                            inputs.verify_retained_product_application_indexed(
                                self.supplier,
                                application,
                                verified_sources,
                                &mut needed_sources,
                            )?;
                        }
                    }
                    RetainedProviderSubject::OperatorFamily(family) => {
                        for member in family.coordinates() {
                            let _ = inputs.verify_retained_product_declaration_indexed(
                                self.supplier,
                                &member.declaration,
                                verified_sources,
                            )?;
                        }
                    }
                }
                for declaration in selection
                    .record_constants
                    .iter()
                    .chain(std::iter::once(&selection.provider))
                {
                    let _ = inputs.verify_retained_product_declaration_indexed(
                        self.supplier,
                        declaration,
                        verified_sources,
                    )?;
                }
                if let Some(application) = &selection.provider_application {
                    inputs.verify_retained_product_application_indexed(
                        self.supplier,
                        application,
                        verified_sources,
                        &mut needed_sources,
                    )?;
                }
                continue;
            }
            if needs_peer_check {
                subject_indices.clear();
                for declaration in selection.subject.declarations() {
                    let subject_index = inputs.verify_retained_product_declaration_indexed(
                        self.supplier,
                        declaration,
                        verified_sources,
                    )?;
                    subject_indices.push(subject_index);
                }
                let provider_index = inputs.verify_retained_product_declaration_indexed(
                    self.supplier,
                    &selection.provider,
                    verified_sources,
                )?;
                let provider_path = verified_sources.admitted_path(provider_index);
                let same_source_as_subject = subject_indices.iter().any(|&subject_index| {
                    verified_sources.admitted_path(subject_index) == provider_path
                });
                if !same_source_as_subject {
                    if let Some(application) = selection.subject.application() {
                        inputs.verify_retained_product_application_indexed(
                            self.supplier,
                            application,
                            verified_sources,
                            &mut needed_sources,
                        )?;
                    }
                    for declaration in &selection.record_constants {
                        let _ = inputs.verify_retained_product_declaration_indexed(
                            self.supplier,
                            declaration,
                            verified_sources,
                        )?;
                    }
                    if let Some(application) = &selection.provider_application {
                        inputs.verify_retained_product_application_indexed(
                            self.supplier,
                            application,
                            verified_sources,
                            &mut needed_sources,
                        )?;
                    }
                    continue;
                }
            }
            let mut selected = selection.clone();
            match &mut selected.subject {
                RetainedProviderSubject::Declaration {
                    declaration,
                    application,
                    ..
                } => {
                    let declaration_index = inputs.verify_retained_product_declaration_indexed(
                        self.supplier,
                        declaration,
                        verified_sources,
                    )?;
                    if !verified_sources.is_identity_entry(declaration_index, declaration.source())
                    {
                        *declaration =
                            self.admit_declaration(inputs, declaration, verified_sources)?;
                    }
                    if let Some(application) = application {
                        let all_identity = inputs.verify_retained_product_application_identity(
                            self.supplier,
                            application,
                            verified_sources,
                            &mut needed_sources,
                        )?;
                        if !all_identity {
                            *application = inputs.admit_retained_product_application_indexed(
                                self.supplier,
                                application,
                                verified_sources,
                            )?;
                        }
                    }
                }
                RetainedProviderSubject::OperatorFamily(family) => {
                    let mut changed = false;
                    for member in family.coordinates() {
                        let member_index = inputs.verify_retained_product_declaration_indexed(
                            self.supplier,
                            &member.declaration,
                            verified_sources,
                        )?;
                        if !verified_sources
                            .is_identity_entry(member_index, member.declaration.source())
                        {
                            changed = true;
                        }
                    }
                    if changed {
                        let mut members = family.coordinates().to_vec();
                        for member in &mut members {
                            member.declaration = self.admit_declaration(
                                inputs,
                                &member.declaration,
                                verified_sources,
                            )?;
                        }
                        *family =
                            RetainedOperatorFamily::new(family.canonical_path.clone(), members)
                                .map_err(|reason| {
                                    vec![Diagnostic::error(reason).with_refusal_kind(
                                        diagnostics::BuildRefusalKind::PackageConstructionInvalid,
                                    )]
                                })?;
                    }
                }
            }
            for declaration in selected
                .record_constants
                .iter_mut()
                .chain(std::iter::once(&mut selected.provider))
            {
                let declaration_index = inputs.verify_retained_product_declaration_indexed(
                    self.supplier,
                    declaration,
                    verified_sources,
                )?;
                if !verified_sources.is_identity_entry(declaration_index, declaration.source()) {
                    *declaration = self.admit_declaration(inputs, declaration, verified_sources)?;
                }
            }
            if let Some(application) = &mut selected.provider_application {
                let all_identity = inputs.verify_retained_product_application_identity(
                    self.supplier,
                    application,
                    verified_sources,
                    &mut needed_sources,
                )?;
                if !all_identity {
                    *application = inputs.admit_retained_product_application_indexed(
                        self.supplier,
                        application,
                        verified_sources,
                    )?;
                }
            }
            selections.push(selected);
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
