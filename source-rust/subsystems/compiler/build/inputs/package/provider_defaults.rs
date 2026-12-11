// Dependency-owned defaults retain their completed Build handoff and rejoin
// only after its immutable source custody and activation observation match the
// receiving package graph. Core's float realization table supplies no default
// handoff: its source capture is admitted independently by source preparation.

use super::provider_selections::VerifiedSourceTable;
use super::{PackageBuildHandoff, PackageCompilationInputs};
use diagnostics::Diagnostic;
use retained_product_selections::{
    RetainedOperatorFamily, RetainedProviderSelection, RetainedProviderSubject,
};
use source_admission::RetainedDeclaration;
use source_admission::SourceFile;
use source_admission::SourceResolutionStratum;
use std::path::{Path, PathBuf};

pub(super) struct CompletedProviderDefaults<'a> {
    supplier: &'a PackageBuildHandoff,
}

impl<'a> CompletedProviderDefaults<'a> {
    pub(super) fn from_package(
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

    pub(crate) fn reached_source_seeds_into(
        &self,
        inputs: &PackageCompilationInputs,
        package_sliced: bool,
        selected_paths: Option<&[&Path]>,
        verified_sources: &mut VerifiedSourceTable,
        needed_sources: &mut Vec<source_text::SourceId>,
        paths: &mut Vec<PathBuf>,
    ) -> Result<(), Vec<Diagnostic>> {
        let filter_by_subject = package_sliced && selected_paths.is_some();
        let mut subject_paths = Vec::new();
        let mut selection_paths = Vec::new();
        for selection in self.selections() {
            subject_paths.clear();
            selection_paths.clear();
            for declaration in selection.subject.declarations() {
                let source = self.admit_source(inputs, declaration.source(), verified_sources)?;
                if source.resolution_stratum == SourceResolutionStratum::Base {
                    if filter_by_subject {
                        subject_paths.push(source.path.clone());
                    }
                    selection_paths.push(source.path);
                }
            }
            for declaration in selection.record_declarations() {
                let source = self.admit_source(inputs, declaration.source(), verified_sources)?;
                if source.resolution_stratum == SourceResolutionStratum::Base {
                    selection_paths.push(source.path);
                }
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
                    if !needed_sources.is_sorted_by_key(|id| id.0) {
                        needed_sources.sort_unstable_by_key(|id| id.0);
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
                    let source = self.admit_source(inputs, file, verified_sources)?;
                    if source.resolution_stratum == SourceResolutionStratum::Base {
                        if filter_by_subject && is_subject {
                            subject_paths.push(source.path.clone());
                        }
                        selection_paths.push(source.path);
                    }
                }
            }
            let reached = !filter_by_subject
                || selected_paths.is_none_or(|selected| {
                    subject_paths
                        .iter()
                        .any(|path| selected.binary_search(&path.as_path()).is_ok())
                });
            if reached {
                paths.append(&mut selection_paths);
            }
        }
        Ok(())
    }

    pub(super) fn admit_with_cache(
        &self,
        inputs: &PackageCompilationInputs,
        verified_sources: &mut VerifiedSourceTable,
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

    fn admit_source(
        &self,
        inputs: &PackageCompilationInputs,
        original: &SourceFile,
        verified_sources: &mut VerifiedSourceTable,
    ) -> Result<SourceFile, Vec<Diagnostic>> {
        inputs.admit_retained_product_source_indexed(self.supplier, original, verified_sources)
    }
}
