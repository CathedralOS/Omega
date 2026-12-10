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
use std::collections::HashSet;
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

    pub(crate) fn reached_source_seeds(
        &self,
        inputs: &PackageCompilationInputs,
        package_sliced: bool,
        selected_paths: Option<&HashSet<&Path>>,
        verified_sources: &mut VerifiedSourceTable,
    ) -> Result<Vec<PathBuf>, Vec<Diagnostic>> {
        inputs.admit_provider_activation(self.supplier)?;
        let mut paths = Vec::new();
        for selection in self.selections() {
            let mut subject_paths = Vec::new();
            let mut selection_paths = Vec::new();
            for declaration in selection.subject.declarations() {
                let source = self.admit_source(inputs, declaration.source(), verified_sources)?;
                if source.resolution_stratum == SourceResolutionStratum::Base {
                    subject_paths.push(source.path.clone());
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
                for span in application.declaration_spans() {
                    let file = application.sources.get(span.source_id).ok_or_else(|| {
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
                        if is_subject {
                            subject_paths.push(source.path.clone());
                        }
                        selection_paths.push(source.path);
                    }
                }
            }
            let reached = !package_sliced
                || selected_paths.is_none_or(|selected| {
                    subject_paths
                        .iter()
                        .any(|path| selected.contains(path.as_path()))
                });
            if reached {
                paths.extend(selection_paths);
            }
        }
        paths.sort();
        paths.dedup();
        Ok(paths)
    }

    pub(super) fn admit(
        &self,
        inputs: &PackageCompilationInputs,
    ) -> Result<Vec<RetainedProviderSelection>, Vec<Diagnostic>> {
        inputs.admit_provider_activation(self.supplier)?;
        let mut verified_sources = VerifiedSourceTable::default();
        let mut selections = Vec::new();
        for selection in self.selections() {
            let mut selected = selection.clone();
            match &mut selected.subject {
                RetainedProviderSubject::Declaration {
                    declaration,
                    application,
                    ..
                } => {
                    *declaration =
                        self.admit_declaration(inputs, declaration, &mut verified_sources)?;
                    if let Some(application) = application {
                        *application = inputs.admit_retained_product_application_indexed(
                            self.supplier,
                            application,
                            &mut verified_sources,
                        )?;
                    }
                }
                RetainedProviderSubject::OperatorFamily(family) => {
                    let mut members = family.coordinates().to_vec();
                    for member in &mut members {
                        member.declaration = self.admit_declaration(
                            inputs,
                            &member.declaration,
                            &mut verified_sources,
                        )?;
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
                *declaration =
                    self.admit_declaration(inputs, declaration, &mut verified_sources)?;
            }
            if let Some(application) = &mut selected.provider_application {
                *application = inputs.admit_retained_product_application_indexed(
                    self.supplier,
                    application,
                    &mut verified_sources,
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
