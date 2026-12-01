//! Run one requested source compilation. Parse batches stream through 00â€“01.
//! Build can pause the 02â€“03 resolver and typer to query declarations or extend
//! the package scope. Product and Build both prepare typed source and use the
//! same 05â€“06 judgment before publishing through 07.
//! Compile-time calls run checked invocations and return their values to preparation.

pub(crate) mod compile_build;
pub mod compile_product;
pub mod compile_time_invocations;
pub(crate) mod declaration_usage;
pub(crate) mod judge_lowered_source;
pub(crate) mod package_handoff;
pub(crate) mod parse_source_batch;
pub(crate) mod prepare_typed_source;
pub mod registered_tests;
pub(crate) mod resolve_and_type;
pub(crate) mod stage_sources;

use crate::{
    CompileTimings, PublishedPsi, PublishedTargetProgram, RuntimePermissionDeclarations,
    SourceTypingCheckpoint, StageSource,
};
use artifacts::compile_timings::source as stages;
use compile_product::{
    CompletedProductSource, ProductEntry, ProductSourceInputs, prepare_lower_and_check,
};
use diagnostics::{Diagnostic, DriverRefusalKind};

pub(crate) fn publish_stage(
    source: StageSource<'_>,
    entry: ProductEntry<'_>,
    advisories: Option<&mut Vec<Diagnostic>>,
    declaration_usage: Option<&mut crate::DeclarationUsageAdvisories>,
    accounting: &mut crate::compile_time_invocations::SourceCompletionAccounting,
    timings: &mut CompileTimings,
) -> Result<(PublishedPsi, CompletedProductSource), Vec<Diagnostic>> {
    let (product, continuation) =
        timings.record_scope(stages::RESOLVE_SOURCE, |timings| source.resolve(timings))?;
    let checked = timings.record_scope(stages::JUDGE_SOURCE, |timings| {
        product.judge(continuation, entry, accounting, timings)
    })?;
    let psi = timings.record_scope(stages::EMIT_PSI, |timings| {
        product.publish(&checked, timings)
    })?;
    if let Some(declaration_usage) = declaration_usage {
        declaration_usage.extend(&checked.declaration_usage);
    }
    if let Some(advisories) = advisories {
        // The checker searches for its advisories only when they are read,
        // so their cost is recorded here rather than in Psi 06.
        let found = timings
            .record_result(artifacts::compile_timings::source::ADVISORIES, || {
                Ok::<_, Vec<Diagnostic>>(checked.terminal_publication.advisories())
            })?;
        advisories.extend_from_slice(found);
    }
    Ok((psi, checked))
}

impl<'a> StageSource<'a> {
    pub(crate) fn resolve(
        self,
        timings: &mut CompileTimings,
    ) -> Result<(ProductSourceInputs<'a>, SourceTypingCheckpoint), Vec<Diagnostic>> {
        let mut subject_files = self.parsed.roots.clone();
        for file in self.parsed.files.selected_files() {
            if file.dependency_scope == source_provenance::DependencyScope::Product
                && file.origin == source_admission::SourceOrigin::User
                && (self
                    .product
                    .subject
                    .is_some_and(|id| file.package_identity == Some(id))
                    || (self.product.subject.is_none() && file.package_identity.is_none()))
                && !subject_files.contains(&file.source_id)
            {
                subject_files.push(file.source_id);
            }
        }
        let mut extra_files = Vec::new();
        if !self.product.policy.declared.is_empty() || !self.product.policy.executed.is_empty() {
            if let Some(activation) = self.product.policy.activation
                && let Some(id) = self.parsed.files.rejoined_source_id(activation.source())
                && !extra_files.contains(&id)
            {
                extra_files.push(id);
            }
            for request in self.product.policy.declared {
                if let Some(file) = self.parsed.files.get(request.source_span.source_id)
                    && let Some(id) = self.parsed.files.rejoined_source_id(file)
                    && !extra_files.contains(&id)
                {
                    extra_files.push(id);
                }
            }
            for event in self.product.policy.executed {
                if let Some(file) = self.parsed.files.get(event.request.source_span.source_id)
                    && let Some(id) = self.parsed.files.rejoined_source_id(file)
                    && !extra_files.contains(&id)
                {
                    extra_files.push(id);
                }
            }
            for file in self.parsed.files.selected_files() {
                if file.dependency_scope == source_provenance::DependencyScope::Build
                    && file.origin == source_admission::SourceOrigin::Toolchain
                    && source_admission::source_identity::is_build_prelude_path(&file.path)
                    && !extra_files.contains(&file.source_id)
                {
                    extra_files.push(file.source_id);
                }
            }
        }
        for target in self.product.targets {
            if let Some(contract) = &target.entry_contract {
                for file in self
                    .parsed
                    .files
                    .selected_files()
                    .filter(|file| contract.owns(file))
                {
                    if !extra_files.contains(&file.source_id) {
                        extra_files.push(file.source_id);
                    }
                }
            }
        }
        let mut provider_conformances = Vec::new();
        for choice in self.product.default_provider_selections {
            let target_matches = choice.target.is_none_or(|target| {
                self.product
                    .targets
                    .iter()
                    .any(|profile| profile.name == target.canonical_name())
            });
            if target_matches {
                provider_conformances.push((
                    choice.provider.source().path.clone(),
                    choice.provider.span(),
                ));
            }
        }
        for binding in self.product.root_binding_requests {
            if let crate::declaration_selection::RootBindingSelection::Described(described) =
                &binding.implementation
                && let Some(id) = self
                    .parsed
                    .files
                    .rejoined_source_id(described.declaration.source())
                && !extra_files.contains(&id)
            {
                extra_files.push(id);
            }
        }
        let demand = resolve_and_type::BodyDemandRequest::ProductDemand {
            subject_files,
            extra_files,
            provider_conformances,
        };
        self.resolve_with(timings, move |mut request, timings| {
            request.body_demand = demand;
            request.prepare(timings)
        })
    }

    /// Resolve and type declarations for dependency Build handoff without
    /// eagerly typing Product bodies that handoff never reads.
    pub(crate) fn resolve_declarations(
        self,
        timings: &mut CompileTimings,
    ) -> Result<(ProductSourceInputs<'a>, SourceTypingCheckpoint), Vec<Diagnostic>> {
        let mut entry_files = Vec::new();
        if let Some(activation) = self.product.policy.activation
            && let Some(id) = self.parsed.files.rejoined_source_id(activation.source())
        {
            entry_files.push(id);
        }
        let policy = &self.product.policy;
        let occurrences = policy
            .declared
            .iter()
            .map(|request| request.source_span)
            .chain(
                policy
                    .exclusions
                    .iter()
                    .map(|event| event.request.source_span),
            );
        for occurrence in occurrences {
            if let Some(file) = self.parsed.files.get(occurrence.source_id)
                && let Some(id) = self.parsed.files.rejoined_source_id(file)
                && !entry_files.contains(&id)
            {
                entry_files.push(id);
            }
        }
        let demand = resolve_and_type::BodyDemandRequest::DeclarationEntryFiles(entry_files);
        self.resolve_with(timings, move |mut request, timings| {
            request.body_demand = demand;
            request.prepare_declarations(timings)
        })
    }

    fn resolve_with(
        self,
        timings: &mut CompileTimings,
        prepare: impl FnOnce(
            resolve_and_type::ResolveAndTypeRequest,
            &mut CompileTimings,
        ) -> Result<SourceTypingCheckpoint, Vec<Diagnostic>>,
    ) -> Result<(ProductSourceInputs<'a>, SourceTypingCheckpoint), Vec<Diagnostic>> {
        let primary = self.parsed.roots.first().copied().ok_or_else(|| {
            vec![
                Diagnostic::error("Product stage has no root source")
                    .with_refusal_kind(DriverRefusalKind::MissingRootSource),
            ]
        })?;
        let mut request = self.parsed.into_request(
            self.product.build_host.canonical_name(),
            source_provenance::DependencyScope::Product,
            primary,
        )?;
        request.selection_authority = self.product.declaration_scope.clone();
        let continuation = prepare(
            request.with_build_entry(self.product.policy.activation),
            timings,
        )?;
        Ok((self.product, continuation))
    }
}

impl ProductSourceInputs<'_> {
    pub(crate) fn judge(
        &self,
        continuation: SourceTypingCheckpoint,
        entry: ProductEntry<'_>,
        accounting: &mut crate::compile_time_invocations::SourceCompletionAccounting,
        timings: &mut CompileTimings,
    ) -> Result<CompletedProductSource, Vec<Diagnostic>> {
        prepare_lower_and_check(continuation, self.clone(), entry, accounting, timings)
    }

    pub(crate) fn publish(
        &self,
        checked: &CompletedProductSource,
        timings: &mut CompileTimings,
    ) -> Result<PublishedPsi, Vec<Diagnostic>> {
        checked.terminal_publication.publish(
            &self.optimizations,
            self.declaration_scope.as_deref().map(|scope| scope as _),
            timings,
        )
    }
}

/// One deployment of a checked source judgment. Several deployments of the
/// same judgment share its artifact and differ only in their provider supply.
pub(crate) fn published_target(
    artifact: PublishedPsi,
    checked: &compile_product::CompletedProductSource,
    target: &str,
    subject: Option<semantic_vocabulary::PackageKeyIdentity>,
) -> Result<PublishedTargetProgram, Vec<Diagnostic>> {
    let providers = checked
        .prepare_provider_demand(target)?
        .for_published_target(checked.terminal_publication(), target)?;
    Ok(PublishedTargetProgram {
        subject,
        artifact,
        providers,
        exclusions: checked.exclusions.iter().map(Into::into).collect(),
        runtime_declarations: RuntimePermissionDeclarations::from_checked(
            &checked.program,
            &checked.grants,
        ),
    })
}
