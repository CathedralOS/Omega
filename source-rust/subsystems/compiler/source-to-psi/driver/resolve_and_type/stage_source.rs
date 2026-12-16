//! Select the source files and declarations needed to resolve a Product request.

use super::{BodyDemandRequest, ResolveAndTypeRequest, SourceTypingCheckpoint};
use crate::{CompileTimings, StageSource, compile_product::ProductSourceInputs};
use diagnostics::{Diagnostic, DriverRefusalKind};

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
                for file in self.parsed.files.selected_files() {
                    if !extra_files.contains(&file.source_id) && contract.owns(file) {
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
        let demand = BodyDemandRequest::ProductDemand {
            subject_files,
            extra_files,
            provider_conformances,
        };
        let (product, mut request) = self.resolution_request()?;
        request.body_demand = demand;
        Ok((product, request.prepare(timings)?))
    }

    /// Resolve and type declarations for dependency Build handoff without
    /// eagerly typing Product bodies that handoff never reads.
    pub(crate) fn resolve_declarations(
        self,
        timings: &mut CompileTimings,
    ) -> Result<(ProductSourceInputs<'a>, SourceTypingCheckpoint), Vec<Diagnostic>> {
        let (product, request) = self.declaration_request()?;
        Ok((product, request.prepare_declarations(timings)?))
    }

    /// Identify the same declaration request across selected files. Captured
    /// declarations retain paths, so relocation must invalidate a saved handoff.
    pub fn declaration_source_key(self) -> Option<[u8; 32]> {
        use record_storage::Record;
        let (product, request) = self.declaration_request().ok()?;
        let key = request
            .prechecked_selected_declaration_key(&request.source_context(), &request.body_demand)?;
        let mut writer = record_storage::RecordWriter::new(Default::default());
        product.subject.write(&mut writer).ok()?;
        product.policy.activation_owner.write(&mut writer).ok()?;
        for file in request.sources.selected_files() {
            file.source_id.write(&mut writer).ok()?;
            file.path.write(&mut writer).ok()?;
            file.package_root.write(&mut writer).ok()?;
        }
        Some(crate::driver::core_store::hash_domain(
            b"omega-declaration-source-v2",
            &[&key, &writer.finish()],
        ))
    }

    fn declaration_request(
        self,
    ) -> Result<(ProductSourceInputs<'a>, ResolveAndTypeRequest), Vec<Diagnostic>> {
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
        let demand = BodyDemandRequest::DeclarationEntryFiles(entry_files);
        let (product, mut request) = self.resolution_request()?;
        request.body_demand = demand;
        Ok((product, request))
    }

    fn resolution_request(
        self,
    ) -> Result<(ProductSourceInputs<'a>, ResolveAndTypeRequest), Vec<Diagnostic>> {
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
        let mut target_names: Vec<&str> = self
            .product
            .targets
            .iter()
            .map(|profile| profile.name)
            .collect();
        if target_names.len() > 1 {
            if !target_names.is_sorted() {
                target_names.sort_unstable();
            }
            target_names.dedup();
        }
        let target_profiles: Vec<String> = target_names.into_iter().map(str::to_owned).collect();
        request.core_scope = super::PrecheckedCoreScope {
            optimizations: self.product.optimizations.clone(),
            target_profiles,
        };
        request.selection_authority = self.product.declaration_scope.clone();
        let request = request.with_build_entry(self.product.policy.activation);
        Ok((self.product, request))
    }
}
