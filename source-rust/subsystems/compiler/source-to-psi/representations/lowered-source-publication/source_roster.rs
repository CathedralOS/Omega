//! Source compilation roots and Build selections prepared and checked before publication.

use diagnostics::{Diagnostic, PublicationRefusalKind};
use std::sync::Arc;

/// Calling and provider choices bound to the prepared source.
/// Reused when rechecking a grown roster; native stages read only the module contracts.
#[derive(Debug, Clone, Default)]
pub struct SourceNormalizationInputs {
    pub calling: SourceCallingInputs,
    pub providers: Vec<crate::provider_selections::ProviderSelectionInput>,
}

#[derive(Debug, Clone, Default)]
pub struct SourceCallingInputs {
    pub applications: Vec<crate::source_state::trait_definition::TraitApplicationEnvironment>,
    pub entries: Vec<SourceProgramEntryInput>,
}

#[derive(Debug, Clone)]
pub struct SourceProgramEntryInput {
    pub target: String,
    pub application: crate::source_state::trait_definition::TraitApplicationEnvironment,
    pub physical_source_digest: [u8; 32],
    pub implementation: symbols::SymbolHandle,
}

pub struct SourceCallingContext<'source> {
    source: &'source crate::source_state::TypedTrees,
    applications: &'source [crate::source_state::trait_definition::TraitApplicationEnvironment],
    entries: Vec<crate::ProgramEntryContractSelection<'source>>,
}

impl SourceCallingInputs {
    pub fn borrow<'source>(
        &'source self,
        source: &'source crate::source_state::TypedTrees,
    ) -> SourceCallingContext<'source> {
        SourceCallingContext {
            source,
            applications: &self.applications,
            entries: self
                .entries
                .iter()
                .map(|entry| crate::ProgramEntryContractSelection {
                    target: &entry.target,
                    application: &entry.application,
                    physical_source_digest: entry.physical_source_digest,
                    implementation: entry.implementation,
                })
                .collect(),
        }
    }
}

impl SourceCallingContext<'_> {
    pub fn selection(&self) -> Option<crate::CallingPolicySelections<'_>> {
        (!self.entries.is_empty() || !self.applications.is_empty()).then_some(
            crate::CallingPolicySelections {
                source: self.source,
                applications: self.applications,
                entries: &self.entries,
            },
        )
    }
}

impl SourceNormalizationInputs {
    pub fn providers<'source>(
        &'source self,
        source: &'source crate::source_state::TypedTrees,
    ) -> Option<crate::provider_selections::ProviderSelections<'source>> {
        (!self.providers.is_empty()).then_some(crate::provider_selections::ProviderSelections {
            source,
            choices: &self.providers,
        })
    }
    const fn is_empty(&self) -> bool {
        self.providers.is_empty()
            && self.calling.applications.is_empty()
            && self.calling.entries.is_empty()
    }
}

/// Roots and Build selections sent to the lowered-form checker (borrowed by
/// `crate::Compilation`). Retained alongside the check result so provider
/// resolution can append newly reached provider supplies as additional roots.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PreparedExportedDataRelocation {
    pub offset: u64,
    pub target_symbol: symbols::SymbolHandle,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PreparedExportedDataObject {
    pub target: String,
    pub declaration_path: String,
    pub bytes: Vec<u8>,
    pub align: u64,
    pub relocations: Vec<PreparedExportedDataRelocation>,
}

#[derive(Debug, Clone, Default)]
pub struct SourceCompilationRoster {
    /// Declarations whose canonical metadata this product requires.
    pub declaration_metadata: Vec<symbols::SymbolHandle>,
    /// Program entry points bound by the Build.
    pub entries: Vec<symbols::SymbolHandle>,
    /// Optional inspection entry; does not replace Build entries in `selected`.
    pub inspection_root: Option<symbols::SymbolHandle>,
    /// Package owning the checked declarations, or `None` outside a package.
    pub subject: Option<semantic_vocabulary::PackageKeyIdentity>,
    /// Test closures enter through explicit roots or ordinary references, so
    /// the subject inventory does not independently claim their machines.
    pub deferred_subject_machines:
        Option<Arc<crate::source_state::references::DeclarationSelection>>,
    /// Layout entries, native bindings, and opaque representations named by Build.
    pub selected: Vec<symbols::SymbolHandle>,
    /// Callable-shape checks required for executed Build bindings.
    pub bindings: Vec<crate::source_state::callable_signature_shapes::BoundCallableShape>,
    /// Boundary provider supplies: Build selections first, then resolved defaults.
    pub supplies: Vec<crate::source_state::trait_definition::Supply>,
    pub normalization: Arc<SourceNormalizationInputs>,
    /// Evaluated immutable `CLayout`/`LayoutStorage` data exports from
    /// `Build::export_native`, including `PrivateCallbackSlot` symbols.
    pub exported_data: Vec<PreparedExportedDataObject>,
    /// Exported `BuildProduct::SharedLibrary` machines and `PrivateCallbackSlot`
    /// targets that drive provider resolution alongside `entries`.
    pub exported_machines: Vec<symbols::SymbolHandle>,
    /// Unified target address representation when the active compilation targets
    /// share a single address width (`32` or `64`); `None` uses the default.
    pub address_model: Option<semantic_vocabulary::ScalarAddressModel>,
    /// Normalized policies for every target sharing this lowered program.
    pub cpu_feature_policies: Vec<Option<language_core::cpu_features::TargetCpuFeaturePolicies>>,
}

impl SourceCompilationRoster {
    /// Returns the inspection root if set, otherwise the Build's entries.
    pub fn publication_entries(&self) -> &[symbols::SymbolHandle] {
        self.inspection_root
            .as_ref()
            .map_or(self.entries.as_slice(), std::slice::from_ref)
    }

    /// Borrows this roster as a `crate::Compilation` for preparation or checking.
    pub fn preparation_compilation(&self) -> Result<crate::Compilation<'_>, Vec<Diagnostic>> {
        if !self.normalization.is_empty() {
            return Err(vec![
                Diagnostic::error(
                    "source choices must bind to the actual prepared owner before judgment",
                )
                .with_refusal_kind(PublicationRefusalKind::PublicationLifecycleViolation),
            ]);
        }
        Ok(crate::Compilation {
            declaration_metadata: &self.declaration_metadata,
            entries: self.publication_entries(),
            subjects: std::slice::from_ref(&self.subject),
            purpose: source_provenance::DependencyScope::Product,
            selected: &self.selected,
            bindings: &self.bindings,
            supplies: &self.supplies,
            calling: None,
            providers: None,
        })
    }

    /// Borrows this roster as a source-free [`crate::SourceFreeCompilationRequest`].
    /// Fails closed if typed-tree-bound normalization, callable-shape bindings,
    /// or trait supplies are present so obligations cannot be silently dropped.
    pub fn source_free_compilation_request(
        &self,
    ) -> Result<crate::SourceFreeCompilationRequest<'_>, Vec<Diagnostic>> {
        if !self.normalization.is_empty() || !self.bindings.is_empty() || !self.supplies.is_empty()
        {
            return Err(vec![
                Diagnostic::error(
                    "source-free compilation request cannot drop bound typed-tree selections or obligations",
                )
                .with_refusal_kind(PublicationRefusalKind::PublicationLifecycleViolation),
            ]);
        }
        Ok(crate::SourceFreeCompilationRequest {
            declaration_metadata: &self.declaration_metadata,
            entries: self.publication_entries(),
            subjects: std::slice::from_ref(&self.subject),
            purpose: source_provenance::DependencyScope::Product,
            selected: &self.selected,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn preparation_compilation_refuses_unbound_normalization_choices() {
        let trait_definition = Default::default();
        let mut normalization = SourceNormalizationInputs::default();
        normalization.calling.entries.push(SourceProgramEntryInput {
            target: "linux_x86_64".to_owned(),
            application: crate::source_state::trait_definition::AppliedTraitScope::abstract_scope(
                &trait_definition,
            )
            .environment(),
            physical_source_digest: [0; 32],
            implementation: symbols::SymbolHandle::invalid(),
        });
        let roster = SourceCompilationRoster {
            normalization: Arc::new(normalization),
            ..Default::default()
        };
        let refusal = roster.preparation_compilation().err().unwrap();
        assert_eq!(
            refusal[0].refusal_kind,
            Some(diagnostics::RefusalKind::Publication(
                PublicationRefusalKind::PublicationLifecycleViolation
            ))
        );
    }

    #[test]
    fn source_free_compilation_request_succeeds_for_plain_roster_and_refuses_bound_obligations() {
        let entry = symbols::SymbolHandle::from_parts(7, 1);
        let roster = SourceCompilationRoster {
            entries: vec![entry],
            ..Default::default()
        };
        let request = roster
            .source_free_compilation_request()
            .expect("plain roster produces source-free request");
        assert_eq!(request.entries, &[entry]);
        let compilation = request.into_compilation();
        assert_eq!(compilation.entries, &[entry]);
        assert!(compilation.bindings.is_empty());
        assert!(compilation.supplies.is_empty());
        assert!(compilation.calling.is_none());
        assert!(compilation.providers.is_none());

        let trait_definition = Default::default();
        let mut normalization = SourceNormalizationInputs::default();
        normalization.calling.entries.push(SourceProgramEntryInput {
            target: "linux_x86_64".to_owned(),
            application: crate::source_state::trait_definition::AppliedTraitScope::abstract_scope(
                &trait_definition,
            )
            .environment(),
            physical_source_digest: [0; 32],
            implementation: symbols::SymbolHandle::invalid(),
        });
        let with_normalization = SourceCompilationRoster {
            normalization: Arc::new(normalization),
            ..roster
        };
        let refusal = with_normalization
            .source_free_compilation_request()
            .unwrap_err();
        assert_eq!(
            refusal[0].refusal_kind,
            Some(diagnostics::RefusalKind::Publication(
                PublicationRefusalKind::PublicationLifecycleViolation
            ))
        );
    }
}
