//! Scoped source roots and normalization selected by Build. The source owner
//! prepares and judges this roster before a product can publish its code.

use diagnostics::{Diagnostic, PublicationRefusalKind};
use std::sync::Arc;

/// The source choices bound after preparation to its actual returned owner.
/// Rejudging a grown roster reuses these inputs; native consumers read only
/// the canonical contracts those source choices formed in the module.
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
    fn is_empty(&self) -> bool {
        self.providers.is_empty()
            && self.calling.applications.is_empty()
            && self.calling.entries.is_empty()
    }
}

/// What a Product compilation asks the lowered-form checker to judge: the
/// roots the evaluated Build states (`crate::Compilation`
/// holds the same fields by reference). It is kept beside the judgment it
/// produced because provider settlement extends it: the supply chosen for a
/// requirement the accepted module reaches is a further root of the same
/// compilation, known only after the first judgment.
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
    /// Canonical declaration descriptors required by this product.
    pub declaration_metadata: Vec<symbols::SymbolHandle>,
    /// The Build's bound program entries, which drive deployment demand.
    pub entries: Vec<symbols::SymbolHandle>,
    /// An inspection sets the artifact entry without binding it for deployment.
    /// Its Build entries remain among the selected declarations.
    pub inspection_root: Option<symbols::SymbolHandle>,
    /// The package whose declarations the check claims; `None` for a source
    /// checked outside a package.
    pub subject: Option<semantic_vocabulary::PackageKeyIdentity>,
    /// Layout-scope entries, native binding declarations and chosen opaque
    /// representations the Build names.
    pub selected: Vec<symbols::SymbolHandle>,
    /// One visible-continuation obligation per executed Build binding.
    pub bindings: Vec<crate::source_state::callable_signature_shapes::BoundCallableShape>,
    /// The providers chosen to supply boundary slots: the Build's own
    /// selections first, then what settlement chose for reached requirements.
    pub supplies: Vec<crate::source_state::trait_definition::Supply>,
    pub normalization: Arc<SourceNormalizationInputs>,
    /// Target-scoped evaluated immutable `CLayout`/`LayoutStorage` data exports
    /// requested via `Build::export_native`, with `PrivateCallbackSlot` symbols.
    pub exported_data: Vec<PreparedExportedDataObject>,
    /// Exported `BuildProduct::SharedLibrary` machines and `PrivateCallbackSlot`
    /// callback targets whose calls must drive provider settlement alongside `entries`.
    pub exported_machines: Vec<symbols::SymbolHandle>,
}

impl SourceCompilationRoster {
    /// The roots the published artifact enters: the inspection root when one
    /// is set, otherwise the Build's entries.
    pub fn publication_entries(&self) -> &[symbols::SymbolHandle] {
        self.inspection_root
            .as_ref()
            .map_or(self.entries.as_slice(), std::slice::from_ref)
    }

    /// Borrow the full roster for source preparation and judgment alike.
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
}
