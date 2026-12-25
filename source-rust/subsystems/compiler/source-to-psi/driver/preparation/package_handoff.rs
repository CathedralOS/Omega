// Carries package-handoff declarations and resolves source paths needed to re-form interpreted provider selections in a receiving Build.

use crate::declaration_selection;
use declaration_selection::CapturedNativeIntent;
use diagnostics::{Diagnostic, DriverRefusalKind};
use retained_product_selections::{CapturedNativeDeclaration, RetainedProviderSelection};
use semantic_vocabulary::source_selections::ProductTarget;

pub struct PackageHandoffDeclarations {
    pub providers: Vec<RetainedProviderSelection>,
    pub native: Vec<CapturedNativeDeclaration>,
    pub intents: Vec<CapturedNativeIntent>,
    pub deferred_services: Vec<(Box<str>, [u8; 32])>,
}

/// The providers selected for one immediate interpreted product. Keep overrides
/// and package defaults separate until the receiving Build settles each slot.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct InterpretedProviderSelections {
    pub(crate) overrides: Vec<RetainedProviderSelection>, // Explicit caller selections; always require their source files.
    pub(crate) defaults: Vec<RetainedProviderSelection>, // Package defaults; only loaded once their subject enters the Build.
}

impl InterpretedProviderSelections {
    /// Package admission authenticates the supplier. Source judgment still
    /// re-forms each applicable declaration in the receiving Build context.
    pub fn extend_package_defaults(
        &mut self,
        defaults: impl IntoIterator<Item = RetainedProviderSelection>,
    ) {
        for choice in defaults {
            if choice
                .target
                .is_none_or(|target| target == ProductTarget::Interpreter)
                && !self.defaults.contains(&choice)
            {
                self.defaults.push(choice);
            }
        }
    }

    /// Files needed to re-form explicit selections, and defaults whose subjects
    /// have entered this Build. Generated files arrive through their tree handoff.
    pub fn required_source_paths(
        &self,
        loaded: &crate::representations::source_inputs::SourceMap,
    ) -> Result<Vec<std::path::PathBuf>, Vec<Diagnostic>> {
        if self.is_empty() {
            return Ok(Vec::new());
        }
        use source_admission::SourceResolutionStratum;
        let mut build_files = loaded
            .selected_files()
            .filter(|file| file.dependency_scope == source_provenance::DependencyScope::Build)
            .map(|file| file.path.as_ref())
            .collect::<Vec<_>>();
        if build_files.len() > 1 {
            if !build_files.is_sorted() {
                build_files.sort_unstable();
            }
            build_files.dedup();
        }
        let defaults = self.defaults.iter().filter(|choice| {
            choice.subject.declarations().any(|subject| {
                build_files
                    .binary_search(&subject.source().path.as_ref())
                    .is_ok()
            })
        });
        let mut missing = Vec::new();
        let mut require = |file: &source_admission::SourceFile| {
            // Only Base-stratum files need reloading from disk; generated files
            // arrive via their syntax-tree handoff.
            if file.resolution_stratum == SourceResolutionStratum::Base
                && build_files.binary_search(&file.path.as_ref()).is_err()
            {
                missing.push(file.path.to_path_buf());
            }
        };
        for choice in self.overrides.iter().chain(defaults) {
            for declaration in choice
                .subject
                .declarations()
                .chain(choice.record_declarations())
            {
                require(declaration.source());
            }
            for application in [
                choice.subject.application(),
                choice.provider_application.as_ref(),
            ]
            .into_iter()
            .flatten()
            {
                for span in application.declaration_spans() {
                    let file = application.sources.get(span.source_id).ok_or_else(|| {
                        vec![
                            Diagnostic::error(
                                "interpreter provider application lost its captured source",
                            )
                            .with_refusal_kind(DriverRefusalKind::RetainedDeclarationMissing),
                        ]
                    })?;
                    require(file);
                }
            }
        }
        if missing.len() > 1 {
            if !missing.is_sorted() {
                missing.sort_unstable();
            }
            missing.dedup();
        }
        Ok(missing)
    }

    pub fn is_empty(&self) -> bool {
        self.overrides.is_empty() && self.defaults.is_empty()
    }
}

#[cfg(test)]
mod tests {
    use super::InterpretedProviderSelections;

    #[test]
    fn empty_interpreted_provider_selections_require_no_source_paths() {
        let selections = InterpretedProviderSelections::default();
        assert!(selections.is_empty());
        let loaded = crate::representations::source_inputs::SourceMap::default();
        assert!(
            selections
                .required_source_paths(&loaded)
                .unwrap()
                .is_empty()
        );
    }
}
