//! Check the entry choices made by a Build before exposing them to Product planning.

use super::{BuildDeclaration, EntryPolicy};
use source_declarations::declaration_selection::{
    BuildOperation, ExecutedNativeBinding, ExecutedNativeExport, ExecutedProductSelection,
    ProductEntryBinding,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CheckedEntrySchema {
    policy: EntryPolicy,
    permits_default: bool,
    pub has_registered_tests: bool,
}

impl CheckedEntrySchema {
    /// A successor can forward provider choices but cannot publish an entry.
    pub fn check_successor(
        bindings: &[ProductEntryBinding],
        selections: &[ExecutedProductSelection],
        native: &[ExecutedNativeBinding],
    ) -> Result<(), &'static str> {
        if !bindings.is_empty()
            || !native.is_empty()
            || selections.iter().any(|selection| {
                selection.request.operation != BuildOperation::ProviderSelection
                    || selection.test_group.is_some()
            })
        {
            return Err(
                "this interpreted successor has an unsupported executable selection or setting",
            );
        }
        Ok(())
    }

    /// An anonymous Build may use the implicit program entry. An explicit
    /// binding takes precedence over that permission for every declaration.
    pub fn check(
        declaration: Option<&BuildDeclaration>,
        bindings: &[ProductEntryBinding],
        selections: &[ExecutedProductSelection],
        native: &[ExecutedNativeBinding],
        exports: &[ExecutedNativeExport],
    ) -> Result<Self, &'static str> {
        let policy = declaration.map_or(EntryPolicy::Program, BuildDeclaration::entry_policy);
        match policy {
            EntryPolicy::NoEntry if !bindings.is_empty() => {
                return Err("a package Product cannot bind an executable root");
            }
            EntryPolicy::ArtifactOnly if !bindings.is_empty() => {
                return Err("artifact-only Build cannot bind executable entries");
            }
            EntryPolicy::Program
            | EntryPolicy::Library
            | EntryPolicy::NoEntry
            | EntryPolicy::ArtifactOnly => {}
        }
        if !exports.is_empty() && policy != EntryPolicy::Library {
            return Err(
                "Build::export_native is only permitted on a `BuildProduct::SharedLibrary` product",
            );
        }
        let mut has_registered_tests = false;
        let mut binds_native = !native.is_empty();
        for selection in selections {
            if selection.request.operation != BuildOperation::TestGroupRegistration
                && selection.test_group.is_some()
            {
                return Err("only a registered test group can carry evaluated test settings");
            }
            match selection.request.operation {
                BuildOperation::TestGroupRegistration => {
                    if selection.test_group.is_none() {
                        return Err("registered test group is missing its evaluated settings");
                    }
                    has_registered_tests = true;
                }
                BuildOperation::ProviderSelection if policy == EntryPolicy::ArtifactOnly => {
                    return Err("artifact-only Build cannot select providers");
                }
                BuildOperation::NativeBinding => binds_native = true,
                BuildOperation::ProviderSelection
                | BuildOperation::ProviderReadiness
                | BuildOperation::RepresentationSelection
                | BuildOperation::ServiceExclusion
                | BuildOperation::ServiceAudit
                | BuildOperation::OptimizationSelection
                | BuildOperation::OptimizationReportRequest
                | BuildOperation::BoundaryAcceptance
                | BuildOperation::WireCompatibilityRequest
                | BuildOperation::LogWriteLine
                | BuildOperation::NativeExport
                | BuildOperation::ParameterDescription
                | BuildOperation::FieldDescription
                | BuildOperation::CaseDescription
                | BuildOperation::ServiceDescription
                | BuildOperation::EnableUnsafe
                | BuildOperation::ProviderExport
                | BuildOperation::MathematicsExport => {}
            }
        }
        if policy == EntryPolicy::ArtifactOnly && binds_native {
            return Err("artifact-only Build cannot bind native implementations");
        }
        Ok(Self {
            policy,
            permits_default: policy == EntryPolicy::Program && bindings.is_empty(),
            has_registered_tests,
        })
    }

    pub fn check_default_entry(self) -> Result<(), &'static str> {
        if self.permits_default {
            Ok(())
        } else {
            Err("default entry conflicts with the declared Product bindings")
        }
    }

    pub fn artifact_only(self) -> bool {
        self.policy == EntryPolicy::ArtifactOnly
    }

    pub fn shared_library(self) -> bool {
        self.policy == EntryPolicy::Library
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::build_declarations::{ApplicationDeclaration, PackageDeclaration, ProjectName};
    use source_declarations::declaration_selection::{
        ProductDeclarationRequest, RootBindingSelection,
    };
    use std::sync::Arc;

    #[test]
    fn default_entry_requires_an_unbound_program() {
        let name = ProjectName::parse("demo").unwrap();
        let application = BuildDeclaration::Application(ApplicationDeclaration {
            name: name.clone(),
            artifact_only: false,
        });
        let package = BuildDeclaration::Package(PackageDeclaration { name });
        let binding = ProductEntryBinding {
            source_span: Default::default(),
            slot: "ProgramEntry".into(),
            implementation: RootBindingSelection::AuthoredPath("start".into()),
        };
        let bound = std::slice::from_ref(&binding);
        for declaration in [None, Some(&application)] {
            let implicit = CheckedEntrySchema::check(declaration, &[], &[], &[], &[]).unwrap();
            assert!(implicit.check_default_entry().is_ok());
            let explicit = CheckedEntrySchema::check(declaration, bound, &[], &[], &[]).unwrap();
            assert!(explicit.check_default_entry().is_err());
        }
        let library = CheckedEntrySchema::check(Some(&package), &[], &[], &[], &[]).unwrap();
        assert!(library.check_default_entry().is_err());
        assert!(CheckedEntrySchema::check(Some(&package), bound, &[], &[], &[]).is_err());
        assert!(CheckedEntrySchema::check_successor(bound, &[], &[]).is_err());
    }

    #[test]
    fn registration_requires_settings_and_successors_only_forward_providers() {
        let mut selection = ExecutedProductSelection {
            test_group: None,
            static_environment: None,
            target: None,
            request: Arc::new(ProductDeclarationRequest {
                source_span: Default::default(),
                operation: BuildOperation::TestGroupRegistration,
                operands: std::sync::Arc::from([]),
            }),
            selecting_machine: None,
            composition: None,
        };
        let selections = std::slice::from_ref(&selection);
        assert!(CheckedEntrySchema::check(None, &[], selections, &[], &[]).is_err());
        assert!(CheckedEntrySchema::check_successor(&[], selections, &[]).is_err());
        Arc::make_mut(&mut selection.request).operation = BuildOperation::ProviderSelection;
        let selections = std::slice::from_ref(&selection);
        assert!(CheckedEntrySchema::check_successor(&[], selections, &[]).is_ok());
        let artifact = BuildDeclaration::Application(ApplicationDeclaration {
            name: ProjectName::parse("demo").unwrap(),
            artifact_only: true,
        });
        assert!(CheckedEntrySchema::check(Some(&artifact), &[], selections, &[], &[]).is_err());

        // `Build::export_mathematics` is allowed on packages, applications, and artifact-only builds,
        // and rejected on interpreted successors.
        Arc::make_mut(&mut selection.request).operation = BuildOperation::MathematicsExport;
        let math_selections = std::slice::from_ref(&selection);
        let package = BuildDeclaration::Package(PackageDeclaration {
            name: ProjectName::parse("cantor").unwrap(),
        });
        assert!(CheckedEntrySchema::check(Some(&package), &[], math_selections, &[], &[]).is_ok());
        assert!(CheckedEntrySchema::check(None, &[], math_selections, &[], &[]).is_ok());
        assert!(CheckedEntrySchema::check(Some(&artifact), &[], math_selections, &[], &[]).is_ok());
        assert!(CheckedEntrySchema::check_successor(&[], math_selections, &[]).is_err());
    }
}
