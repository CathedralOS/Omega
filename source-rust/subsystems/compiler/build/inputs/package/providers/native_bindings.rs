// Validates and admits dependency Build native bindings (`NativeBuildOutputs`), rejoining each retained declaration to its verified product source before materialization.

use crate::package::PackageBuildHandoff;
use retained_product_selections::CapturedNativeDeclaration;
use semantic_vocabulary::PackageKeyIdentity;
pub use semantic_vocabulary::source_selections::NativeBindingProducer;
use source_declarations::declaration_selection::CapturedNativeIntent;
use std::sync::Arc;

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub(in crate::package) struct NativeBuildOutputs {
    pub declarations: Vec<CapturedNativeDeclaration>, // Checked Product-scope `State` declarations owned by the supplying package.
    pub intents: Vec<CapturedNativeIntent>, // Each `intent.declaration` indexes `declarations`; non-empty requires `evaluation.is_some()`.
    pub evaluation: Option<Arc<crate::package::NativeBuildEvaluation>>, // Completed Terminal evaluation custody backing `intents`.
}

impl NativeBuildOutputs {
    pub fn checked(
        package: PackageKeyIdentity,
        declarations: Vec<CapturedNativeDeclaration>,
        intents: Vec<CapturedNativeIntent>,
        evaluation: Option<Arc<crate::package::NativeBuildEvaluation>>,
    ) -> Result<Self, String> {
        if declarations.iter().any(|declaration| {
            declaration.source.producer.package != package
                || declaration.source.producer.declaration_path.is_empty()
                || declaration.source.producer.callable_identity.is_empty()
                || declaration.source.requirement_path.is_empty()
                || declaration.requirement_identity.is_empty()
                || declaration.source.source_occurrence_digest == [0; 32]
                || declaration.service_declaration == [0; 32]
                || declaration.requirement.kind() != symbols::SymbolKind::State
                || declaration.requirement.source().dependency_scope
                    != source_provenance::DependencyScope::Product
                || declaration
                    .dependency_alias
                    .as_ref()
                    .is_some_and(|alias| alias.is_empty())
        }) {
            return Err(
                "native output changes its exact checked package or source declaration".into(),
            );
        }
        if intents
            .iter()
            .any(|intent| intent.declaration as usize >= declarations.len())
            || !intents.is_empty() && evaluation.is_none()
        {
            return Err("native output lost its source formation or completed evaluation".into());
        }
        if let Some(evaluation) = &evaluation {
            evaluation.validate()?;
        }
        Ok(Self {
            declarations,
            intents,
            evaluation,
        })
    }
}

impl PackageBuildHandoff {
    /// Keep the complete checked declaration and evaluation for each binding
    /// this package supplied. The receiver selects the requirements it reaches.
    pub fn append_native_bindings(
        &self,
        profile: target::TargetProfile,
        bindings: &mut Vec<build_model::receipts::NativeBindingMaterialization>,
    ) -> Result<(), String> {
        if self.target() != profile {
            return Err("installed package belongs to a different target".into());
        }
        if self.native_intents().is_empty() {
            return Ok(());
        }
        let target_name = profile.target_name();
        let mut resolved_evaluation = None;
        for intent in self
            .native_intents()
            .iter()
            .filter(|intent| intent.target.canonical_name() == target_name)
        {
            // The checked handoff validates every declaration index and requires
            // the completed evaluation whenever the Build produced an intent.
            let declaration = &self.native_declarations()[intent.declaration as usize];
            let evaluation = match resolved_evaluation {
                Some(evaluation) => evaluation,
                None => {
                    let evaluation = self
                        .native_evaluation()
                        .ok_or("installed native binding lost its completed Build evaluation")?;
                    resolved_evaluation = Some(evaluation);
                    evaluation
                }
            };
            bindings.push(build_model::receipts::NativeBindingMaterialization {
                requirement_identity: Box::from(declaration.requirement_identity.as_ref()),
                service_declaration: declaration.service_declaration,
                target: Box::from(target_name),
                producer_identity: Box::from(
                    declaration.source.producer.callable_identity.as_ref(),
                ),
                supplier_package: self.package(),
                source_occurrence_digest: declaration.source.source_occurrence_digest,
                locator: intent.locator.clone(),
                evaluation: Arc::clone(evaluation),
            });
        }
        Ok(())
    }
}

impl crate::package::PackageCompilationInputs {
    /// Admit retained native declarations against the selected Product dependencies.
    /// The consuming source resolves their symbol handles in its own typing arena.
    pub fn product_native_bindings(
        &self,
    ) -> Result<
        Vec<source_compiler::compile_product::PackageNativeBindings<'_>>,
        Vec<diagnostics::Diagnostic>,
    > {
        let mut verified_sources =
            crate::package::provider_selections::VerifiedSourceTable::default();
        self.product_native_bindings_with_table(&mut verified_sources)
    }

    pub fn admitted_product_providers_and_native_bindings(
        &self,
    ) -> Result<
        (
            Vec<retained_product_selections::RetainedProviderSelection>,
            Vec<source_compiler::compile_product::PackageNativeBindings<'_>>,
        ),
        Vec<diagnostics::Diagnostic>,
    > {
        let mut verified_sources =
            crate::package::provider_selections::VerifiedSourceTable::default();
        let defaults = self.admitted_package_provider_selections_with_table(
            crate::build_declarations::DependencyPurpose::Product,
            &mut verified_sources,
        )?;
        let native = self.product_native_bindings_with_table(&mut verified_sources)?;
        Ok((defaults, native))
    }

    pub(in crate::package) fn product_native_bindings_with_table(
        &self,
        verified_sources: &mut crate::package::provider_selections::VerifiedSourceTable,
    ) -> Result<
        Vec<source_compiler::compile_product::PackageNativeBindings<'_>>,
        Vec<diagnostics::Diagnostic>,
    > {
        self.dependency_build_handoff_instances()
            .filter(|(scope, _)| *scope == crate::build_declarations::DependencyPurpose::Product)
            .map(|(_, handoff)| {
                let declarations = if handoff.native_declarations().is_empty() {
                    Vec::new()
                } else {
                    self.admit_package_native_declarations(handoff, verified_sources)?
                };
                Ok(source_compiler::compile_product::PackageNativeBindings {
                    declarations,
                    intents: handoff.native_intents(),
                    evaluation: handoff.native_evaluation(),
                })
            })
            .collect()
    }

    fn admit_package_native_declarations(
        &self,
        handoff: &PackageBuildHandoff,
        verified_sources: &mut crate::package::provider_selections::VerifiedSourceTable,
    ) -> Result<Vec<CapturedNativeDeclaration>, Vec<diagnostics::Diagnostic>> {
        let mut needed_sources = Vec::new();
        handoff
            .native_declarations()
            .iter()
            .map(|declaration| {
                let mut admitted = declaration.clone();
                let requirement_index = self.verify_retained_product_declaration_indexed(
                    handoff,
                    &declaration.requirement,
                    verified_sources,
                )?;
                if !verified_sources
                    .is_identity_entry(requirement_index, declaration.requirement.source())
                {
                    admitted.requirement = self.admit_retained_product_declaration_indexed(
                        handoff,
                        &declaration.requirement,
                        verified_sources,
                    )?;
                }
                if let Some(application) = declaration.application.as_ref() {
                    let all_identity = self.verify_retained_product_application_identity(
                        handoff,
                        application,
                        verified_sources,
                        &mut needed_sources,
                    )?;
                    if !all_identity {
                        admitted.application =
                            Some(self.admit_retained_product_application_indexed(
                                handoff,
                                application,
                                verified_sources,
                            )?);
                    }
                }
                Ok(admitted)
            })
            .collect()
    }
}
