//! Bind the returned Build's selections to the dependency's own Product declarations.
#[cfg(feature = "legacy-typed-trees")]
use crate::compile_product::provider_declarations::capture_provider_selection;
use crate::{StageSource, declaration_selection};
use declaration_selection::{CapturedNativeIntent, NativeBindingFormation};
use diagnostics::{Diagnostic, DriverRefusalKind};
use retained_product_selections::{CapturedNativeDeclaration, RetainedProviderSelection};
use semantic_vocabulary::source_selections::ProductTarget;

pub struct PackageHandoffDeclarations {
    pub providers: Vec<RetainedProviderSelection>,
    pub native: Vec<CapturedNativeDeclaration>,
    pub intents: Vec<CapturedNativeIntent>,
    pub deferred_services: Vec<(String, Vec<String>)>,
}

/// The providers selected for one immediate interpreted product. Keep overrides
/// and package defaults separate until the receiving Build settles each slot.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct InterpretedProviderSelections {
    pub(crate) overrides: Vec<RetainedProviderSelection>,
    pub(crate) defaults: Vec<RetainedProviderSelection>,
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
            .map(|file| file.path.as_path())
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
                    .binary_search(&subject.source().path.as_path())
                    .is_ok()
            })
        });
        let mut missing = Vec::new();
        let mut require = |file: &source_admission::SourceFile| {
            if file.resolution_stratum == SourceResolutionStratum::Base
                && build_files.binary_search(&file.path.as_path()).is_err()
            {
                missing.push(file.path.clone());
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

#[cfg(feature = "legacy-typed-trees")]
impl crate::ProductDeclarations {
    /// Resolve the predecessor's executed selections with its original authors
    /// and the exact files and registered packages granted to its product.
    pub fn interpreted_provider_selections(
        &self,
        policy: crate::compile_product::ProductPolicyInputs<'_>,
        subject: Option<semantic_vocabulary::PackageKeyIdentity>,
    ) -> Result<InterpretedProviderSelections, Vec<Diagnostic>> {
        let applicable = |target: Option<ProductTarget>| {
            target.is_none_or(|target| target == ProductTarget::Interpreter)
        };
        let selected = policy.executed.iter().any(|event| {
            event.request.operation == declaration_selection::BuildOperation::ProviderSelection
                && applicable(event.target)
        });
        if !selected {
            return Ok(Default::default());
        }
        let mut typed = self.typed.as_ref().clone();
        let (_, admitted) = policy.admit(&mut typed, subject, None)?;
        Ok(InterpretedProviderSelections {
            overrides: capture_providers(
                &typed,
                admitted
                    .providers
                    .iter()
                    .filter(|choice| applicable(choice.target)),
            )?,
            defaults: Vec::new(),
        })
    }
}

#[cfg(feature = "legacy-typed-trees")]
fn capture_providers<'a>(
    typed: &crate::source_state::TypedTrees,
    selected: impl Iterator<Item = &'a crate::compile_product::provider_declarations::ProviderSelection>,
) -> Result<Vec<RetainedProviderSelection>, Vec<Diagnostic>> {
    selected
        .map(|row| {
            capture_provider_selection(typed, row).map_err(|reason| {
                vec![
                    Diagnostic::error(reason)
                        .with_refusal_kind(DriverRefusalKind::ProviderSelectionInvalid),
                ]
            })
        })
        .collect()
}

#[cfg(feature = "legacy-typed-trees")]
pub fn package_handoff_declarations_with_timings(
    source: StageSource<'_>,
    formations: &[NativeBindingFormation],
    timings: &mut crate::CompileTimings,
) -> Result<PackageHandoffDeclarations, Vec<Diagnostic>> {
    let package = source.product.subject.ok_or_else(|| {
        vec![
            Diagnostic::error("a dependency Build handoff requires a named package")
                .with_refusal_kind(DriverRefusalKind::MissingNamedPackage),
        ]
    })?;
    if source.product.policy.declared.is_empty()
        && source.product.policy.executed.is_empty()
        && source.product.policy.native_bindings.is_empty()
        && formations.is_empty()
    {
        return Ok(PackageHandoffDeclarations {
            providers: Vec::new(),
            native: Vec::new(),
            intents: Vec::new(),
            deferred_services: Vec::new(),
        });
    }
    let (product, declarations) = source.resolve_declarations(timings)?;
    // Dependency handoff uses only the package's typed declarations and Build requests.
    timings.record_result(
        artifacts::compile_timings::StageMeta::new(
            "dependency handoff / capture declarations",
            "TypedTrees",
            "PackageHandoffDeclarations",
        ),
        || {
            let mut typed = declarations.into_typed();
            let (_, admitted) = product.policy.admit(&mut typed, Some(package), None)?;
            let providers = capture_providers(&typed, admitted.providers.iter())?;
            let (native, intents) = crate::compile_product::capture_package_native_bindings(
                &mut typed,
                package,
                formations,
                product.policy.native_bindings,
            )?;
            Ok(PackageHandoffDeclarations {
                providers,
                native,
                intents,
                deferred_services: admitted.declarations.deferred_services,
            })
        },
    )
}

/// Zero-`TypedTrees` package export summary extracted directly from frozen
/// `SyntaxTrees` + Stage 02–03 additive side-tables (`ResolvedSideTable`,
/// `TypedSideTable`).
#[allow(dead_code)]
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SideTablePackageHandoffSummary {
    pub public_machines: Vec<(String, u32)>,
    pub public_consts: Vec<(String, u32)>,
    pub public_data: Vec<(String, u32)>,
    pub public_domains: Vec<(String, u32)>,
    pub public_traits: Vec<(String, u32)>,
    pub boundary_claims: Vec<(String, u32)>,
    pub public_conformances: usize,
}

#[allow(dead_code)]
impl SideTablePackageHandoffSummary {
    /// Extract a package's public export and boundary-claim summary directly from
    /// a [`StageSource`] through Stages 02–03 additive side-tables without
    /// constructing `TypedTrees`. Fails closed with `MissingNamedPackage` when
    /// `source.product.subject` is `None` or when Stage 02/03 refuses.
    pub fn from_stage_source(
        source: &StageSource<'_>,
        timings: &mut crate::CompileTimings,
    ) -> Result<Self, Vec<Diagnostic>> {
        if source.product.subject.is_none() {
            return Err(vec![
                Diagnostic::error("a dependency Build handoff requires a named package")
                    .with_refusal_kind(DriverRefusalKind::MissingNamedPackage),
            ]);
        }
        let request =
            crate::driver::side_table_pipeline::SideTablePipelineRequest::from_stage_source(
                source, None, timings,
            )?;
        let resolved =
            syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(request.resolution);
        if !resolved.is_ok() {
            return Err(diagnostics::DiagnosticStage::Resolution.attribute(
                resolved
                    .side_table
                    .refusals()
                    .iter()
                    .map(|refusal| {
                        Diagnostic::error(format!(
                            "side-table resolution refused ({:?})",
                            refusal.kind
                        ))
                    })
                    .collect(),
            ));
        }
        let typed = symbol_resolved_trees_to_typed_trees::type_resolved_syntax_program(resolved);
        if !typed.is_ok() {
            return Err(diagnostics::DiagnosticStage::Typing.attribute(
                typed
                    .typed
                    .refusals()
                    .iter()
                    .map(|refusal| {
                        Diagnostic::error(format!("side-table typing refused ({:?})", refusal.kind))
                    })
                    .collect(),
            ));
        }
        Ok(Self::from_side_tables(
            &typed.ast,
            &typed.dense_index,
            &typed.resolved,
            &typed.typed,
        ))
    }

    pub fn from_side_tables(
        syntax: &syntax_trees::SyntaxTrees,
        dense_index: &syntax_trees::DenseSyntaxIndex,
        resolved: &symbol_resolved_trees::side_table::ResolvedSideTable,
        typed: &typed_trees::side_table::TypedSideTable,
    ) -> Self {
        use syntax_trees::item::{CapabilityContractKind, Item};

        let mut summary = Self::default();
        for &handle in &syntax.roots.items {
            let Some(slot) = dense_index.items.slot_index(handle) else {
                continue;
            };
            let symbol_id = resolved.item_syms.get_raw_slot(slot as usize).unwrap_or(0);
            let _ = typed.item_types.as_slice().get(slot as usize);
            match syntax.root_item(handle) {
                Item::Machine(machine) => {
                    if machine.is_public {
                        summary
                            .public_machines
                            .push((machine.name.as_str(syntax).to_owned(), symbol_id));
                    }
                    if machine.boundary
                        && machine.bodyless
                        && syntax
                            .items
                            .capability_contracts(machine.contracts)
                            .iter()
                            .any(|contract| {
                                matches!(contract.kind, CapabilityContractKind::Ensures)
                                    && !contract.facts.is_empty()
                            })
                    {
                        summary
                            .boundary_claims
                            .push((machine.name.as_str(syntax).to_owned(), symbol_id));
                    }
                }
                Item::Const(constant) if constant.is_public => {
                    summary
                        .public_consts
                        .push((constant.name.as_str(syntax).to_owned(), symbol_id));
                }
                Item::Data(data) if data.is_public => {
                    summary
                        .public_data
                        .push((data.name.as_str(syntax).to_owned(), symbol_id));
                }
                Item::Domain(domain) if domain.is_public => {
                    summary
                        .public_domains
                        .push((domain.name.as_str(syntax).to_owned(), symbol_id));
                }
                Item::Trait(trait_def) if trait_def.is_public => {
                    summary
                        .public_traits
                        .push((trait_def.name.as_str(syntax).to_owned(), symbol_id));
                }
                Item::Conformance(conformance) if conformance.is_public => {
                    summary.public_conformances += 1;
                }
                _ => {}
            }
        }
        summary
    }
}

#[cfg(test)]
mod tests {
    use super::{InterpretedProviderSelections, SideTablePackageHandoffSummary};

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

    #[test]
    fn side_table_package_handoff_summary_extracts_public_exports_without_typed_trees() {
        let source_text = "\
public data Packet [copy] {
    value: u64;
}

data PrivateHelper [copy] {
    raw: u64;
}

public domain u64::Small requires self <= 10;

public machine run(packet: Packet) -> u64 {
    packet.value
}

machine internal() -> u64 {
    0
}
";
        let tokens = crate::test_support::frontend_fixture::Lexer::new(source_text)
            .tokenize()
            .expect("lex handoff fixture");
        let mut syntax = syntax_trees::SyntaxTrees::new(source_text::SourceId(0));
        source_parser::parse_with_origin(
            &mut syntax,
            source_text::SourceId(0),
            std::sync::Arc::from(source_text),
            None,
            &tokens,
        )
        .expect("parse handoff fixture");

        let resolved = syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(
            syntax_trees_to_symbol_resolved_trees::ResolutionRequest::new(syntax),
        );
        assert!(resolved.is_ok());
        let typed = symbol_resolved_trees_to_typed_trees::type_resolved_syntax_program(resolved);
        assert!(typed.is_ok());

        let summary = SideTablePackageHandoffSummary::from_side_tables(
            &typed.ast,
            &typed.dense_index,
            &typed.resolved,
            &typed.typed,
        );
        assert_eq!(summary.public_machines.len(), 1);
        assert_eq!(summary.public_machines[0].0, "run");
        assert_ne!(summary.public_machines[0].1, 0);
        assert_eq!(summary.public_data.len(), 1);
        assert_eq!(summary.public_data[0].0, "Packet");
        assert_eq!(summary.public_domains.len(), 1);
        assert_eq!(summary.public_domains[0].0, "u64::Small");
    }

    #[test]
    fn side_table_package_handoff_from_stage_source_requires_named_package_and_extracts_exports() {
        use crate::compile_product::ProductSourceInputs;
        use semantic_vocabulary::{PackageKeyIdentity, source_selections::ProductTarget};
        use std::path::PathBuf;
        use std::sync::Arc;

        let source_text = "\
public const LIMIT: u64 = 16;
public boundary machine verified_ext(value: u64) -> u64 ensures result == value;
public machine entry() -> u64 { LIMIT }
";
        let mut files = crate::representations::source_inputs::SourceMap::default();
        let package = PackageKeyIdentity::from_digest([0x33; 32]).expect("fixture package key");
        let root_id = files
            .add_with_metadata(
                PathBuf::from("pkg/lib.omg"),
                source_text.to_owned(),
                PathBuf::from("pkg"),
                Some(package),
                source_admission::SourceOrigin::User,
            )
            .source_id;
        let parsed = crate::ParsedStageSources::parse(Arc::new(files), vec![root_id], Vec::new())
            .expect("parse stage source fixture");

        let base_inputs = ProductSourceInputs {
            reach_policy: Default::default(),
            build_accounting: None,
            declaration_scope: None,
            build_host: ProductTarget::LinuxX86_64,
            targets: &[],
            realization_targets: &[],
            calling_targets: &[],
            subject: None,
            root_binding_requests: &[],
            policy: Default::default(),
            default_provider_selections: &[],
            native_bindings: Default::default(),
            optimizations: Default::default(),
            proof_index_expansion_terms: 64,
            automatic_discharge: crate::AutomaticDischargeMode::Default,
        };

        // Negative twin: unnamed package fails closed with MissingNamedPackage.
        let unnamed_stage = crate::StageSource {
            parsed: Box::new(parsed.clone()),
            product: base_inputs.clone(),
        };
        let refusal = SideTablePackageHandoffSummary::from_stage_source(
            &unnamed_stage,
            &mut crate::CompileTimings::default(),
        )
        .expect_err("unnamed package handoff must fail closed");
        assert_eq!(
            refusal[0].refusal_kind,
            Some(diagnostics::RefusalKind::Driver(
                crate::DriverRefusalKind::MissingNamedPackage
            ))
        );

        // Positive case: named package extracts public const, machines, and boundary claim.
        let mut named_inputs = base_inputs;
        named_inputs.subject = Some(package);
        let named_stage = crate::StageSource {
            parsed: Box::new(parsed),
            product: named_inputs,
        };
        let summary = SideTablePackageHandoffSummary::from_stage_source(
            &named_stage,
            &mut crate::CompileTimings::default(),
        )
        .expect("named package handoff succeeds via side tables");
        assert_eq!(summary.public_consts.len(), 1);
        assert_eq!(summary.public_consts[0].0, "LIMIT");
        assert_eq!(summary.public_machines.len(), 2);
        assert_eq!(summary.boundary_claims.len(), 1);
        assert_eq!(summary.boundary_claims[0].0, "verified_ext");
    }
}
