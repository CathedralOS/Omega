//! Bind Build's authored and executed requests against a Product's typed declarations.
use super::super::ProductPolicyInputs;
use super::super::providers::provider_requests;
use super::behavior_exclusions::SideTableAuthoredBehaviorExclusion;
use super::declaration_lookup::{
    SideTableAuthoredRootGrant, SideTableOpaqueRepresentationSelection,
    collect_opaque_representations_from_side_tables, collect_product_root_grants_from_side_tables,
};
use super::declarations::SideTableAdmittedProductDeclarations;
use crate::compile_product::bindings::native_binding_declarations::{
    SideTableNativeBindingSelection, collect_native_bindings_from_side_tables,
};
use crate::compile_product::bindings::native_export_data::SideTableAdmittedNativeExportConstant;
use crate::compile_product::declarations::AdmittedProductDeclarations;
use crate::compile_product::native_binding_declarations::NativeBindingSelection;
use crate::compile_product::provider_declarations::ProviderSelection;
use crate::declaration_selection::CapturedNativeIntent;
use crate::declaration_selection::ExecutedNativeBinding;
use crate::source_state::opaque_representations::OpaqueRepresentationSelection;
use build_model::behavior_exclusions::AuthoredBehaviorExclusion;
use diagnostics::{Diagnostic, DriverRefusalKind};
use retained_product_selections::CapturedNativeDeclaration;
use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
use symbols::SymbolHandle;
use symbols::root_grants::AuthoredRootGrant;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};
#[cfg(feature = "legacy-typed-trees")]
use typed_trees::TypedTrees;

/// Side-table counterpart of [`AdmittedNativeExportMachine`] keyed by Stage 02 [`SymbolId`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableAdmittedNativeExportMachine {
    pub symbol: SymbolId,
    pub declaration_path: String,
    pub target: semantic_vocabulary::source_selections::ProductTarget,
    pub source_span: source_text::SourceSpan,
}

/// Side-table counterpart of [`AdmittedProductPolicy`] assembled directly from
/// frozen `SyntaxTrees` + `ResolvedSideTable` + `SourceMap` without `TypedTrees`.
#[derive(Debug, Default, Clone)]
pub struct SideTableAdmittedProductPolicy {
    pub representations: Vec<SideTableOpaqueRepresentationSelection>,
    pub native_bindings: Vec<SideTableNativeBindingSelection>,
    pub native_export_machines: Vec<SideTableAdmittedNativeExportMachine>,
    pub native_export_constants: Vec<SideTableAdmittedNativeExportConstant>,
    pub grants: Vec<SideTableAuthoredRootGrant>,
    pub declarations: SideTableAdmittedProductDeclarations,
    pub exclusions: Vec<SideTableAuthoredBehaviorExclusion>,
}

/// Side-table counterpart of [`admit_product_policy`]: admits declarations,
/// root grants, opaque representations, native bindings, and behavior exclusions
/// directly over frozen `SyntaxTrees` + `ResolvedSideTable` + `SourceMap`, with
/// zero `TypedTrees` dependency.
pub fn admit_product_policy_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    activation: Option<SymbolId>,
    supplier_package: Option<semantic_vocabulary::PackageKeyIdentity>,
    request: &ProductPolicyInputs<'_>,
) -> Result<SideTableAdmittedProductPolicy, Vec<Diagnostic>> {
    let declarations = super::declarations::admit_from_side_tables(
        syntax,
        dense_index,
        resolved,
        sources,
        activation,
        request.declared,
        request.executed,
    )?;
    let representations = collect_opaque_representations_from_side_tables(
        syntax,
        dense_index,
        resolved,
        sources,
        activation,
        request.declared,
        request.executed,
    )?;
    let native_bindings = collect_native_bindings_from_side_tables(
        syntax,
        dense_index,
        resolved,
        sources,
        supplier_package,
        request.native_bindings,
    )?;
    let grants = collect_product_root_grants_from_side_tables(
        syntax,
        dense_index,
        resolved,
        sources,
        activation,
        request.declared,
        request.executed,
    )?;
    let exclusions = super::behavior_exclusions::admit_from_side_tables(
        syntax,
        dense_index,
        resolved,
        sources,
        activation,
        request.declared,
        request.executed,
        request.exclusions,
    )?;
    Ok(SideTableAdmittedProductPolicy {
        representations,
        native_bindings,
        native_export_machines: Vec::new(),
        native_export_constants: Vec::new(),
        grants,
        declarations,
        exclusions,
    })
}

#[derive(Debug, Clone)]
pub(crate) struct AdmittedNativeExportMachine {
    pub symbol: SymbolHandle,
    pub declaration_path: String,
    pub target: semantic_vocabulary::source_selections::ProductTarget,
    pub source_span: source_text::SourceSpan,
}

pub(crate) struct AdmittedProductPolicy {
    pub providers: Vec<ProviderSelection>,
    pub exports: Vec<ProviderSelection>,
    pub representations: Vec<OpaqueRepresentationSelection>,
    pub native_bindings: Vec<NativeBindingSelection>,
    pub native_export_machines: Vec<AdmittedNativeExportMachine>,
    pub native_export_constants:
        Vec<crate::compile_product::bindings::native_export_data::AdmittedNativeExportConstant>,
    pub grants: Vec<AuthoredRootGrant>,
    pub declarations: AdmittedProductDeclarations,
    pub exclusions: Vec<AuthoredBehaviorExclusion>,
    pub accounting: crate::compile_time_invocations::SourceCompletionAccounting,
}

#[cfg(feature = "legacy-typed-trees")]
pub(crate) fn capture_package_native_bindings(
    typed: &mut TypedTrees,
    package: semantic_vocabulary::PackageKeyIdentity,
    formations: &[crate::declaration_selection::NativeBindingFormation],
    executed: &[ExecutedNativeBinding],
) -> Result<(Vec<CapturedNativeDeclaration>, Vec<CapturedNativeIntent>), Vec<Diagnostic>> {
    if formations.is_empty() && executed.is_empty() {
        return Ok((Vec::new(), Vec::new()));
    }
    let lookups = crate::source_state::product_operand::ProductSourceLookups::new(typed);
    for formation in formations {
        let author = lookups
            .resolve_author(&typed.symbols, formation.author)
            .map_err(|reason| {
                vec![
                    Diagnostic::error(reason)
                        .with_refusal_kind(DriverRefusalKind::BuildRequestAuthorInvalid),
                ]
            })?;
        let [operand] = formation.request.operands.as_ref() else {
            return Err(vec![
                Diagnostic::error("native formation lost its exact requirement operand")
                    .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid),
            ]);
        };
        typed_trees::product_operand::formation::prepare_product_requirement_operand(
            typed, &lookups, operand, author, None,
        )?;
    }
    crate::compile_product::native_binding_declarations::capture_package_intents(
        typed, package, formations, executed,
    )
}

#[cfg(feature = "legacy-typed-trees")]
pub(in super::super) fn admit_product_policy(
    typed: &mut TypedTrees,
    activation: Option<SymbolHandle>,
    request: &ProductPolicyInputs<'_>,
    test: Option<&crate::registered_tests::TestRoot>,
) -> Result<AdmittedProductPolicy, Vec<Diagnostic>> {
    use crate::declaration_selection::BuildOperation;
    let formations =
        provider_requests::product_formation_authors(typed, request.declared, |request| {
            matches!(
                request.operation,
                BuildOperation::NativeBinding
                    | BuildOperation::ServiceAudit
                    | BuildOperation::ServiceDescription
                    | BuildOperation::TestGroupRegistration
            ) || provider_requests::has_product_application(request)
        })?;
    // A test product obtains its provider events from the exact registered group.
    // Its groups must therefore close their own applications before that choice.
    provider_requests::prepare_product_applications(
        typed,
        &formations,
        request.executed,
        |operation| operation == BuildOperation::TestGroupRegistration,
    )?;
    let declaration_formations = formations
        .iter()
        .filter(|(request, _)| {
            matches!(
                request.operation,
                BuildOperation::ServiceAudit
                    | BuildOperation::ServiceDescription
                    | BuildOperation::TestGroupRegistration
            )
        })
        .cloned()
        .collect::<Vec<_>>();
    let declarations = crate::compile_product::declarations::admit(
        typed,
        activation,
        request.declared,
        request.executed,
        &declaration_formations,
    )?;
    let provider_events = match test {
        Some(test) => {
            &test
                .registration(typed, &declarations.test_groups)?
                .configuration
                .providers[..]
        }
        None => request.executed,
    };
    let mut accounting = crate::compile_time_invocations::SourceCompletionAccounting::default();
    let providers = provider_requests::admit_product_provider_requests(
        typed,
        activation,
        request.declared,
        provider_events,
        &formations,
        &mut accounting,
    )?;
    super::super::providers::provider_declarations::evaluate_provider_request_constants(
        typed,
        source_provenance::DependencyScope::Product,
        request.declared,
        request.executed,
        BuildOperation::ProviderExport,
        &mut accounting,
    )?;
    let exports = super::super::providers::provider_declarations::collect_provider_records(
        super::super::providers::provider_declarations::ProviderPlanningContext::new(
            typed,
            source_provenance::DependencyScope::Product,
        ),
        activation,
        request.declared,
        request.executed,
        BuildOperation::ProviderExport,
    )?;
    let mut native_formations = formations
        .iter()
        .filter(|(request, _)| request.operation == BuildOperation::NativeBinding)
        .peekable();
    if native_formations.peek().is_some() {
        let lookups = crate::source_state::product_operand::ProductSourceLookups::new(typed);
        for (request, author) in native_formations {
            let [operand] = request.operands.as_ref() else {
                return Err(vec![
                    Diagnostic::error("native binding lost its exact requirement operand")
                        .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid),
                ]);
            };
            typed_trees::product_operand::formation::prepare_product_requirement_operand(
                typed, &lookups, operand, *author, None,
            )?;
        }
    }
    let representations = super::declaration_lookup::collect_opaque_representations(
        typed,
        activation,
        request.declared,
        request.executed,
    )?;
    let native_bindings = crate::compile_product::native_binding_declarations::collect(
        typed,
        activation,
        request.declared,
        request.native_bindings,
        &formations,
    )?;
    let (native_export_machines, native_export_constants) =
        resolve_native_exports(typed, request.native_exports)?;
    let grants = super::declaration_lookup::collect_product_root_grants(
        typed,
        activation,
        request.declared,
        request.executed,
        &providers,
    )?;
    let exclusions = super::behavior_exclusions::admit(
        typed,
        activation,
        request.declared,
        request.executed,
        request.exclusions,
    )?;
    Ok(AdmittedProductPolicy {
        providers,
        exports,
        representations,
        native_bindings,
        native_export_machines,
        native_export_constants,
        grants,
        declarations,
        exclusions,
        accounting,
    })
}

#[cfg(feature = "legacy-typed-trees")]
fn resolve_native_exports(
    typed: &TypedTrees,
    exports: &[crate::declaration_selection::ExecutedNativeExport],
) -> Result<
    (
        Vec<AdmittedNativeExportMachine>,
        Vec<crate::compile_product::bindings::native_export_data::AdmittedNativeExportConstant>,
    ),
    Vec<Diagnostic>,
> {
    enum ResolvedExport {
        Machine(SymbolHandle),
        Const(SymbolHandle),
    }

    let candidate_symbol = |candidate: &ResolvedExport| match *candidate {
        ResolvedExport::Machine(symbol) | ResolvedExport::Const(symbol) => symbol,
    };

    let mut machines: Vec<AdmittedNativeExportMachine> = Vec::new();
    let mut constants: Vec<
        crate::compile_product::bindings::native_export_data::AdmittedNativeExportConstant,
    > = Vec::new();
    let mut diagnostics = Vec::new();
    for export in exports {
        let [operand] = export.request.operands.as_ref() else {
            diagnostics.push(
                Diagnostic::error("native export lost its exact declaration operand")
                    .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
                    .with_source_span(export.request.source_span),
            );
            continue;
        };
        let path = operand.path.as_str();
        let occurrence = typed.symbols.rejoin_product_occurrence(operand.source_span);
        let scope = super::declaration_lookup::ProductScope::new(typed, occurrence, path);
        let mut candidates = Vec::new();
        for machine in typed.machines() {
            let symbol = machine.symbol;
            if !typed.symbols.symbol_source_is_selected(symbol)
                || typed.symbols.authored_origin(symbol) != symbol
            {
                continue;
            }
            if scope.contains(typed, symbol, machine.is_public) {
                candidates.push(ResolvedExport::Machine(symbol));
            }
        }
        for declaration in typed.const_declarations() {
            let symbol = declaration.symbol;
            if !typed.symbols.symbol_source_is_selected(symbol)
                || typed.symbols.authored_origin(symbol) != symbol
            {
                continue;
            }
            if scope.contains(typed, symbol, declaration.is_public) {
                candidates.push(ResolvedExport::Const(symbol));
            }
        }
        if candidates.len() > 1 {
            let exact_candidates: Vec<_> = candidates
                .iter()
                .filter(|candidate| {
                    typed
                        .symbols
                        .display_path(candidate_symbol(candidate), "::")
                        == scope.path
                })
                .map(|candidate| match *candidate {
                    ResolvedExport::Machine(symbol) => ResolvedExport::Machine(symbol),
                    ResolvedExport::Const(symbol) => ResolvedExport::Const(symbol),
                })
                .collect();
            if !exact_candidates.is_empty() {
                candidates = exact_candidates;
            }
        }
        // Fallback only for synthetic Build occurrences whose span has no rejoined source file.
        if candidates.is_empty()
            && !path.starts_with('|')
            && occurrence.span.start == occurrence.span.end
        {
            let has_separator = path.contains("::");
            let leaf = path.rsplit("::").next().unwrap_or(path);
            let mut exact = Vec::new();
            let mut by_leaf = Vec::new();
            for machine in typed.machines() {
                let symbol = machine.symbol;
                if !typed.symbols.symbol_source_is_selected(symbol)
                    || typed.symbols.authored_origin(symbol) != symbol
                {
                    continue;
                }
                if typed.symbols.display_path(symbol, "::") == path {
                    exact.push(ResolvedExport::Machine(symbol));
                } else if !has_separator && typed.symbols.name(symbol) == leaf {
                    by_leaf.push(ResolvedExport::Machine(symbol));
                }
            }
            for declaration in typed.const_declarations() {
                let symbol = declaration.symbol;
                if !typed.symbols.symbol_source_is_selected(symbol)
                    || typed.symbols.authored_origin(symbol) != symbol
                {
                    continue;
                }
                if typed.symbols.display_path(symbol, "::") == path {
                    exact.push(ResolvedExport::Const(symbol));
                } else if !has_separator && typed.symbols.name(symbol) == leaf {
                    by_leaf.push(ResolvedExport::Const(symbol));
                }
            }
            candidates = if !exact.is_empty() { exact } else { by_leaf };
        }

        match candidates.as_slice() {
            [ResolvedExport::Machine(symbol)] => {
                if !machines
                    .iter()
                    .any(|entry| entry.symbol == *symbol && entry.target == export.target)
                {
                    machines.push(AdmittedNativeExportMachine {
                        symbol: *symbol,
                        declaration_path: path.to_owned(),
                        target: export.target,
                        source_span: operand.source_span,
                    });
                }
            }
            [ResolvedExport::Const(symbol)] => {
                match crate::compile_product::bindings::native_export_data::validate_exported_data_const(
                    typed,
                    *symbol,
                    path,
                    operand.source_span,
                ) {
                    Ok(()) => {
                        if !constants
                            .iter()
                            .any(|entry| entry.symbol == *symbol && entry.target == export.target)
                        {
                            constants.push(
                                crate::compile_product::bindings::native_export_data::AdmittedNativeExportConstant {
                                    symbol: *symbol,
                                    declaration_path: path.to_owned(),
                                    target: export.target,
                                    source_span: operand.source_span,
                                },
                            );
                        }
                    }
                    Err(diagnostic) => diagnostics.push(diagnostic),
                }
            }
            [] => {
                diagnostics.push(
                    Diagnostic::error(format!(
                        "native export operand `{path}` does not resolve to a visible Product machine or immutable `CLayout`/`LayoutStorage` constant"
                    ))
                    .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
                    .with_source_span(operand.source_span),
                );
            }
            _ => {
                diagnostics.push(
                    Diagnostic::error(format!(
                        "native export operand `{path}` is ambiguous within this Product"
                    ))
                    .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
                    .with_source_span(operand.source_span),
                );
            }
        }
    }
    if !diagnostics.is_empty() {
        return Err(diagnostics);
    }
    Ok((machines, constants))
}

#[cfg(test)]
mod tests {
    use super::admit_product_policy_from_side_tables;
    use crate::compile_product::ProductPolicyInputs;
    use crate::declaration_selection::{
        BuildOperation, EnumExclusionRequest, ExclusionVocabulary, ExecutedEnumExclusion,
        ExecutedNativeBinding, ExecutedProductSelection, ProductDeclarationOperand,
        ProductDeclarationRequest,
    };
    use diagnostics::DriverRefusalKind;
    use semantic_vocabulary::source_selections::ProductTarget;
    use semantic_vocabulary::{CrashCause, NativeBindingLocator};
    use std::path::PathBuf;
    use std::sync::Arc;
    use symbol_resolved_trees::side_table::SymbolId;

    #[test]
    fn admit_product_policy_from_side_tables_admits_bindings_audits_grants_and_exclusions() {
        let build_source = "machine build() { }\n";
        let product_source = "\
public boundary trait Clock {
    machine now() reaches none;
}
public boundary machine host_tick() reaches none;
boundary data Handle;
data RawHandle { raw: u64; }
";
        let mut build_sources = crate::source_inputs::SourceMap::from_files(Vec::new());
        let mut build_file = build_sources
            .add_with_metadata(
                PathBuf::from("build.omg"),
                build_source.to_owned(),
                PathBuf::from("."),
                None,
                source_admission::SourceOrigin::User,
            )
            .clone();
        build_file.dependency_scope = source_provenance::DependencyScope::Build;
        let build_source_id = build_file.source_id;
        let mut sources = crate::source_inputs::SourceMap::from_files(vec![build_file]);
        let product_source_id = sources
            .add_with_metadata(
                PathBuf::from("src/lib.omg"),
                product_source.to_owned(),
                PathBuf::from("src"),
                None,
                source_admission::SourceOrigin::User,
            )
            .source_id;

        let mut syntax = syntax_trees::SyntaxTrees::default();
        let mut scratch = tokens::TokenScratch::default();
        for (source_id, text) in [
            (build_source_id, build_source),
            (product_source_id, product_source),
        ] {
            let lexed =
                source_lexer::lex_unit_reusing(text, &mut scratch).expect("lex policy source");
            source_parser::parse_with_origin(
                &mut syntax,
                source_id,
                Arc::from(text),
                Some(true),
                &lexed,
            )
            .expect("parse policy source");
        }
        let resolved = syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(
            syntax_trees_to_symbol_resolved_trees::ResolutionRequest::new(syntax),
        );
        assert!(resolved.is_ok(), "unexpected Stage 02 refusals");

        let build_span =
            source_text::SourceSpan::new(build_source_id, source_text::Span::new(8, 13));
        let audit_req = Arc::new(ProductDeclarationRequest {
            source_span: source_text::SourceSpan::new(
                build_source_id,
                source_text::Span::new(0, 5),
            ),
            operation: BuildOperation::ServiceAudit,
            operands: vec![ProductDeclarationOperand {
                path: "Clock".to_owned(),
                source_span: build_span,
                application: None,
            }]
            .into_boxed_slice(),
        });
        let grant_req = Arc::new(ProductDeclarationRequest {
            source_span: source_text::SourceSpan::new(
                build_source_id,
                source_text::Span::new(6, 10),
            ),
            operation: BuildOperation::BoundaryAcceptance,
            operands: vec![ProductDeclarationOperand {
                path: "host_tick".to_owned(),
                source_span: build_span,
                application: None,
            }]
            .into_boxed_slice(),
        });
        let opaque_req = Arc::new(ProductDeclarationRequest {
            source_span: source_text::SourceSpan::new(
                build_source_id,
                source_text::Span::new(11, 15),
            ),
            operation: BuildOperation::RepresentationSelection,
            operands: vec![
                ProductDeclarationOperand {
                    path: "Handle".to_owned(),
                    source_span: build_span,
                    application: None,
                },
                ProductDeclarationOperand {
                    path: "RawHandle".to_owned(),
                    source_span: build_span,
                    application: None,
                },
            ]
            .into_boxed_slice(),
        });
        let native_req = Arc::new(ProductDeclarationRequest {
            source_span: source_text::SourceSpan::new(
                build_source_id,
                source_text::Span::new(16, 18),
            ),
            operation: BuildOperation::NativeBinding,
            operands: vec![ProductDeclarationOperand {
                path: "Clock::now".to_owned(),
                source_span: build_span,
                application: None,
            }]
            .into_boxed_slice(),
        });

        let declared = vec![
            Arc::clone(&audit_req),
            Arc::clone(&grant_req),
            Arc::clone(&opaque_req),
        ];
        let executed = vec![
            ExecutedProductSelection {
                test_group: None,
                static_environment: None,
                target: None,
                request: audit_req,
                selecting_machine: Some(build_span),
                composition: None,
            },
            ExecutedProductSelection {
                test_group: None,
                static_environment: None,
                target: None,
                request: grant_req,
                selecting_machine: Some(build_span),
                composition: None,
            },
            ExecutedProductSelection {
                test_group: None,
                static_environment: None,
                target: None,
                request: opaque_req,
                selecting_machine: Some(build_span),
                composition: None,
            },
        ];
        let native_bindings = vec![ExecutedNativeBinding {
            request: native_req,
            target: ProductTarget::LinuxX86_64,
            locator: NativeBindingLocator::Syscall { number: 1 },
            selecting_machine: build_span,
        }];
        let exclusions = vec![ExecutedEnumExclusion {
            request: EnumExclusionRequest {
                source_span: build_span,
                vocabulary: ExclusionVocabulary::CrashCause,
            },
            code: 0,
            selecting_machine: build_span,
        }];

        let inputs = ProductPolicyInputs {
            declared: &declared,
            executed: &executed,
            native_bindings: &native_bindings,
            exclusions: &exclusions,
            ..ProductPolicyInputs::default()
        };
        let activation = SymbolId::new(1).expect("non-zero symbol id");
        let admitted = admit_product_policy_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &sources,
            Some(activation),
            None,
            &inputs,
        )
        .expect("product policy should admit cleanly from side-tables");

        assert_eq!(admitted.declarations.service_audits.len(), 1);
        assert_eq!(admitted.grants.len(), 1);
        assert_eq!(admitted.representations.len(), 1);
        assert_eq!(admitted.native_bindings.len(), 1);
        assert_eq!(admitted.native_bindings[0].requirement_name, "now");
        assert_eq!(admitted.exclusions.len(), 1);
        assert_eq!(
            admitted.exclusions[0].kind,
            crate::compile_product::SideTableBehaviorExclusionKind::CrashCause(CrashCause::Trap)
        );

        let missing_activation = admit_product_policy_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &sources,
            None,
            None,
            &inputs,
        )
        .unwrap_err();
        assert_eq!(
            missing_activation[0].refusal_kind,
            Some(DriverRefusalKind::BuildRequestActivationMissing.into())
        );
    }
}

/// Side-table counterpart of [`capture_package_native_bindings`]: validates
/// native binding formation operands and delegates directly to
/// `capture_package_intents_from_side_tables` with zero `TypedTrees` dependency.
#[allow(dead_code)]
pub(crate) fn capture_package_native_bindings_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    package: semantic_vocabulary::PackageKeyIdentity,
    formations: &[crate::declaration_selection::NativeBindingFormation],
    executed: &[ExecutedNativeBinding],
) -> Result<
    (
        Vec<crate::compile_product::bindings::native_binding_declarations::SideTableCapturedNativeDeclaration>,
        Vec<SideTableNativeBindingSelection>,
    ),
    Vec<Diagnostic>,
>{
    if formations.is_empty() && executed.is_empty() {
        return Ok((Vec::new(), Vec::new()));
    }
    for formation in formations {
        if formation.request.operands.len() != 1 {
            return Err(vec![
                Diagnostic::error("native formation lost its exact requirement operand")
                    .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
                    .with_source_span(formation.request.source_span),
            ]);
        }
    }
    crate::compile_product::bindings::native_binding_declarations::capture_package_intents_from_side_tables(
        syntax,
        dense_index,
        resolved,
        sources,
        package,
        formations,
        executed,
    )
}

#[cfg(test)]
mod side_table_product_policy_tests {
    use super::*;
    use crate::declaration_selection::{
        BuildOperation, NativeBindingFormation, ProductDeclarationRequest,
    };
    use semantic_vocabulary::PackageKeyIdentity;
    use source_text::{SourceSpan, Span};
    use std::path::Path;
    use std::sync::Arc;

    #[test]
    fn side_table_capture_package_native_bindings_validates_and_fails_closed() {
        let mut files = crate::source_inputs::SourceMap::default();
        let pkg = PackageKeyIdentity::from_digest([0x55; 32]).unwrap();
        let src = "public boundary trait Clock { machine now() -> u64 reaches Clock; }
public machine main() -> u64 { 0u64 }";
        let sid = files
            .add_checked_instance(
                Path::new("pkg/main.omg").to_path_buf(),
                src,
                "pkg".into(),
                Some(pkg),
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        let parsed =
            crate::ParsedStageSources::parse(Arc::new(files.clone()), vec![sid], vec![]).unwrap();
        let syntax = Arc::unwrap_or_clone(parsed.syntax.trees);
        let mut req = syntax_trees_to_symbol_resolved_trees::ResolutionRequest::new(syntax);
        req.sources = Some(Arc::new(files.clone()));
        let resolved = syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(req);
        assert!(resolved.is_ok());

        // Positive: empty formations + executed bindings succeeds cleanly.
        let (decls, intents) = capture_package_native_bindings_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &files,
            pkg,
            &[],
            &[],
        )
        .expect("empty native bindings capture succeeds");
        assert!(decls.is_empty() && intents.is_empty());

        // Negative twin (fail closed): formation missing its exact requirement operand is refused.
        let occ = SourceSpan::new(sid, Span::new(0, 6));
        let malformed_formation = NativeBindingFormation {
            author: occ,
            request: Arc::new(ProductDeclarationRequest {
                operation: BuildOperation::NativeBinding,
                operands: Vec::new().into_boxed_slice(),
                source_span: occ,
            }),
            author_package: Some(pkg),
            root_scope: true,
            declaration_path: "Clock::now".to_owned(),
            callable_identity: "Clock::now".to_owned(),
            source_occurrence_digest: [0u8; 32],
            resolution_stratum: source_admission::SourceResolutionStratum::Base,
        };
        let err = capture_package_native_bindings_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &files,
            pkg,
            &[malformed_formation],
            &[],
        )
        .expect_err("formation with missing operand must be refused");
        assert!(err[0].message.contains("exact requirement operand"));
    }
}
