//! Bind Build's authored and executed requests against a Product's typed declarations.
use super::super::ProductPolicyInputs;
use super::super::providers::provider_requests;
use crate::compile_product::declarations::AdmittedProductDeclarations;
use crate::compile_product::native_binding_declarations::NativeBindingSelection;
use crate::compile_product::provider_declarations::ProviderSelection;
use crate::declaration_selection::CapturedNativeIntent;
use crate::declaration_selection::ExecutedNativeBinding;
use crate::source_state::opaque_representations::OpaqueRepresentationSelection;
use build_model::behavior_exclusions::AuthoredBehaviorExclusion;
use diagnostics::{Diagnostic, DriverRefusalKind};
use retained_product_selections::CapturedNativeDeclaration;
use symbols::SymbolHandle;
use symbols::root_grants::AuthoredRootGrant;
use typed_trees::TypedTrees;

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
