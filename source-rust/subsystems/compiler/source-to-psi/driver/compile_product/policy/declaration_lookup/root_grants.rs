//! Build acceptance records intent for one exact subject. Selected-plan and
//! package trust settlement decide whether that subject can be admitted.

use super::authored_requests::{
    AuthoredRequests, SideTableAuthoredRequests, has_operation, refusal,
};
use crate::declaration_selection::product_operands::ProductStaticEnvironment;
use crate::declaration_selection::{
    BuildOperation, ExecutedProductSelection, ProductDeclarationRequest, ProductOperandRole,
};
use crate::source_state::TypedTrees;
use crate::source_state::product_operand::ProductDeclarationLookup;
use diagnostics::{Diagnostic, DriverRefusalKind};
use std::sync::Arc;
use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
use symbols::SymbolHandle;
use symbols::root_grants::{AuthoredRootGrant, RootGrantSubject};
use syntax_trees::item::Item;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};

/// Side-table counterpart of [`RootGrantSubject`] keyed by Stage 02 [`SymbolId`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SideTableRootGrantSubject {
    Provider { symbol: SymbolId, path: String },
    BoundaryRequirement { symbol: SymbolId, path: String },
    AcceptedMachine { symbol: SymbolId, path: String },
}

/// Side-table counterpart of [`AuthoredRootGrant`] keyed by Stage 02 [`SymbolId`]s.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableAuthoredRootGrant {
    pub subject: SideTableRootGrantSubject,
    pub selecting_machine: SymbolId,
    pub source_span: source_text::SourceSpan,
}

fn resolve_root_grant_subject_in_syntax(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    request: &ProductDeclarationRequest,
) -> Result<SideTableRootGrantSubject, Vec<Diagnostic>> {
    request.validate_shape().map_err(|reason| {
        refusal(
            request,
            DriverRefusalKind::BuildRequestOperandInvalid,
            reason,
        )
    })?;
    let [operand] = request.operands.as_ref() else {
        return Err(refusal(
            request,
            DriverRefusalKind::BuildRequestOperandInvalid,
            "root grant needs one exact subject",
        ));
    };
    let path = operand.path.as_str();
    let tail_name = path.rsplit("::").next().unwrap_or(path);
    let mut matches = syntax
        .root_item_handles()
        .iter()
        .copied()
        .filter_map(|handle| {
            let symbol = resolved.item_symbol(dense_index, handle)?;
            match syntax.root_item(handle) {
                Item::Machine(machine) if machine.name.as_str(syntax) == tail_name => {
                    let span = machine.name.source_span();
                    let file = sources.get(span.source_id)?;
                    if !sources.source_is_selected(span.source_id)
                        || file.dependency_scope != source_provenance::DependencyScope::Product
                    {
                        return None;
                    }
                    let subject = if machine.bodyless && machine.boundary {
                        SideTableRootGrantSubject::AcceptedMachine {
                            symbol,
                            path: path.to_owned(),
                        }
                    } else {
                        SideTableRootGrantSubject::BoundaryRequirement {
                            symbol,
                            path: path.to_owned(),
                        }
                    };
                    Some(subject)
                }
                Item::Trait(definition) if definition.is_boundary => {
                    let (owner_path, method_name) = path.rsplit_once("::")?;
                    let owner_name = owner_path.rsplit("::").next().unwrap_or(owner_path);
                    if definition.name.as_str(syntax) != owner_name {
                        return None;
                    }
                    let span = definition.name.source_span();
                    let file = sources.get(span.source_id)?;
                    if !sources.source_is_selected(span.source_id)
                        || file.dependency_scope != source_provenance::DependencyScope::Product
                    {
                        return None;
                    }
                    let has_method = syntax
                        .tables
                        .items
                        .state_signatures(definition.machines)
                        .iter()
                        .map(|&sig_handle| syntax.tables.items.state_signature(sig_handle))
                        .any(|signature| signature.name.as_str(syntax) == method_name);
                    has_method.then_some(SideTableRootGrantSubject::BoundaryRequirement {
                        symbol,
                        path: path.to_owned(),
                    })
                }
                Item::Conformance(conformance) => {
                    let alias = conformance.alias.as_ref()?;
                    if alias.as_str(syntax) != tail_name {
                        return None;
                    }
                    let span = alias.source_span();
                    let file = sources.get(span.source_id)?;
                    if !sources.source_is_selected(span.source_id)
                        || file.dependency_scope != source_provenance::DependencyScope::Product
                    {
                        return None;
                    }
                    Some(SideTableRootGrantSubject::Provider {
                        symbol,
                        path: path.to_owned(),
                    })
                }
                _ => None,
            }
        });
    match (matches.next(), matches.next()) {
        (Some(subject), None) => Ok(subject),
        _ => Err(refusal(
            request,
            DriverRefusalKind::BuildRequestOperandInvalid,
            format!(
                "root grant `{}` must name a unique visible provider or allowed machine declaration",
                operand.path
            ),
        )),
    }
}

/// Side-table counterpart of [`collect_product_root_grants`]: validates authored
/// root grants and retains executed ones directly over frozen `SyntaxTrees` +
/// `ResolvedSideTable` + `SourceMap`, with zero `TypedTrees` dependency.
pub fn collect_product_root_grants_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    activation: Option<SymbolId>,
    declared: &[Arc<ProductDeclarationRequest>],
    executed: &[ExecutedProductSelection],
) -> Result<Vec<SideTableAuthoredRootGrant>, Vec<Diagnostic>> {
    if !has_operation(declared, executed, BuildOperation::BoundaryAcceptance) {
        return Ok(Vec::new());
    }
    let authored = SideTableAuthoredRequests::new_from_side_tables(
        syntax,
        dense_index,
        resolved,
        sources,
        declared,
        BuildOperation::BoundaryAcceptance,
    )?;
    for row in authored.rows() {
        resolve_root_grant_subject_in_syntax(syntax, dense_index, resolved, sources, row.request)?;
    }
    let mut grants = Vec::new();
    for event in executed
        .iter()
        .filter(|event| event.request.operation == BuildOperation::BoundaryAcceptance)
    {
        if activation.is_none() {
            return Err(refusal(
                &event.request,
                DriverRefusalKind::BuildRequestActivationMissing,
                "root grant has no authoritative Build activation",
            ));
        }
        let row = authored.lookup_executed(event)?;
        let subject = resolve_root_grant_subject_in_syntax(
            syntax,
            dense_index,
            resolved,
            sources,
            row.request,
        )?;
        let grant = SideTableAuthoredRootGrant {
            subject,
            selecting_machine: row.author,
            source_span: row.request.source_span,
        };
        if !grants.contains(&grant) {
            grants.push(grant);
        }
    }
    Ok(grants)
}

#[derive(Clone)]
struct FormedSubject {
    selector: String,
    subject: RootGrantSubject,
    package: Option<semantic_vocabulary::PackageKeyIdentity>,
    declaration: SymbolHandle,
}

fn subject(
    typed: &TypedTrees,
    declarations: &ProductDeclarationLookup<'_>,
    request: &ProductDeclarationRequest,
    author: SymbolHandle,
    environment: Option<&ProductStaticEnvironment>,
) -> Result<Option<FormedSubject>, Vec<Diagnostic>> {
    request.validate_shape().map_err(|reason| {
        refusal(
            request,
            DriverRefusalKind::BuildRequestOperandInvalid,
            reason,
        )
    })?;
    let [operand] = request.operands.as_ref() else {
        return Err(refusal(
            request,
            DriverRefusalKind::BuildRequestOperandInvalid,
            "root grant needs one exact subject",
        ));
    };
    let role = ProductOperandRole::RootGrantSubject;
    let declaration = declarations
        .resolve(&operand.path, operand.source_span, role)
        .ok_or_else(|| {
            refusal(
                request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                format!(
                    "root grant `{}` must name a visible provider or allowed machine declaration",
                    operand.path
                ),
            )
        })?;
    let (selected, application) = if operand.application.is_some() {
        let Some(handle) = typed.prepared_product_operand(operand, environment, author, role)
        else {
            return if environment.is_none() {
                Ok(None)
            } else {
                Err(refusal(
                    request,
                    DriverRefusalKind::BuildRequestOperandInvalid,
                    "executed root grant lost its complete subject application",
                ))
            };
        };
        let prepared = typed.product_operand_applications.get(handle);
        if prepared.argument.symbol != declaration {
            return Err(refusal(
                request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                "root grant application belongs to another declaration",
            ));
        }
        let identity = typed
            .product_operand_application_identity(handle)
            .map_err(|reason| {
                refusal(
                    request,
                    DriverRefusalKind::BuildRequestOperandInvalid,
                    reason,
                )
            })?;
        (prepared.declaration, identity)
    } else {
        (declaration, None)
    };
    let identity = typed
        .normalized_hermetic_symbol_identity(selected)
        .map_err(|reason| {
            refusal(
                request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                reason,
            )
        })?;
    let subject = if let Some(provider) = typed.conformance_by_symbol(declaration) {
        if application.is_none()
            && (!provider.type_parameters.is_empty() || !provider.lifetime_parameters.is_empty())
        {
            return Err(refusal(
                request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                "root grant provider requires its complete static application",
            ));
        }
        RootGrantSubject::Provider {
            declaration: identity,
            application: application.clone(),
        }
    } else if let Some((owner, signature)) = typed.trait_machine_signature(selected) {
        RootGrantSubject::BoundaryRequirement {
            declaration: identity,
            callable: typed.trait_requirement_callable_identity_text(owner, signature),
        }
    } else if let Some(machine) = typed.machine_by_symbol(selected) {
        if machine.supply_mode == source_declarations::MachineSupplyMode::AdmissionClaim {
            RootGrantSubject::AcceptedMachine {
                declaration: identity,
                machine: selected,
            }
        } else {
            RootGrantSubject::BoundaryRequirement {
                declaration: identity,
                callable: typed
                    .machine_callable_identity_text(machine)
                    .ok_or_else(|| {
                        refusal(
                            request,
                            DriverRefusalKind::BuildRequestOperandInvalid,
                            "root grant requirement has no complete callable identity",
                        )
                    })?,
            }
        }
    } else {
        return Err(refusal(
            request,
            DriverRefusalKind::BuildRequestOperandInvalid,
            "root grant lost its exact subject declaration",
        ));
    };
    Ok(Some(FormedSubject {
        selector: application.unwrap_or_else(|| typed.symbols.display_path(declaration, "::")),
        subject,
        package: typed.symbols.symbol_package_identity(declaration),
        declaration,
    }))
}

/// A grant names a provider the Build selects; when every row that selects
/// it is keyed to a target, the grant records those targets, so a target the
/// provider is not selected for neither uses nor refuses it.
pub fn collect_product_root_grants(
    typed: &TypedTrees,
    activation: Option<SymbolHandle>,
    declared: &[Arc<ProductDeclarationRequest>],
    executed: &[ExecutedProductSelection],
    selections: &[crate::compile_product::provider_declarations::ProviderSelection],
) -> Result<Vec<AuthoredRootGrant>, Vec<Diagnostic>> {
    if !has_operation(declared, executed, BuildOperation::BoundaryAcceptance) {
        return Ok(Vec::new());
    }
    let authored = AuthoredRequests::new(typed, declared, BuildOperation::BoundaryAcceptance)?;
    let declarations =
        ProductDeclarationLookup::new(typed, &[ProductOperandRole::RootGrantSubject]);
    let formed = authored
        .rows
        .iter()
        .map(|row| subject(typed, &declarations, row.request, row.author, None))
        .collect::<Result<Vec<_>, _>>()?;
    let mut grants = Vec::new();
    let mut target_names: Vec<&'static str> = Vec::new();
    for event in executed
        .iter()
        .filter(|event| event.request.operation == BuildOperation::BoundaryAcceptance)
    {
        let (index, author, _) = authored.execution(activation, event)?;
        let request = &event.request;
        let selector = if request
            .operands
            .iter()
            .any(|operand| operand.application.is_some())
        {
            subject(
                typed,
                &declarations,
                request,
                author,
                event.static_environment.as_deref(),
            )?
        } else {
            formed[index].clone()
        }
        .ok_or_else(|| {
            refusal(
                request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                "executed root grant has no complete subject application",
            )
        })?;
        target_names.clear();
        if matches!(selector.subject, RootGrantSubject::Provider { .. }) {
            for selection in selections
                .iter()
                .filter(|selection| selection.provider_type.symbol == selector.declaration)
            {
                let Some(target) = selection.target else {
                    target_names.clear();
                    break;
                };
                target_names.push(target.canonical_name());
            }
            target_names.sort_unstable();
            target_names.dedup();
        }
        let selected_targets = target_names.iter().map(|name| (*name).to_owned()).collect();
        grants.push(AuthoredRootGrant {
            selector: selector.selector,
            subject: selector.subject,
            subject_package: selector.package,
            selecting_machine: author,
            source_span: typed.symbols.rejoin_product_occurrence(request.source_span),
            selected_targets,
        });
    }
    Ok(grants)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::product_operand::collect_product_selection_occurrences;
    use crate::source_symbols::SourceScopedTopLevelBinding;
    use source_admission::{SourceOrigin, SourceResolutionStratum};
    use source_provenance::DependencyScope;

    #[test]
    fn a_grant_requires_execution_of_its_original_build_occurrence() {
        let prelude = r#"
public data Build { marker: u64; }
public boundary trait BuildBindingOperations {
    machine prepare(builder: @Build) -> u64 reaches none;
    machine select(activation: u64) reaches none;
}
public machine build_selection_receiver<'a>(builder: @'a mutable Build) -> @'a mutable Build { builder }
"#;
        let build =
            "machine build(builder: @mutable Build) { Build::accept_boundary::<First>(builder); }";
        let product = "public boundary trait Service { machine tick() reaches none; }
                       public First satisfies Service { machine tick() reaches none {} }";
        let package = semantic_vocabulary::PackageKeyIdentity::from_digest([7; 32]).unwrap();
        let mut sources = crate::source_inputs::SourceMap::default();
        let mut syntax = None;
        let mut ids = Vec::new();
        for (path, text, package_root, origin, scope) in [
            (
                "root/build.omg",
                build,
                "root",
                SourceOrigin::User,
                DependencyScope::Build,
            ),
            (
                "<build-prelude>",
                prelude,
                "<build-prelude>",
                SourceOrigin::Toolchain,
                DependencyScope::Build,
            ),
            (
                "<build-prelude>/Build/mod.omg",
                "",
                "<build-prelude>",
                SourceOrigin::Toolchain,
                DependencyScope::Build,
            ),
            (
                "root/main.omg",
                product,
                "root",
                SourceOrigin::User,
                DependencyScope::Product,
            ),
        ] {
            let id = sources
                .add_checked_instance(
                    path.into(),
                    text,
                    package_root.into(),
                    Some(package),
                    origin,
                    SourceResolutionStratum::Base,
                    scope,
                )
                .source_id;
            ids.push(id);
            let tokens = crate::test_support::frontend_fixture::Lexer::new(text)
                .tokenize()
                .unwrap();
            match &mut syntax {
                Some(syntax) => {
                    crate::test_support::frontend_fixture::parse(syntax, id, &tokens).unwrap();
                }
                None => {
                    syntax = Some(
                        crate::test_support::frontend_fixture::parse_syntax_trees_with_id(
                            id, &tokens,
                        )
                        .unwrap(),
                    );
                }
            }
        }
        let resolved = crate::test_support::resolution::test_support::resolve_complete(
            crate::test_support::resolution::ResolutionRequest {
                syntax: syntax.unwrap(),
                sources: Some(Arc::new(sources)),
                retained_base: None,
                top_level_bindings: vec![
                    SourceScopedTopLevelBinding::new(ids[0], ids[1], "Build"),
                    SourceScopedTopLevelBinding::prelude_module(ids[0], ids[2], "Build"),
                ],
            },
        )
        .unwrap();
        let typed = crate::test_support::typing::lower_symbol_resolved_trees(&resolved).unwrap();
        let occurrence = collect_product_selection_occurrences(&typed)
            .into_iter()
            .find(|row| row.request.operation == BuildOperation::BoundaryAcceptance)
            .unwrap();
        let author = typed.symbols.authored_origin(occurrence.machine);
        let declared = [occurrence.request];
        let event = ExecutedProductSelection {
            test_group: None,
            request: Arc::clone(&declared[0]),
            selecting_machine: typed.symbols.symbol_source_span(author),
            target: None,
            composition: None,
            static_environment: None,
        };
        assert!(
            collect_product_root_grants(&typed, None, &declared, &[], &[])
                .unwrap()
                .is_empty()
        );
        let events = [event];
        let grants =
            collect_product_root_grants(&typed, Some(author), &declared, &events, &[]).unwrap();
        assert_eq!(grants.len(), 1);
        assert_eq!(grants[0].selecting_machine, author);
        assert_eq!(grants[0].subject_package, Some(package));
        assert!(matches!(
            &grants[0].subject,
            RootGrantSubject::Provider {
                application: None,
                ..
            }
        ));
        for (activation, requests, expected) in [
            (
                None,
                declared.as_slice(),
                DriverRefusalKind::BuildRequestActivationMissing,
            ),
            (
                Some(author),
                &[][..],
                DriverRefusalKind::BuildRequestOccurrenceMissing,
            ),
        ] {
            let refused = collect_product_root_grants(&typed, activation, requests, &events, &[])
                .unwrap_err();
            assert_eq!(
                refused[0].refusal_kind,
                Some(diagnostics::RefusalKind::Driver(expected)),
                "{refused:?}"
            );
        }
    }
}
