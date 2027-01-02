// Support collector that resolves Build boundary-acceptance root grants to visible providers, boundary requirements, or accepted machines.

use super::authored_requests::{SideTableAuthoredRequests, has_operation, refusal};
use crate::declaration_selection::{
    BuildOperation, ExecutedProductSelection, ProductDeclarationRequest,
};
use diagnostics::{Diagnostic, DriverRefusalKind};
use std::sync::Arc;
use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
use syntax_trees::item::Item;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};

/// Root grant subject keyed by Stage 02 [`SymbolId`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SideTableRootGrantSubject {
    Provider { symbol: SymbolId, path: Box<str> }, // Named conformance alias in Product scope.
    BoundaryRequirement { symbol: SymbolId, path: Box<str> }, // Non-bodyless machine or `BoundaryTrait::method` requirement.
    AcceptedMachine { symbol: SymbolId, path: Box<str> }, // Bodyless `boundary machine` declaration.
}

/// Authored root grant keyed by Stage 02 [`SymbolId`]s.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableAuthoredRootGrant {
    pub subject: SideTableRootGrantSubject,
    pub declaration_span: source_text::SourceSpan,
    pub declaration_path: Box<str>,
    pub application: Option<Box<str>>,
    pub selecting_machine: SymbolId, // Authenticated Build-scope machine that issued the grant.
    pub source_span: source_text::SourceSpan, // Original Build grant call span.
}

struct RootGrantIndex {
    machines_and_conformances: super::RootNameIndex,
    boundary_traits: super::RootNameIndex,
}

impl RootGrantIndex {
    fn new(syntax: &SyntaxTrees, sources: &crate::source_inputs::SourceMap) -> Self {
        let mut machines_and_conformances = super::RootNameIndex::new();
        let mut boundary_traits = super::RootNameIndex::new();
        let is_selected_product = |span: source_text::SourceSpan| {
            sources.source_is_selected(span.source_id)
                && sources.get(span.source_id).is_some_and(|file| {
                    file.dependency_scope == source_provenance::DependencyScope::Product
                })
        };
        for &handle in syntax.root_item_handles() {
            match syntax.root_item(handle) {
                Item::Machine(machine) => {
                    if is_selected_product(machine.name.source_span()) {
                        machines_and_conformances.insert(machine.name.as_str(syntax), handle);
                    }
                }
                Item::Trait(definition) if definition.is_boundary => {
                    if is_selected_product(definition.name.source_span()) {
                        boundary_traits.insert(definition.name.as_str(syntax), handle);
                    }
                }
                Item::Conformance(conformance) => {
                    if let Some(alias) = conformance.alias.as_ref()
                        && is_selected_product(alias.source_span())
                    {
                        machines_and_conformances.insert(alias.as_str(syntax), handle);
                    }
                }
                Item::Const(_)
                | Item::Data(_)
                | Item::Domain(_)
                | Item::Measure(_)
                | Item::Package(_)
                | Item::Trait(_)
                | Item::TypeAlias(_)
                | Item::Use(_) => {}
            }
        }
        Self {
            machines_and_conformances,
            boundary_traits,
        }
    }
}

fn resolve_root_grant_in_syntax(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    index: &RootGrantIndex,
    row: &super::authored_requests::SideTableDeclaredRequest<'_>,
) -> Result<SideTableAuthoredRootGrant, Vec<Diagnostic>> {
    let request = row.request;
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
    let path = operand.path.as_ref();
    let scope = super::SideTableProductScope::new(sources, resolved, operand.source_span, path);
    let direct_matches = index
        .machines_and_conformances
        .iter_named(scope.leaf_name())
        .filter_map(|handle| {
            let symbol = resolved.item_symbol(dense_index, handle)?;
            match syntax.root_item(handle) {
                Item::Machine(machine) => {
                    let name = machine.name.as_str(syntax);
                    let span = machine.name.source_span();
                    if !scope.contains(sources, name, span, machine.is_public) {
                        return None;
                    }
                    let subject = if machine.bodyless && machine.boundary {
                        SideTableRootGrantSubject::AcceptedMachine {
                            symbol,
                            path: Box::from(path),
                        }
                    } else {
                        SideTableRootGrantSubject::BoundaryRequirement {
                            symbol,
                            path: Box::from(path),
                        }
                    };
                    Some((handle, subject, &machine.name, None))
                }
                Item::Conformance(conformance) => {
                    let alias = conformance.alias.as_ref()?;
                    let name = alias.as_str(syntax);
                    let span = alias.source_span();
                    if !scope.contains(sources, name, span, conformance.is_public) {
                        return None;
                    }
                    Some((
                        handle,
                        SideTableRootGrantSubject::Provider {
                            symbol,
                            path: Box::from(path),
                        },
                        alias,
                        None,
                    ))
                }
                Item::Const(_)
                | Item::Data(_)
                | Item::Domain(_)
                | Item::Measure(_)
                | Item::Package(_)
                | Item::Trait(_)
                | Item::TypeAlias(_)
                | Item::Use(_) => None,
            }
        });
    let owner_member = semantic_vocabulary::SourceLocator::qualified_member(path).map(
        |(owner_path, method_name)| {
            let owner_scope = super::SideTableProductScope::new(
                sources,
                resolved,
                operand.source_span,
                owner_path,
            );
            (owner_scope, method_name)
        },
    );
    let trait_matches = owner_member.iter().flat_map(|(owner_scope, method_name)| {
        index
            .boundary_traits
            .iter_named(owner_scope.leaf_name())
            .filter_map(move |handle| {
                let symbol = resolved.item_symbol(dense_index, handle)?;
                let Item::Trait(definition) = syntax.root_item(handle) else {
                    return None;
                };
                let name = definition.name.as_str(syntax);
                let span = definition.name.source_span();
                if !owner_scope.contains(sources, name, span, definition.is_public) {
                    return None;
                }
                let has_method = syntax
                    .tables
                    .items
                    .state_signatures(definition.machines)
                    .iter()
                    .map(|&sig_handle| syntax.tables.items.state_signature(sig_handle))
                    .any(|signature| signature.name.as_str(syntax) == *method_name);
                has_method.then(|| {
                    (
                        handle,
                        SideTableRootGrantSubject::BoundaryRequirement {
                            symbol,
                            path: Box::from(path),
                        },
                        &definition.name,
                        Some(*method_name),
                    )
                })
            })
    });
    let assumption_matches =
        resolved
            .mathematical_definitions
            .iter()
            .filter_map(|&(symbol, math_handle)| {
                let definition = syntax.root_mathematical_definition(math_handle);
                if !matches!(
                    definition.body,
                    syntax_trees::item::MathematicalDefinitionBody::Assumption
                ) {
                    return None;
                }
                let name = definition.name.as_str(syntax);
                if name != scope.leaf_name() {
                    return None;
                }
                let span = definition.name.source_span();
                let is_selected_product = sources.source_is_selected(span.source_id)
                    && sources.get(span.source_id).is_some_and(|file| {
                        file.dependency_scope == source_provenance::DependencyScope::Product
                    });
                if !is_selected_product
                    || !scope.contains(sources, name, span, definition.is_public)
                {
                    return None;
                }
                Some((
                    None,
                    SideTableRootGrantSubject::AcceptedMachine {
                        symbol,
                        path: Box::from(path),
                    },
                    &definition.name,
                    None,
                ))
            });
    let mut matches = direct_matches
        .map(|(handle, subject, decl, member)| (Some(handle), subject, decl, member))
        .chain(
            trait_matches
                .map(|(handle, subject, decl, member)| (Some(handle), subject, decl, member)),
        )
        .chain(assumption_matches);
    match (matches.next(), matches.next()) {
        (Some((handle, subject, declaration, member)), None) => {
            use crate::compile_product::package_selections::canonicalize_applied_provider_operand_with_graph;
            let name = declaration.as_str(syntax);
            let application = match (&operand.application, handle) {
                (Some(graph), Some(item_handle)) => {
                    let (_, identity) = canonicalize_applied_provider_operand_with_graph(
                        syntax,
                        dense_index,
                        resolved,
                        sources,
                        source_provenance::DependencyScope::Product,
                        item_handle,
                        name,
                        path,
                        operand.source_span.source_id,
                        graph,
                    )?;
                    Some(identity.into_boxed_str())
                }
                (Some(_), None) => {
                    return Err(refusal(
                        request,
                        DriverRefusalKind::BuildRequestOperandInvalid,
                        format!(
                            "root grant `{}` on a mathematical assumption does not accept a provider type application",
                            operand.path
                        ),
                    ));
                }
                (None, _) => None,
            };
            Ok(SideTableAuthoredRootGrant {
                subject,
                declaration_span: declaration.source_span(),
                declaration_path: match member {
                    Some(member) => format!("{name}::{member}").into_boxed_str(),
                    None => Box::from(name),
                },
                application,
                selecting_machine: row.author,
                source_span: request.source_span,
            })
        }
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

/// Validates authored root grants and retains executed ones over frozen
/// `SyntaxTrees`, `ResolvedSideTable`, and `SourceMap`.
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
    let index = RootGrantIndex::new(syntax, sources);
    // Validate every authored `BoundaryAcceptance` row up front so unexecuted
    // Build branches still fail closed on invisible or ambiguous grant subjects.
    let mut admitted = authored
        .rows()
        .iter()
        .map(|row| {
            resolve_root_grant_in_syntax(syntax, dense_index, resolved, sources, &index, row)
                .map(Some)
        })
        .collect::<Result<Vec<_>, _>>()?;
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
        if let Some(grant) = admitted[authored.executed_index(event)?].take() {
            grants.push(grant);
        }
    }
    Ok(grants)
}

#[cfg(test)]
mod side_table_root_grants_tests {
    use super::*;
    use crate::declaration_selection::{ProductDeclarationOperand, ProductDeclarationRequest};
    use semantic_vocabulary::PackageKeyIdentity;
    use source_text::{SourceSpan, Span};
    use std::path::Path;

    #[test]
    fn collect_product_root_grants_from_side_tables_validates_and_refuses_private_cross_package() {
        let mut files = crate::source_inputs::SourceMap::default();
        let pkg_a = PackageKeyIdentity::from_digest([0x91; 32]).unwrap();
        let pkg_b = PackageKeyIdentity::from_digest([0x92; 32]).unwrap();
        let build_id = files
            .add_checked_instance(
                Path::new("pkg_a/build.omg").to_path_buf(),
                "public machine build_entry() { local(); remote(); } machine local() {} machine remote() {}",
                "pkg_a".into(),
                Some(pkg_a),
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Build,
            )
            .source_id;
        let prod_a = files
            .add_checked_instance(
                Path::new("pkg_a/main.omg").to_path_buf(),
                "boundary trait LocalClock { machine now() -> u64 reaches LocalClock; }",
                "pkg_a".into(),
                Some(pkg_a),
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        let prod_b = files
            .add_checked_instance(
                Path::new("pkg_b/lib.omg").to_path_buf(),
                "public boundary trait PublicClock { machine now() -> u64 reaches PublicClock; }
boundary trait HiddenClock { machine now() -> u64 reaches HiddenClock; }",
                "pkg_b".into(),
                Some(pkg_b),
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;

        let parsed = crate::ParsedStageSources::parse(
            Arc::new(files.clone()),
            vec![build_id, prod_a, prod_b],
            vec![],
        )
        .unwrap();
        let syntax = parsed.syntax.into_trees();
        let mut req = syntax_trees_to_symbol_resolved_trees::ResolutionRequest::new(syntax);
        req.sources = Some(Arc::new(files.clone()));
        let resolved = syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(req);
        assert!(resolved.is_ok());

        let occ_local = SourceSpan::new(build_id, Span::new(31, 38));
        let occ_pub = SourceSpan::new(build_id, Span::new(40, 48));
        let activation = SymbolId::new(1).unwrap();
        let make_req = |path: &str, occ: SourceSpan| {
            Arc::new(ProductDeclarationRequest {
                operation: BuildOperation::BoundaryAcceptance,
                operands: vec![ProductDeclarationOperand {
                    path: Box::from(path),
                    source_span: occ,
                    application: None,
                }]
                .into(),
                source_span: occ,
            })
        };

        // Positive: same-package private + cross-package public boundary requirements succeed.
        let req_local = make_req("LocalClock::now", occ_local);
        let req_pub = make_req("PublicClock::now", occ_pub);
        let grants = collect_product_root_grants_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &files,
            Some(activation),
            &[req_local.clone(), req_pub.clone()],
            &[
                ExecutedProductSelection {
                    request: req_local,
                    test_group: None,
                    static_environment: None,
                    target: None,
                    selecting_machine: None,
                    composition: None,
                },
                ExecutedProductSelection {
                    request: req_pub,
                    test_group: None,
                    static_environment: None,
                    target: None,
                    selecting_machine: None,
                    composition: None,
                },
            ],
        )
        .expect("visible root grants succeed");
        assert_eq!(grants.len(), 2);
        assert_eq!(grants[0].declaration_path.as_ref(), "LocalClock::now");
        assert_eq!(grants[0].declaration_span.source_id, prod_a);
        assert_eq!(grants[1].declaration_path.as_ref(), "PublicClock::now");
        assert_eq!(grants[1].declaration_span.source_id, prod_b);

        // Negative twin: private cross-package boundary requirement refused fail-closed.
        let req_hidden = make_req("HiddenClock::now", occ_local);
        let error = collect_product_root_grants_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &files,
            Some(activation),
            std::slice::from_ref(&req_hidden),
            &[ExecutedProductSelection {
                request: Arc::clone(&req_hidden),
                test_group: None,
                static_environment: None,
                target: None,
                selecting_machine: None,
                composition: None,
            }],
        )
        .expect_err("private cross-package root grant must be refused");
        assert!(
            error[0]
                .message
                .contains("unique visible provider or allowed machine")
        );
    }
}
