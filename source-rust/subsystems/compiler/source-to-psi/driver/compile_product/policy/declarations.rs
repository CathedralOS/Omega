// Support admission pass for Build `ServiceAudit` and `ServiceDescription` boundary trait declarations over frozen `SyntaxTrees`.

use crate::declaration_selection::BuildOperation;
use crate::declaration_selection::ExecutedProductSelection;
use crate::declaration_selection::ProductDeclarationRequest;
use diagnostics::{Diagnostic, DriverRefusalKind};
use std::sync::Arc;
use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
use syntax_trees::item::Item;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};

/// Product service declarations keyed by Stage 02 [`SymbolId`]s.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct SideTableAdmittedProductDeclarations {
    pub service_audits: Vec<SymbolId>, // Deduplicated Stage 02 symbols of executed `ServiceAudit` boundary traits.
    pub service_descriptions: Vec<(Box<str>, SymbolId)>, // Authored path -> unique Stage 02 symbol for deferred `ServiceDescription`s.
}

/// A source number and a lowered service number are both local to one assembly.
/// Identify the boundary by the admitted source revision and declaration span.
pub(in super::super) fn boundary_key(
    file: &source_admission::SourceFile,
    span: source_text::SourceSpan,
) -> Result<[u8; 32], String> {
    let mut entry = source_admission::source_identity::canonical_source_entry(file)?;
    entry.extend_from_slice(&(span.span.start as u64).to_le_bytes());
    entry.extend_from_slice(&(span.span.end as u64).to_le_bytes());
    Ok(source_provenance::source_content_digest(&entry))
}

pub(in super::super) fn find_unique_boundary_trait_in_syntax<'syntax>(
    syntax: &'syntax SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    occurrence: source_text::SourceSpan,
    path: &str,
) -> Option<(SymbolId, &'syntax syntax_trees::item::TraitDefinition)> {
    let scope =
        super::declaration_lookup::SideTableProductScope::new(sources, resolved, occurrence, path);
    let mut matches = syntax
        .root_item_handles()
        .iter()
        .copied()
        .filter_map(|handle| {
            let Item::Trait(definition) = syntax.root_item(handle) else {
                return None;
            };
            if !definition.is_boundary {
                return None;
            }
            let name = definition.name.as_str(syntax);
            let span = definition.name.source_span();
            let file = sources.get(span.source_id)?;
            if !sources.source_is_selected(span.source_id)
                || file.dependency_scope != source_provenance::DependencyScope::Product
                || !scope.contains(sources, name, span, definition.is_public)
            {
                return None;
            }
            let symbol = resolved.item_symbol(dense_index, handle)?;
            Some((symbol, definition))
        });
    match (matches.next(), matches.next()) {
        (Some(found), None) => Some(found),
        _ => None,
    }
}

fn find_unique_indexed_boundary_trait<'syntax>(
    syntax: &'syntax SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    index: &super::declaration_lookup::RootNameIndex,
    occurrence: source_text::SourceSpan,
    path: &str,
) -> Option<(SymbolId, &'syntax syntax_trees::item::TraitDefinition)> {
    let scope =
        super::declaration_lookup::SideTableProductScope::new(sources, resolved, occurrence, path);
    let mut matches = index.iter_named(scope.leaf_name()).filter_map(|handle| {
        let Item::Trait(definition) = syntax.root_item(handle) else {
            return None;
        };
        let name = definition.name.as_str(syntax);
        let span = definition.name.source_span();
        if !scope.contains(sources, name, span, definition.is_public) {
            return None;
        }
        let symbol = resolved.item_symbol(dense_index, handle)?;
        Some((symbol, definition))
    });
    match (matches.next(), matches.next()) {
        (Some(found), None) => Some(found),
        _ => None,
    }
}

/// Refuses unsupported wire compatibility requests and admits `ServiceAudit` +
/// `ServiceDescription` declarations over frozen `SyntaxTrees`,
/// `ResolvedSideTable`, and `SourceMap`.
pub fn admit_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    activation: Option<SymbolId>,
    declared: &[Arc<ProductDeclarationRequest>],
    executed: &[ExecutedProductSelection],
) -> Result<SideTableAdmittedProductDeclarations, Vec<Diagnostic>> {
    // @Incomplete: WireCompatibilityRequest has no Product admission route yet;
    // fail closed whenever declared or executed.
    if build_requests_any(
        declared,
        executed,
        &[BuildOperation::WireCompatibilityRequest],
    ) {
        return Err(vec![
            Diagnostic::error("no product route yet: Build product declaration admission")
                .with_refusal_kind(DriverRefusalKind::UnsupportedBuildOperation),
        ]);
    }
    let mut boundary_trait_index: Option<super::declaration_lookup::RootNameIndex> = None;
    let build_index = || {
        let mut index = super::declaration_lookup::RootNameIndex::new();
        for &handle in syntax.root_item_handles() {
            if let Item::Trait(definition) = syntax.root_item(handle)
                && definition.is_boundary
            {
                let span = definition.name.source_span();
                if sources.source_is_selected(span.source_id)
                    && sources.get(span.source_id).is_some_and(|file| {
                        file.dependency_scope == source_provenance::DependencyScope::Product
                    })
                {
                    index.insert(definition.name.as_str(syntax), handle);
                }
            }
        }
        index
    };
    let mut service_audits = Vec::new();
    for event in executed
        .iter()
        .filter(|event| event.request.operation == BuildOperation::ServiceAudit)
    {
        if activation.is_none() {
            return Err(refuse(
                &event.request,
                DriverRefusalKind::BuildRequestActivationMissing,
                "service audit has no authoritative Build activation",
            ));
        }
        event.request.validate_shape().map_err(|reason| {
            refuse(
                &event.request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                reason,
            )
        })?;
        let [operand] = event.request.operands.as_ref() else {
            return Err(refuse(
                &event.request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                "service audit requires one exact boundary trait operand",
            ));
        };
        let index = boundary_trait_index.get_or_insert_with(build_index);
        let Some((symbol, _)) = find_unique_indexed_boundary_trait(
            syntax,
            dense_index,
            resolved,
            sources,
            index,
            operand.source_span,
            &operand.path,
        ) else {
            return Err(refuse(
                &event.request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                format!(
                    "service audit operand `{}` must name one visible boundary trait declaration",
                    operand.path
                ),
            ));
        };
        if !service_audits.contains(&symbol) {
            service_audits.push(symbol);
        }
    }
    let mut service_descriptions: Vec<(Box<str>, SymbolId)> = Vec::new();
    for request in declared
        .iter()
        .filter(|request| request.operation == BuildOperation::ServiceDescription)
    {
        request.validate_shape().map_err(|reason| {
            refuse(
                request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                reason,
            )
        })?;
        let [operand] = request.operands.as_ref() else {
            return Err(refuse(
                request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                "service description requires one exact boundary trait operand",
            ));
        };
        let index = boundary_trait_index.get_or_insert_with(build_index);
        let Some((symbol, _)) = find_unique_indexed_boundary_trait(
            syntax,
            dense_index,
            resolved,
            sources,
            index,
            operand.source_span,
            &operand.path,
        ) else {
            return Err(refuse(
                request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                format!(
                    "service description operand `{}` must name one visible boundary trait declaration",
                    operand.path
                ),
            ));
        };
        if let Some((_, previous)) = service_descriptions
            .iter()
            .find(|(path, _)| path.as_ref() == operand.path.as_str())
        {
            if *previous != symbol {
                return Err(refuse(
                    request,
                    DriverRefusalKind::BuildRequestOperandInvalid,
                    "one deferred service path denotes distinct declarations",
                ));
            }
        } else {
            service_descriptions.push((Box::from(operand.path.as_str()), symbol));
        }
    }
    Ok(SideTableAdmittedProductDeclarations {
        service_audits,
        service_descriptions,
    })
}

fn refuse(
    request: &ProductDeclarationRequest,
    kind: DriverRefusalKind,
    reason: impl Into<String>,
) -> Vec<Diagnostic> {
    vec![
        Diagnostic::error(reason)
            .with_refusal_kind(kind)
            .with_source_span(request.source_span),
    ]
}

fn build_requests_any(
    declared: &[std::sync::Arc<ProductDeclarationRequest>],
    executed: &[ExecutedProductSelection],
    operations: &[BuildOperation],
) -> bool {
    declared
        .iter()
        .any(|request| operations.contains(&request.operation))
        || executed
            .iter()
            .any(|event| operations.contains(&event.request.operation))
}

#[cfg(test)]
mod side_table_declarations_tests {
    use super::*;
    use crate::declaration_selection::{ProductDeclarationOperand, ProductDeclarationRequest};
    use semantic_vocabulary::PackageKeyIdentity;
    use source_text::{SourceSpan, Span};
    use std::path::Path;

    #[test]
    fn admit_from_side_tables_audits_visible_boundary_and_refuses_private_cross_package_or_wire() {
        let mut files = crate::source_inputs::SourceMap::default();
        let pkg_a = PackageKeyIdentity::from_digest([0x61; 32]).unwrap();
        let pkg_b = PackageKeyIdentity::from_digest([0x62; 32]).unwrap();
        let build_id = files
            .add_checked_instance(
                Path::new("pkg_a/build.omg").to_path_buf(),
                "public machine build_entry() -> u32 { 0u32 }",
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
        let syntax = Arc::unwrap_or_clone(parsed.syntax.trees);
        let mut req = syntax_trees_to_symbol_resolved_trees::ResolutionRequest::new(syntax);
        req.sources = Some(Arc::new(files.clone()));
        let resolved = syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(req);
        assert!(resolved.is_ok());

        let occ = SourceSpan::new(build_id, Span::new(0, 6));
        let activation = SymbolId::new(1).unwrap();
        let make_audit = |path: &str| {
            let request = Arc::new(ProductDeclarationRequest {
                operation: BuildOperation::ServiceAudit,
                operands: vec![ProductDeclarationOperand {
                    path: path.to_owned(),
                    source_span: occ,
                    application: None,
                }]
                .into_boxed_slice(),
                source_span: occ,
            });
            ExecutedProductSelection {
                request,
                test_group: None,
                static_environment: None,
                target: None,
                selecting_machine: None,
                composition: None,
            }
        };

        // Positive: same-package private boundary trait + cross-package public boundary trait pass.
        let admitted = admit_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &files,
            Some(activation),
            &[],
            &[make_audit("LocalClock"), make_audit("PublicClock")],
        )
        .expect("visible service audits succeed");
        assert_eq!(admitted.service_audits.len(), 2);

        // Negative twin 1: private cross-package boundary trait refused fail-closed.
        let hidden_err = admit_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &files,
            Some(activation),
            &[],
            &[make_audit("HiddenClock")],
        )
        .expect_err("private cross-package boundary trait must be refused");
        assert!(hidden_err[0].message.contains("visible boundary trait"));

        // Negative twin 2: missing Build activation refused fail-closed.
        let no_act_err = admit_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &files,
            None,
            &[],
            &[make_audit("LocalClock")],
        )
        .expect_err("missing activation must be refused");
        assert!(
            no_act_err[0]
                .message
                .contains("authoritative Build activation")
        );
    }
}
