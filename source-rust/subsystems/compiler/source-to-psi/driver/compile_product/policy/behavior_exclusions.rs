// Support admission pass that authenticates Build-selected service and enum behavior exclusions against their authors and retains only executed choices.
use super::declaration_lookup::authored_requests::{
    SideTableAuthoredRequests, has_operation, refusal, resolve_build_author_in_syntax,
};
use crate::declaration_selection::{
    BuildOperation, ExclusionVocabulary, ExecutedEnumExclusion, ExecutedProductSelection,
    ProductDeclarationRequest,
};
use diagnostics::{Diagnostic, DriverRefusalKind};
use semantic_vocabulary::{CrashCause, TerminalAuthorityClass};
use source_provenance::DependencyScope;
use std::sync::Arc;
use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
use syntax_trees::item::Item;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};
/// Kind of an authored service or enum behavior exclusion.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SideTableBehaviorExclusionKind {
    CrashCause(CrashCause), // Evaluated `CrashCause` enum discriminant.
    PhysicalAuthorityClass(TerminalAuthorityClass), // Evaluated `PhysicalAuthorityClass` discriminant.
    Service {
        symbol: SymbolId, // Stage 02 symbol of the excluded non-generic boundary trait.
        display_name: Box<str>, // Declared trait name for diagnostics.
    },
}

/// Authored behavior exclusion keyed by Stage 02 [`SymbolId`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableAuthoredBehaviorExclusion {
    pub kind: SideTableBehaviorExclusionKind,
    pub selecting_machine: SymbolId, // Authoritative Build-scope machine that selected this exclusion.
    pub source_span: source_text::SourceSpan, // Original Build call span for diagnostics.
}

fn resolve_excluded_service_in_syntax(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    boundary_traits: &super::declaration_lookup::RootNameIndex,
    request: &ProductDeclarationRequest,
) -> Result<(SymbolId, Box<str>), Vec<Diagnostic>> {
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
            "service exclusion requires one exact boundary trait operand",
        ));
    };
    let scope = super::declaration_lookup::SideTableProductScope::new(
        sources,
        resolved,
        operand.source_span,
        &operand.path,
    );
    let mut matches = boundary_traits
        .iter_named(scope.leaf_name())
        .filter_map(|handle| {
            let Item::Trait(definition) = syntax.root_item(handle) else {
                return None;
            };
            let name = definition.name.as_str(syntax);
            let span = definition.name.source_span();
            if !scope.contains(sources, name, span, definition.is_public) {
                return None;
            }
            let symbol = resolved.item_symbol(dense_index, handle)?;
            Some((symbol, Box::from(name)))
        });
    match (matches.next(), matches.next()) {
        (Some(found), None) => Ok(found),
        _ => Err(refusal(
            request,
            DriverRefusalKind::BuildRequestOperandInvalid,
            format!(
                "service exclusion operand `{}` must name one visible boundary trait declaration",
                operand.path
            ),
        )),
    }
}

fn evaluated_case_from_vocabulary(
    vocabulary: ExclusionVocabulary,
    code: u64,
) -> Result<SideTableBehaviorExclusionKind, &'static str> {
    let index = usize::try_from(code).map_err(|_| "behavior exclusion case is out of range")?;
    let name = vocabulary
        .cases()
        .get(index)
        .ok_or("behavior exclusion case is out of range")?;
    match vocabulary {
        ExclusionVocabulary::CrashCause => {
            let cause = match *name {
                "Trap" => CrashCause::Trap,
                "Abort" => CrashCause::Abort,
                _ => return Err("unsupported Build crash cause"),
            };
            Ok(SideTableBehaviorExclusionKind::CrashCause(cause))
        }
        ExclusionVocabulary::PhysicalAuthorityClass => {
            let class = TerminalAuthorityClass::ALL
                .get(index)
                .copied()
                .ok_or("unsupported physical authority class")?;
            Ok(SideTableBehaviorExclusionKind::PhysicalAuthorityClass(
                class,
            ))
        }
    }
}

/// Validates and retains service and enum behavior exclusions over frozen
/// `SyntaxTrees`, `ResolvedSideTable`, and `SourceMap`.
pub fn admit_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    activation: Option<SymbolId>,
    declared: &[Arc<ProductDeclarationRequest>],
    executed: &[ExecutedProductSelection],
    enums: &[ExecutedEnumExclusion],
) -> Result<Vec<SideTableAuthoredBehaviorExclusion>, Vec<Diagnostic>> {
    let mut exclusions = Vec::new();
    if has_operation(declared, executed, BuildOperation::ServiceExclusion) {
        let authored = SideTableAuthoredRequests::new_from_side_tables(
            syntax,
            dense_index,
            resolved,
            sources,
            declared,
            BuildOperation::ServiceExclusion,
        )?;
        let mut boundary_traits = super::declaration_lookup::RootNameIndex::new();
        for &handle in syntax.root_item_handles() {
            if let Item::Trait(definition) = syntax.root_item(handle)
                && definition.is_boundary
                && definition.lifetime_parameters.is_empty()
                && syntax
                    .tables
                    .items
                    .type_parameters(definition.type_parameters)
                    .is_empty()
            {
                let span = definition.name.source_span();
                if sources.source_is_selected(span.source_id)
                    && sources
                        .get(span.source_id)
                        .is_some_and(|file| file.dependency_scope == DependencyScope::Product)
                {
                    boundary_traits.insert(definition.name.as_str(syntax), handle);
                }
            }
        }
        // Validate every authored `ServiceExclusion` row up front so unexecuted
        // Build branches still fail closed on invisible or malformed operands.
        let mut checked = Vec::with_capacity(authored.rows().len());
        for row in authored.rows() {
            let (symbol, display_name) = resolve_excluded_service_in_syntax(
                syntax,
                dense_index,
                resolved,
                sources,
                &boundary_traits,
                row.request,
            )?;
            checked.push(Some(SideTableAuthoredBehaviorExclusion {
                kind: SideTableBehaviorExclusionKind::Service {
                    symbol,
                    display_name,
                },
                selecting_machine: row.author,
                source_span: row.request.source_span,
            }));
        }
        for event in executed
            .iter()
            .filter(|event| event.request.operation == BuildOperation::ServiceExclusion)
        {
            if activation.is_none() {
                return Err(refusal(
                    &event.request,
                    DriverRefusalKind::BuildRequestActivationMissing,
                    "service exclusion has no authoritative Build activation",
                ));
            }
            let index = authored.executed_index(event)?;
            if let Some(selection) = checked[index].take() {
                exclusions.push(selection);
            }
        }
    }
    let Some(first) = enums.first() else {
        return Ok(exclusions);
    };
    if activation.is_none() {
        return Err(vec![
            Diagnostic::error("behavior exclusion has no authoritative Build activation")
                .with_refusal_kind(DriverRefusalKind::BuildRequestActivationMissing)
                .with_source_span(first.request.source_span),
        ]);
    }
    for event in enums {
        let span = event.request.source_span;
        let author = resolve_build_author_in_syntax(
            syntax,
            dense_index,
            resolved,
            sources,
            event.selecting_machine,
        )
        .ok_or_else(|| {
            vec![
                Diagnostic::error(
                    "executed behavior exclusion has no authoritative Build-scope author",
                )
                .with_refusal_kind(DriverRefusalKind::BuildRequestAuthorInvalid)
                .with_source_span(span),
            ]
        })?;
        let kind = evaluated_case_from_vocabulary(event.request.vocabulary, event.code).map_err(
            |reason| {
                vec![
                    Diagnostic::error(reason)
                        .with_refusal_kind(DriverRefusalKind::BuildRequestOperandInvalid)
                        .with_source_span(span),
                ]
            },
        )?;
        let selection = SideTableAuthoredBehaviorExclusion {
            kind,
            selecting_machine: author,
            source_span: span,
        };
        if !exclusions.contains(&selection) {
            exclusions.push(selection);
        }
    }
    Ok(exclusions)
}

#[cfg(test)]
mod side_table_behavior_exclusions_tests {
    use super::*;
    use crate::declaration_selection::{ProductDeclarationOperand, ProductDeclarationRequest};
    use semantic_vocabulary::PackageKeyIdentity;
    use source_text::{SourceSpan, Span};
    use std::path::Path;

    #[test]
    fn admit_from_side_tables_excludes_visible_service_and_refuses_private_cross_package() {
        let mut files = crate::source_inputs::SourceMap::default();
        let pkg_a = PackageKeyIdentity::from_digest([0x71; 32]).unwrap();
        let pkg_b = PackageKeyIdentity::from_digest([0x72; 32]).unwrap();
        let build_id = files
            .add_checked_instance(
                Path::new("pkg_a/build.omg").to_path_buf(),
                "public machine build_entry() -> u32 { 0u32 }",
                "pkg_a".into(),
                Some(pkg_a),
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                DependencyScope::Build,
            )
            .source_id;
        let prod_a = files
            .add_checked_instance(
                Path::new("pkg_a/main.omg").to_path_buf(),
                "boundary trait LocalIo { machine read() -> u32 reaches LocalIo; }",
                "pkg_a".into(),
                Some(pkg_a),
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                DependencyScope::Product,
            )
            .source_id;
        let prod_b = files
            .add_checked_instance(
                Path::new("pkg_b/lib.omg").to_path_buf(),
                "boundary trait HiddenIo { machine read() -> u32 reaches HiddenIo; }",
                "pkg_b".into(),
                Some(pkg_b),
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                DependencyScope::Product,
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

        let occ = SourceSpan::new(build_id, Span::new(15, 26));
        let activation = SymbolId::new(1).unwrap();
        let make_req = |path: &str| {
            Arc::new(ProductDeclarationRequest {
                operation: BuildOperation::ServiceExclusion,
                operands: vec![ProductDeclarationOperand {
                    path: Box::from(path),
                    source_span: occ,
                    application: None,
                }]
                .into_boxed_slice(),
                source_span: occ,
            })
        };

        // Positive: same-package boundary trait exclusion succeeds.
        let local_req = make_req("LocalIo");
        let event = ExecutedProductSelection {
            request: Arc::clone(&local_req),
            test_group: None,
            static_environment: None,
            target: None,
            selecting_machine: None,
            composition: None,
        };
        let admitted = admit_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &files,
            Some(activation),
            std::slice::from_ref(&local_req),
            &[event.clone(), event],
            &[],
        )
        .expect("same-package service exclusion succeeds");
        assert_eq!(admitted.len(), 1);
        assert_eq!(admitted[0].source_span, occ);
        let event = ExecutedEnumExclusion {
            request: crate::declaration_selection::EnumExclusionRequest {
                source_span: occ,
                vocabulary: ExclusionVocabulary::CrashCause,
            },
            code: 0,
            selecting_machine: occ,
        };
        let admit = |events: &[ExecutedEnumExclusion]| {
            admit_from_side_tables(
                &resolved.ast,
                &resolved.dense_index,
                &resolved.side_table,
                &files,
                Some(activation),
                &[],
                &[],
                events,
            )
        };
        let mut physical = event.clone();
        physical.request.vocabulary = ExclusionVocabulary::PhysicalAuthorityClass;
        let entries = admit(&[event.clone(), physical.clone(), event.clone()]).unwrap();
        assert_eq!(entries.len(), 2);
        assert_eq!(
            entries[0].kind,
            SideTableBehaviorExclusionKind::CrashCause(CrashCause::Trap)
        );
        assert_eq!(
            entries[1].kind,
            SideTableBehaviorExclusionKind::PhysicalAuthorityClass(TerminalAuthorityClass::ALL[0])
        );
        let mut invalid = event.clone();
        invalid.code = ExclusionVocabulary::CrashCause.cases().len() as u64;
        assert!(admit(&[invalid]).is_err());
        physical.selecting_machine = SourceSpan::new(prod_a, Span::new(0, 1));
        assert!(admit(&[physical]).is_err());

        // Negative twin: private cross-package boundary trait exclusion refused fail-closed.
        let hidden_req = make_req("HiddenIo");
        let err = admit_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &files,
            Some(activation),
            std::slice::from_ref(&hidden_req),
            &[ExecutedProductSelection {
                request: Arc::clone(&hidden_req),
                test_group: None,
                static_environment: None,
                target: None,
                selecting_machine: None,
                composition: None,
            }],
            &[],
        )
        .expect_err("private cross-package service exclusion must be refused");
        assert!(err[0].message.contains("visible boundary trait"));
    }
}
