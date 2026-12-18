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
#[cfg(test)]
use symbols::SymbolHandle;
use syntax_trees::item::Item;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};
/// Side-table counterpart of [`AuthoredBehaviorExclusionKind`] decoupled from `TypedTrees`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SideTableBehaviorExclusionKind {
    CrashCause(CrashCause), // Evaluated `CrashCause` enum discriminant.
    PhysicalAuthorityClass(TerminalAuthorityClass), // Evaluated `PhysicalAuthorityClass` discriminant.
    Service {
        symbol: SymbolId,     // Stage 02 symbol of the excluded non-generic boundary trait.
        display_name: String, // Declared trait name for diagnostics.
    },
}

/// Side-table counterpart of [`AuthoredBehaviorExclusion`] keyed by Stage 02 [`SymbolId`].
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
    request: &ProductDeclarationRequest,
) -> Result<(SymbolId, String), Vec<Diagnostic>> {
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
    let mut matches = syntax
        .root_item_handles()
        .iter()
        .copied()
        .filter_map(|handle| {
            let Item::Trait(definition) = syntax.root_item(handle) else {
                return None;
            };
            if !definition.is_boundary
                || !definition.lifetime_parameters.is_empty()
                || !syntax
                    .tables
                    .items
                    .type_parameters(definition.type_parameters)
                    .is_empty()
            {
                return None;
            }
            let name = definition.name.as_str(syntax);
            let span = definition.name.source_span();
            let file = sources.get(span.source_id)?;
            if !sources.source_is_selected(span.source_id)
                || file.dependency_scope != DependencyScope::Product
                || !scope.contains(sources, name, span, definition.is_public)
            {
                return None;
            }
            let symbol = resolved.item_symbol(dense_index, handle)?;
            Some((symbol, name.to_owned()))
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

/// Side-table counterpart of [`admit`]: validates and retains service and enum
/// behavior exclusions directly over frozen `SyntaxTrees` + `ResolvedSideTable`
/// + `SourceMap`, with zero `TypedTrees` dependency.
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
        // Validate every authored `ServiceExclusion` row up front so unexecuted
        // Build branches still fail closed on invisible or malformed operands.
        for row in authored.rows() {
            resolve_excluded_service_in_syntax(
                syntax,
                dense_index,
                resolved,
                sources,
                row.request,
            )?;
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
            let row = authored.lookup_executed(event)?;
            let (symbol, display_name) = resolve_excluded_service_in_syntax(
                syntax,
                dense_index,
                resolved,
                sources,
                row.request,
            )?;
            let selection = SideTableAuthoredBehaviorExclusion {
                kind: SideTableBehaviorExclusionKind::Service {
                    symbol,
                    display_name,
                },
                selecting_machine: row.author,
                source_span: row.request.source_span,
            };
            if !exclusions.contains(&selection) {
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

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
#[cfg(test)]
struct EnumExclusionOccurrenceKey {
    author_arena_index: u32,
    author_generation: u32,
    source_id: usize,
    span_start: usize,
    span_end: usize,
    vocabulary_tag: u8,
}

#[cfg(test)]
fn vocabulary_tag(vocabulary: ExclusionVocabulary) -> u8 {
    match vocabulary {
        ExclusionVocabulary::CrashCause => 0,
        ExclusionVocabulary::PhysicalAuthorityClass => 1,
    }
}

#[cfg(test)]
fn enum_exclusion_occurrence_key(
    author: SymbolHandle,
    span: source_text::SourceSpan,
    vocabulary: ExclusionVocabulary,
) -> EnumExclusionOccurrenceKey {
    EnumExclusionOccurrenceKey {
        author_arena_index: author.arena_index(),
        author_generation: author.generation(),
        source_id: span.source_id.0,
        span_start: span.span.start,
        span_end: span.span.end,
        vocabulary_tag: vocabulary_tag(vocabulary),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use source_text::{SourceId, SourceSpan, Span};

    #[test]
    fn enum_exclusion_occurrence_keys_sort_dedup_and_binary_search() {
        let first_author = SymbolHandle::from_parts(1, 1);
        let second_author = SymbolHandle::from_parts(2, 1);
        let first_span = SourceSpan::new(SourceId(0), Span::new(10, 20));
        let second_span = SourceSpan::new(SourceId(0), Span::new(25, 35));

        let key_crash = enum_exclusion_occurrence_key(
            first_author,
            first_span,
            ExclusionVocabulary::CrashCause,
        );
        let key_physical = enum_exclusion_occurrence_key(
            first_author,
            first_span,
            ExclusionVocabulary::PhysicalAuthorityClass,
        );
        let key_other_author = enum_exclusion_occurrence_key(
            second_author,
            second_span,
            ExclusionVocabulary::CrashCause,
        );
        let key_missing = enum_exclusion_occurrence_key(
            second_author,
            first_span,
            ExclusionVocabulary::CrashCause,
        );

        let mut occurrences = vec![key_other_author, key_physical, key_crash, key_crash];
        occurrences.sort_unstable();
        occurrences.dedup();

        assert_eq!(occurrences.len(), 3);
        assert!(occurrences.binary_search(&key_crash).is_ok());
        assert!(occurrences.binary_search(&key_physical).is_ok());
        assert!(occurrences.binary_search(&key_other_author).is_ok());
        assert!(occurrences.binary_search(&key_missing).is_err());
    }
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
                    path: path.to_owned(),
                    source_span: occ,
                    application: None,
                }]
                .into_boxed_slice(),
                source_span: occ,
            })
        };

        // Positive: same-package boundary trait exclusion succeeds.
        let local_req = make_req("LocalIo");
        let admitted = admit_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &files,
            Some(activation),
            std::slice::from_ref(&local_req),
            &[ExecutedProductSelection {
                request: Arc::clone(&local_req),
                test_group: None,
                static_environment: None,
                target: None,
                selecting_machine: None,
                composition: None,
            }],
            &[],
        )
        .expect("same-package service exclusion succeeds");
        assert_eq!(admitted.len(), 1);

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
