//! Native bindings a Build made: `Build::bind_native::<Requirement>(builder, target,
//! locator)` says where one boundary requirement is found on one target
//! (`wiki/spec/build/foreign_bindings.md`). The Build names the requirement
//! without running anything of the Product, so it is held to the Product
//! here, when the Product is typed.
//!
//! Three steps share one reading of the request (`requirement`):
//!
//! - `collect` admits the bindings of the package being compiled.
//! - `capture_package_intents` turns a package's bindings into rows it hands
//!   to the packages that depend on it: the requirement as the source that
//!   declares it, and each executed binding as a target and a locator.
//! - `collect_captured` finds those requirements again in a consumer's own
//!   typing of that source and states the bindings there.
//!
//! Applied requirements retain their prepared operand through each step.
//! Package capture keeps its original declaration and complete argument graph;
//! receiving it must reconstruct the same canonical closed header.

use crate::declaration_selection::BuildOperation;
use crate::declaration_selection::CapturedNativeIntent;
use crate::declaration_selection::ExecutedNativeBinding;
use crate::declaration_selection::NativeBindingFormation;
use diagnostics::{Diagnostic, DriverRefusalKind};
use semantic_vocabulary::PackageKeyIdentity;
use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
use syntax_trees::item::Item;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};

pub use provider_choice_inputs::NativeBindingSelection;
use retained_product_selections::CapturedNativeDeclaration;

/// Side-table counterpart of [`NativeBindingSelection`] anchored to Stage 02
/// [`SymbolId`]s rather than legacy `TypedTrees` `SymbolHandle`s.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableNativeBindingSelection {
    pub supplier_package: Option<PackageKeyIdentity>,
    pub target: semantic_vocabulary::source_selections::ProductTarget,
    pub subject: SymbolId,
    pub requirement_name: String,
    pub locator: semantic_vocabulary::NativeBindingLocator,
    pub source_span: source_text::SourceSpan,
    pub(in super::super) origin: NativeBindingOrigin,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(in super::super) enum NativeBindingOrigin {
    Local {
        request: std::sync::Arc<crate::declaration_selection::ProductDeclarationRequest>,
        author: source_text::SourceSpan,
    },
    Captured {
        source: crate::declaration_selection::NativeBindingSource,
        requirement_identity: String,
        service_declaration: [u8; 32],
    },
}

fn resolve_boundary_requirement_in_syntax(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    operand_path: &str,
    captured: Option<&CapturedNativeDeclaration>,
) -> Option<(SymbolId, String)> {
    let (owner_path, method_name) = operand_path.rsplit_once("::")?;
    let owner_name = owner_path.rsplit("::").next().unwrap_or(owner_path);
    let mut matches = syntax
        .root_item_handles()
        .iter()
        .copied()
        .filter_map(|handle| {
            let Item::Trait(definition) = syntax.root_item(handle) else {
                return None;
            };
            if !definition.is_boundary || definition.name.as_str(syntax) != owner_name {
                return None;
            }
            let span = definition.name.source_span();
            if !sources.source_is_selected(span.source_id) {
                return None;
            }
            let file = sources.get(span.source_id)?;
            if file.dependency_scope != source_provenance::DependencyScope::Product
                || captured
                    .is_some_and(|binding| !file.continues_capture_of(binding.requirement.source()))
            {
                return None;
            }
            let has_method = syntax
                .tables
                .items
                .state_signatures(definition.machines)
                .iter()
                .map(|&signature_handle| syntax.tables.items.state_signature(signature_handle))
                .any(|signature| {
                    signature.name.as_str(syntax) == method_name
                        && captured.is_none_or(|binding| {
                            signature.name.source_span().span == binding.requirement.span()
                        })
                });
            if !has_method {
                return None;
            }
            let subject_symbol = resolved.item_symbol(dense_index, handle)?;
            Some((subject_symbol, method_name.to_owned()))
        });
    match (matches.next(), matches.next()) {
        (Some(found), None) => Some(found),
        _ => None,
    }
}

/// Side-table counterpart of `collect`: admits executed `Build::bind_native`
/// requests directly over frozen `SyntaxTrees` + `ResolvedSideTable` + `SourceMap`,
/// with zero `TypedTrees` dependency.
pub fn collect_native_bindings_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    supplier_package: Option<PackageKeyIdentity>,
    executed: &[ExecutedNativeBinding],
) -> Result<Vec<SideTableNativeBindingSelection>, Vec<Diagnostic>> {
    let mut selections = Vec::with_capacity(executed.len());
    for event in executed {
        let request = event.request.as_ref();
        request.validate_shape().map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
                    .with_source_span(request.source_span),
            ]
        })?;
        if request.operation != BuildOperation::NativeBinding {
            return Err(vec![
                Diagnostic::error("native binding has the wrong designated operation")
                    .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
                    .with_source_span(request.source_span),
            ]);
        }
        let [operand] = request.operands.as_ref() else {
            return Err(vec![
                Diagnostic::error("native binding lost its exact requirement operand")
                    .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
                    .with_source_span(request.source_span),
            ]);
        };
        let Some((subject, requirement_name)) = resolve_boundary_requirement_in_syntax(
            syntax,
            dense_index,
            resolved,
            sources,
            &operand.path,
            None,
        ) else {
            return Err(vec![
                Diagnostic::error(format!(
                    "native binding operand `{}` does not resolve to one visible Product boundary requirement",
                    operand.path
                ))
                .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
                .with_source_span(operand.source_span),
            ]);
        };
        if selections
            .iter()
            .any(|existing: &SideTableNativeBindingSelection| {
                existing.target == event.target
                    && existing.subject == subject
                    && existing.requirement_name == requirement_name
            })
        {
            return Err(vec![
                Diagnostic::error(format!(
                    "native binding for `{}` on target `{}` was selected more than once",
                    operand.path,
                    event.target.canonical_name()
                ))
                .with_refusal_kind(DriverRefusalKind::NativeBindingConflict)
                .with_source_span(request.source_span),
            ]);
        }
        selections.push(SideTableNativeBindingSelection {
            supplier_package,
            target: event.target,
            subject,
            requirement_name,
            locator: event.locator.clone(),
            source_span: request.source_span,
            origin: NativeBindingOrigin::Local {
                request: std::sync::Arc::clone(&event.request),
                author: event.selecting_machine,
            },
        });
    }
    Ok(selections)
}

/// Side-table counterpart of `collect_captured`: rejoins captured dependency
/// native binding intents directly over frozen `SyntaxTrees` + `ResolvedSideTable`
/// + `SourceMap`, with zero `TypedTrees` dependency.
pub fn collect_captured_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    declarations: &[CapturedNativeDeclaration],
    intents: &[CapturedNativeIntent],
) -> Result<Vec<SideTableNativeBindingSelection>, Vec<Diagnostic>> {
    let mut selections = Vec::with_capacity(intents.len());
    for intent in intents {
        let Some(captured) = declarations.get(intent.declaration as usize) else {
            return Err(vec![
                Diagnostic::error(
                    "captured native binding intent references a missing declaration",
                )
                .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid),
            ]);
        };
        if !sources.selected_files().any(|file| {
            file.dependency_scope == source_provenance::DependencyScope::Product
                && file.continues_capture_of(captured.requirement.source())
        }) {
            continue;
        }
        let Some((subject, requirement_name)) = resolve_boundary_requirement_in_syntax(
            syntax,
            dense_index,
            resolved,
            sources,
            // The identity includes the closed application, whose arguments
            // may themselves contain qualified names. Rejoin the declaration
            // at its captured source coordinate and keep the full identity below.
            &captured.source.requirement_path,
            Some(captured),
        ) else {
            return Err(vec![
                Diagnostic::error(format!(
                    "captured native binding `{}` has no unique visible boundary requirement in Product sources",
                    captured.requirement_identity
                ))
                .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid),
            ]);
        };
        selections.push(SideTableNativeBindingSelection {
            supplier_package: Some(captured.source.producer.package),
            target: intent.target,
            subject,
            requirement_name,
            locator: intent.locator.clone(),
            source_span: source_text::SourceSpan::default(),
            origin: NativeBindingOrigin::Captured {
                source: captured.source.clone(),
                requirement_identity: captured.requirement_identity.clone(),
                service_declaration: captured.service_declaration,
            },
        });
    }
    Ok(selections)
}

/// A Build often binds several methods of the same service on several targets.
/// Memoized service schema commitment over a boundary trait's declaration header,
/// computed directly from frozen `SyntaxTrees` + `ResolvedSideTable` with zero `TypedTrees`.
pub(in super::super) fn service_commitments_from_side_tables<'a>(
    syntax: &'a SyntaxTrees,
    dense_index: &'a DenseSyntaxIndex,
    resolved: &'a ResolvedSideTable,
) -> impl FnMut(SymbolId) -> Result<[u8; 32], Diagnostic> + 'a {
    let mut commitments: Vec<(SymbolId, [u8; 32])> = Vec::new();
    move |symbol| {
        if let Some((_, digest)) = commitments.iter().find(|(existing, _)| *existing == symbol) {
            return Ok(*digest);
        }
        let found = syntax
            .root_item_handles()
            .iter()
            .copied()
            .find_map(|handle| {
                let Item::Trait(definition) = syntax.root_item(handle) else {
                    return None;
                };
                if !definition.is_boundary {
                    return None;
                }
                let item_sym = resolved.item_symbol(dense_index, handle)?;
                (item_sym == symbol).then_some(definition)
            });
        let Some(definition) = found else {
            return Err(Diagnostic::error(format!(
                "side-table service commitment target symbol {:?} does not name a boundary trait",
                symbol
            ))
            .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid));
        };
        let digest =
            prepared_typed_trees_to_lowered_program::side_table_lowering::native_service_surface(
                syntax, definition,
            )
            .map_err(|reason| {
                Diagnostic::error(reason).with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
            })?
            .declaration_commitment();
        commitments.push((symbol, digest));
        Ok(digest)
    }
}

/// Captured native binding declaration anchored to a Stage 02 [`SymbolId`]
/// rather than a legacy `TypedTrees` `SymbolHandle`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableCapturedNativeDeclaration {
    pub package: PackageKeyIdentity,
    pub subject: SymbolId,
    pub requirement_name: String,
    pub service_commitment: [u8; 32],
    pub source_span: source_text::SourceSpan,
}

/// Side-table counterpart of `capture_package_intents`: validates native binding
/// formations and executed selections directly over frozen `SyntaxTrees` +
/// `ResolvedSideTable` + `SourceMap`, with zero `TypedTrees` dependency.
pub fn capture_package_intents_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    package: PackageKeyIdentity,
    formations: &[NativeBindingFormation],
    executed: &[ExecutedNativeBinding],
) -> Result<
    (
        Vec<SideTableCapturedNativeDeclaration>,
        Vec<SideTableNativeBindingSelection>,
    ),
    Vec<Diagnostic>,
> {
    if formations.is_empty() && executed.is_empty() {
        return Ok((Vec::new(), Vec::new()));
    }
    let mut commitments = service_commitments_from_side_tables(syntax, dense_index, resolved);
    let mut declarations = Vec::with_capacity(formations.len());
    for formation in formations {
        formation.seal(package).map_err(|reason| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid),
            ]
        })?;
        let operand_path = formation
            .request
            .operands
            .first()
            .map(|operand| operand.path.as_str())
            .unwrap_or("");
        let Some((subject, requirement_name)) = resolve_boundary_requirement_in_syntax(
            syntax,
            dense_index,
            resolved,
            sources,
            operand_path,
            None,
        ) else {
            return Err(vec![
                Diagnostic::error(format!(
                    "native binding formation `{operand_path}` does not name a boundary trait requirement",
                ))
                .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
                .with_source_span(formation.request.source_span),
            ]);
        };
        let service_commitment = commitments(subject).map_err(|error| vec![error])?;
        declarations.push(SideTableCapturedNativeDeclaration {
            package,
            subject,
            requirement_name,
            service_commitment,
            source_span: formation.request.source_span,
        });
    }
    let intents = collect_native_bindings_from_side_tables(
        syntax,
        dense_index,
        resolved,
        sources,
        Some(package),
        executed,
    )?;
    Ok((declarations, intents))
}

#[cfg(test)]
mod side_table_commitment_tests {
    use super::*;
    use crate::source_inputs::SourceMap;
    use std::path::Path;
    use std::sync::Arc;

    #[test]
    fn side_table_service_commitments_and_package_intents_validate_and_fail_closed() {
        let mut files = SourceMap::default();
        let pkg = PackageKeyIdentity::from_digest([0x31; 32]).unwrap();
        let src = "public boundary trait Clock { machine now() -> u64 reaches Clock; }
public machine main() -> u64 { 0u64 }";
        let source_id = files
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
            crate::ParsedStageSources::parse(Arc::new(files.clone()), vec![source_id], vec![])
                .unwrap();
        let syntax = Arc::unwrap_or_clone(parsed.syntax.trees);
        let mut req = syntax_trees_to_symbol_resolved_trees::ResolutionRequest::new(syntax);
        req.sources = Some(Arc::new(files.clone()));
        let resolved = syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(req);
        assert!(resolved.is_ok());

        let (clock_sym, _) = resolve_boundary_requirement_in_syntax(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &files,
            "Clock::now",
            None,
        )
        .expect("Clock::now must resolve");
        let mut commitments = service_commitments_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
        );
        let first = commitments(clock_sym).expect("boundary trait commitment succeeds");
        let second = commitments(clock_sym).expect("memoized commitment succeeds");
        assert_eq!(first, second);
        assert_ne!(first, [0u8; 32]);

        // Fail-closed negative twin: non-boundary symbol must be refused.
        let main_sym = resolved
            .ast
            .root_item_handles()
            .iter()
            .copied()
            .find_map(|handle| {
                matches!(resolved.ast.root_item(handle), Item::Machine(_))
                    .then(|| {
                        resolved
                            .side_table
                            .item_symbol(&resolved.dense_index, handle)
                    })
                    .flatten()
            })
            .expect("main symbol");
        let err = commitments(main_sym).expect_err("non-boundary machine must be refused");
        assert_eq!(
            err.refusal_kind,
            Some(diagnostics::RefusalKind::Driver(
                DriverRefusalKind::NativeBindingInvalid
            ))
        );

        // Empty formations + executed intents succeed cleanly.
        let (decls, intents) = capture_package_intents_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &files,
            pkg,
            &[],
            &[],
        )
        .expect("empty intents capture succeeds");
        assert!(decls.is_empty() && intents.is_empty());
    }
}
