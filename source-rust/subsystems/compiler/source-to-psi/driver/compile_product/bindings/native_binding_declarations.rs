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
use crate::declaration_selection::ProductDeclarationRequest;
use crate::declaration_selection::ProductOperandRole;
use crate::source_state::TypedTrees;
use crate::source_state::product_operand::{
    NativeBindingFormations, ProductDeclarationLookup, ProductRequestAuthors,
};
use diagnostics::{Diagnostic, DriverRefusalKind};
use semantic_vocabulary::PackageKeyIdentity;
use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
use symbols::SymbolHandle;
use syntax_trees::item::Item;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};

use super::super::policy::retained_application;
pub use provider_choice_inputs::NativeBindingSelection;
use retained_product_selections::CapturedNativeDeclaration;

pub use provider_choice_inputs::require_canonical_requirement;
use provider_choice_inputs::requirement_owner;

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
}

fn resolve_boundary_requirement_in_syntax(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    operand_path: &str,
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
            if file.dependency_scope != source_provenance::DependencyScope::Product {
                return None;
            }
            let has_method = syntax
                .tables
                .items
                .state_signatures(definition.machines)
                .iter()
                .map(|&signature_handle| syntax.tables.items.state_signature(signature_handle))
                .any(|signature| signature.name.as_str(syntax) == method_name);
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
        let Some((subject, requirement_name)) = resolve_boundary_requirement_in_syntax(
            syntax,
            dense_index,
            resolved,
            sources,
            &captured.requirement_identity,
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
            supplier_package: captured.requirement.source().package_identity,
            target: intent.target,
            subject,
            requirement_name,
            locator: intent.locator.clone(),
            source_span: source_text::SourceSpan::default(),
        });
    }
    Ok(selections)
}

/// A Build often binds several methods of the same service on several targets.
pub(in super::super) fn service_commitments<'program>(
    typed: &'program TypedTrees,
) -> impl FnMut(&crate::source_state::trait_definition::TraitDefinition) -> Result<[u8; 32], Diagnostic>
+ 'program {
    let mut commitments = Vec::new();
    move |owner| {
        if let Some((_, digest)) = commitments
            .iter()
            .find(|(symbol, _)| *symbol == owner.symbol)
        {
            return Ok(*digest);
        }
        let digest = crate::source_state::service_declarations::service_declaration_commitment(
            typed, owner,
        )?;
        commitments.push((owner.symbol, digest));
        Ok(digest)
    }
}

/// The boundary trait and the requirement a binding request names.
fn requirement(
    typed: &TypedTrees,
    declarations: &ProductDeclarationLookup<'_>,
    request: &ProductDeclarationRequest,
    author: SymbolHandle,
) -> Result<
    (
        SymbolHandle,
        SymbolHandle,
        Option<arena::Handle<crate::source_state::product_operand::ProductOperandApplication>>,
    ),
    Diagnostic,
> {
    let invalid = |reason: String| {
        Diagnostic::error(reason).with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
    };
    request.validate_shape().map_err(invalid)?;
    if request.operation != BuildOperation::NativeBinding {
        return Err(
            Diagnostic::error("native binding has the wrong designated operation")
                .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid),
        );
    }
    let [operand] = request.operands.as_ref() else {
        return Err(
            Diagnostic::error("native binding lost its exact requirement operand")
                .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid),
        );
    };
    let declaration = declarations
        .resolve(
            &operand.path,
            operand.source_span,
            ProductOperandRole::Requirement,
        )
        .ok_or_else(|| {
            Diagnostic::error(format!(
                "native binding operand `{}` does not resolve to one visible Product boundary requirement",
                operand.path
            ))
            .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
            .with_source_span(operand.source_span)
        })?;
    let (selected, application) = if operand.application.is_some() {
        let handle = typed
            .prepared_product_operand(operand, None, author, ProductOperandRole::Requirement)
            .ok_or_else(|| {
                Diagnostic::error("native requirement lost its prepared complete application")
                    .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
                    .with_source_span(operand.source_span)
            })?;
        let closed = typed
            .product_requirement_application(handle)
            .map_err(|reason| {
                Diagnostic::error(reason)
                    .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
                    .with_source_span(operand.source_span)
            })?;
        if closed.template != declaration {
            return Err(Diagnostic::error(
                "native requirement application belongs to another declaration",
            )
            .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
            .with_source_span(operand.source_span));
        }
        (closed.signature.symbol, Some(handle))
    } else {
        (declaration, None)
    };
    let (owner, selected) = requirement_owner(typed, selected).map_err(invalid)?;
    Ok((owner, selected, application))
}

struct DeclaredNativeBindingRow<'request> {
    span_key: (usize, usize, usize),
    request: &'request ProductDeclarationRequest,
    author: SymbolHandle,
    resolved: (
        SymbolHandle,
        SymbolHandle,
        Option<arena::Handle<crate::source_state::product_operand::ProductOperandApplication>>,
    ),
}

fn request_span_key(request: &ProductDeclarationRequest) -> (usize, usize, usize) {
    let span = request.source_span;
    (span.source_id.0, span.span.start, span.span.end)
}

/// The bindings the Build of the package being compiled made, in the order
/// it made them. Every request it authored must name a requirement,
/// executed or not. Two bindings of one requirement for one target from one
/// supplier must name the same locator.
pub fn collect(
    typed: &TypedTrees,
    activation: Option<SymbolHandle>,
    declared: &[std::sync::Arc<ProductDeclarationRequest>],
    executed: &[ExecutedNativeBinding],
    formations: &[(std::sync::Arc<ProductDeclarationRequest>, SymbolHandle)],
) -> Result<Vec<NativeBindingSelection>, Vec<Diagnostic>> {
    if !declared
        .iter()
        .any(|request| request.operation == BuildOperation::NativeBinding)
        && executed.is_empty()
    {
        return Ok(Vec::new());
    }
    let declarations = ProductDeclarationLookup::new(typed, &[ProductOperandRole::Requirement]);
    let authors = ProductRequestAuthors::new(typed);
    let mut authors_by_request = formations
        .iter()
        .filter(|(request, _)| request.operation == BuildOperation::NativeBinding);
    let mut declared_rows = Vec::new();
    for request in declared
        .iter()
        .filter(|request| request.operation == BuildOperation::NativeBinding)
    {
        let Some((formed, author)) = authors_by_request.next() else {
            return Err(vec![
                Diagnostic::error("native binding lost its authored formation")
                    .with_refusal_kind(DriverRefusalKind::BuildRequestOccurrenceMissing),
            ]);
        };
        if !typed.same_product_request_source(formed, request) {
            return Err(vec![
                Diagnostic::error("native binding formation differs from its declared request")
                    .with_refusal_kind(DriverRefusalKind::BuildRequestOccurrenceMissing),
            ]);
        }
        let resolved = requirement(typed, &declarations, request, *author)
            .map_err(|error| vec![error.with_source_span(request.source_span)])?;
        declared_rows.push(DeclaredNativeBindingRow {
            span_key: request_span_key(request),
            request,
            author: *author,
            resolved,
        });
    }
    if authors_by_request.next().is_some() {
        return Err(vec![
            Diagnostic::error("native binding has an undeclared formation")
                .with_refusal_kind(DriverRefusalKind::BuildRequestOccurrenceMissing),
        ]);
    }
    if executed.is_empty() {
        return Ok(Vec::new());
    }
    let root = activation
        .filter(|symbol| typed.machine(*symbol).is_some())
        .ok_or_else(|| {
            vec![
                Diagnostic::error("native binding has no authoritative completed Build activation")
                    .with_refusal_kind(DriverRefusalKind::BuildRequestActivationMissing),
            ]
        })?;
    declared_rows.sort_unstable_by_key(|row| row.span_key);
    let mut commitments = service_commitments(typed);
    let mut binding_formations = NativeBindingFormations::new(typed);
    let mut selections: Vec<NativeBindingSelection> = Vec::new();
    for event in executed {
        let span = event.request.source_span;
        let refuse = |kind: DriverRefusalKind, reason: &str| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(kind)
                    .with_source_span(span),
            ]
        };
        let event_span_key = request_span_key(&event.request);
        let bucket_start = declared_rows.partition_point(|row| row.span_key < event_span_key);
        let matched_row = declared_rows[bucket_start..]
            .iter()
            .take_while(|row| row.span_key == event_span_key)
            .find(|row| *row.request == *event.request);
        let Some(matched_row) = matched_row else {
            return Err(refuse(
                DriverRefusalKind::BuildRequestOccurrenceMissing,
                "executed native binding has no retained source formation request",
            ));
        };
        let author = authors
            .resolve(event.selecting_machine)
            .map_err(|reason| refuse(DriverRefusalKind::BuildRequestAuthorInvalid, &reason))?;
        let (subject, selected, application) = if matched_row.author == author {
            matched_row.resolved
        } else {
            requirement(typed, &declarations, &event.request, author)
                .map_err(|error| vec![error.with_source_span(span)])?
        };
        let supplier_package = typed
            .symbols
            .symbol_package_identity(author)
            .ok_or_else(|| {
                refuse(
                    DriverRefusalKind::NativeBindingInvalid,
                    "native binding supplier has no immutable package identity",
                )
            })?;
        if selections.iter().any(|prior| {
            prior.requirement == selected
                && prior.target == event.target
                && prior.supplier_package == supplier_package
                && prior.locator != event.locator
        }) {
            return Err(refuse(
                DriverRefusalKind::NativeBindingConflict,
                "conflicting native bindings for the same requirement, target and supplier precedence",
            ));
        }
        let scope = binding_formations
            .form(author, Some(root), event.request.clone())
            .and_then(|formation| formation.seal(supplier_package))
            .map_err(|reason| refuse(DriverRefusalKind::NativeBindingInvalid, &reason))?;
        let (owner, signature) = typed.trait_machine_signature(selected).ok_or_else(|| {
            refuse(
                DriverRefusalKind::NativeBindingInvalid,
                "native binding lost its complete requirement signature",
            )
        })?;
        if let semantic_vocabulary::NativeBindingLocator::FunctionField(binding) = &event.locator {
            crate::source_state::native_locators::validate_function_field_binding(
                typed,
                selected,
                supplier_package,
                binding,
            )
            .map_err(|reason| refuse(DriverRefusalKind::NativeBindingInvalid, &reason))?;
        }
        selections.push(NativeBindingSelection {
            application: application.map(provider_choice_inputs::application_id),
            subject,
            requirement: selected,
            requirement_identity: typed.trait_requirement_callable_identity_text(owner, signature),
            service_declaration: commitments(owner).map_err(|error| vec![error])?,
            target: event.target,
            locator: event.locator.clone(),
            producer: scope.producer,
            source_occurrence_digest: scope.source_occurrence_digest,
            supplier_package,
            source_span: typed.symbols.rejoin_product_occurrence(span),
        });
    }
    Ok(selections)
}

/// A package's bindings as it hands them to its consumers: one declaration
/// row per authored binding, and one intent per executed binding naming its
/// declaration row, target and locator.
pub fn capture_package_intents(
    typed: &TypedTrees,
    package: PackageKeyIdentity,
    formations: &[NativeBindingFormation],
    executed: &[ExecutedNativeBinding],
) -> Result<(Vec<CapturedNativeDeclaration>, Vec<CapturedNativeIntent>), Vec<Diagnostic>> {
    if formations.is_empty() && executed.is_empty() {
        return Ok((Vec::new(), Vec::new()));
    }
    let program = typed;
    let lookup = ProductDeclarationLookup::new(program, &[ProductOperandRole::Requirement]);
    let authors = ProductRequestAuthors::new(program);
    let mut commitments = service_commitments(program);
    let declarations = formations
        .iter()
        .map(|formation| {
            let source = formation.seal(package).map_err(|reason| {
                vec![
                    Diagnostic::error(reason)
                        .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid),
                ]
            })?;
            let author = authors.resolve(formation.author).map_err(|reason| {
                vec![
                    Diagnostic::error(reason)
                        .with_refusal_kind(DriverRefusalKind::BuildRequestAuthorInvalid),
                ]
            })?;
            let (_, selected, prepared) = requirement(program, &lookup, &formation.request, author)
                .map_err(|error| vec![error])?;
            let application = prepared
                .map(|handle| {
                    let identity = program
                        .product_operand_application_identity(handle)
                        .map_err(|reason| {
                            vec![
                                Diagnostic::error(reason)
                                    .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid),
                            ]
                        })?
                        .ok_or_else(|| {
                            vec![
                                Diagnostic::error("native application lost its canonical identity")
                                    .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid),
                            ]
                        })?;
                    retained_application::capture(program, handle, identity).map_err(|reason| {
                        vec![
                            Diagnostic::error(reason)
                                .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid),
                        ]
                    })
                })
                .transpose()?;
            let (owner, signature) =
                program.trait_machine_signature(selected).ok_or_else(|| {
                    vec![
                        Diagnostic::error("captured native requirement lost its Product signature")
                            .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid),
                    ]
                })?;
            // The anchor is kept free of this typing's source numbering.
            let template = program
                .closed_requirement_application(selected)
                .map_or(selected, |closed| closed.template);
            let anchor = crate::source_symbols::retain_declaration(&program.symbols, template)
                .and_then(|anchor| {
                    source_admission::RetainedDeclaration::from_retained_parts(
                        anchor.source().clone(),
                        anchor.span(),
                        anchor.kind(),
                    )
                })
                .map_err(|reason| {
                    vec![
                        Diagnostic::error(reason)
                            .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid),
                    ]
                })?;
            // A requirement named through a direct dependency keeps the
            // alias it was named by, so a consumer can hold it to the same
            // dependency edge.
            let dependency_alias =
                source
                    .requirement_path
                    .split_once("::")
                    .and_then(|(alias, _)| {
                        program
                            .symbols
                            .source_map()
                            .and_then(|sources| sources.product_dependency_target(package, alias))
                            .map(|_| alias.to_owned())
                    });
            Ok((
                selected,
                CapturedNativeDeclaration {
                    application,
                    source,
                    requirement: anchor,
                    requirement_identity: program
                        .trait_requirement_callable_identity_text(owner, signature),
                    service_declaration: commitments(owner).map_err(|error| vec![error])?,
                    dependency_alias,
                },
            ))
        })
        .collect::<Result<Vec<_>, Vec<Diagnostic>>>()?;
    let (requirements, declarations): (Vec<_>, Vec<_>) = declarations.into_iter().unzip();
    let key = |request: &ProductDeclarationRequest| {
        let span = request.source_span;
        (span.source_id.0, span.span.start, span.span.end)
    };
    let mut occurrences: Vec<_> = formations
        .iter()
        .enumerate()
        .map(|(index, formation)| (key(&formation.request), index))
        .collect();
    occurrences.sort_unstable();
    let intents = executed
        .iter()
        .map(|event| {
            let site = key(&event.request);
            let first = occurrences.partition_point(|(span, _)| *span < site);
            let index = occurrences[first..]
                .iter()
                .take_while(|(span, _)| *span == site)
                .map(|&(_, index)| index)
                .find(|&index| {
                    let formation = &formations[index];
                    formation.request == event.request
                        && formation.author == event.selecting_machine
                })
                .ok_or_else(|| {
                    vec![
                        Diagnostic::error(
                            "native effect lost its exact captured source formation and author",
                        )
                        .with_refusal_kind(DriverRefusalKind::BuildRequestOccurrenceMissing),
                    ]
                })?;
            if let semantic_vocabulary::NativeBindingLocator::FunctionField(binding) =
                &event.locator
            {
                crate::source_state::native_locators::validate_function_field_binding(
                    program,
                    requirements[index],
                    package,
                    binding,
                )
                .map_err(|reason| {
                    vec![
                        Diagnostic::error(reason)
                            .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
                            .with_source_span(event.request.source_span),
                    ]
                })?;
            }
            Ok(CapturedNativeIntent {
                declaration: u32::try_from(index).map_err(|_| {
                    vec![
                        Diagnostic::error("internal compiler error: native binding list exceeds its expected index")
                            .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid),
                    ]
                })?,
                target: event.target,
                locator: event.locator.clone(),
            })
        })
        .collect::<Result<Vec<_>, Vec<Diagnostic>>>()?;
    Ok((declarations, intents))
}

/// The bindings a dependency handed over, among the declarations of this
/// typing. A requirement whose source this compilation did not load binds
/// nothing here. One it did load must be the same declaration, visible
/// under the supplier's own package and dependency edge, with the identity
/// it was captured with.
pub fn collect_captured(
    typed: &mut TypedTrees,
    declarations: &[CapturedNativeDeclaration],
    intents: &[CapturedNativeIntent],
) -> Result<Vec<NativeBindingSelection>, Vec<Diagnostic>> {
    if declarations.is_empty() && intents.is_empty() {
        return Ok(Vec::new());
    }
    let mut selected_product_paths: Vec<std::path::PathBuf> = {
        let sources = typed.symbols.source_map();
        typed
            .symbols
            .source_files()
            .filter(|file| {
                file.dependency_scope == source_provenance::DependencyScope::Product
                    && sources
                        .as_deref()
                        .is_none_or(|map| map.source_is_selected(file.source_id))
            })
            .map(|file| file.path.clone())
            .collect()
    };
    selected_product_paths.sort_unstable();
    selected_product_paths.dedup();
    let mut candidates = crate::source_symbols::SourceSpanCandidates::default();
    let mut resolved = Vec::with_capacity(declarations.len());
    for declaration in declarations {
        let program = &*typed;
        let refuse = |kind: DriverRefusalKind, reason: &str| {
            vec![
                Diagnostic::error(format!(
                    "captured native requirement `{}`: {reason}",
                    declaration.source.requirement_path,
                ))
                .with_refusal_kind(kind),
            ]
        };
        let requirement_path = declaration.requirement.source().path.as_path();
        let requirement_loaded = selected_product_paths
            .binary_search_by(|path| path.as_path().cmp(requirement_path))
            .is_ok();
        if !requirement_loaded {
            resolved.push(None);
            continue;
        }
        let selected = crate::source_symbols::rejoin_declaration(
            &declaration.requirement,
            &program.symbols,
            candidates
                .at_span(&program.symbols, declaration.requirement.span())
                .into_iter()
                .filter(|&symbol| {
                    program.symbols.symbol_source_is_selected(symbol)
                        && program
                            .trait_machine_signature(symbol)
                            .is_some_and(|(owner, _)| {
                                owner.is_boundary
                                    && program
                                        .trait_machine_signatures(owner)
                                        .iter()
                                        .any(|signature| signature.symbol == symbol)
                            })
                }),
        )
        .map_err(|reason| refuse(DriverRefusalKind::RetainedDeclarationMissing, reason))?;
        let (owner, _) = program.trait_machine_signature(selected).ok_or_else(|| {
            refuse(
                DriverRefusalKind::CapturedNativeIdentityMismatch,
                "lost its exact Product signature",
            )
        })?;
        let sources = program.symbols.source_map().ok_or_else(|| {
            refuse(
                DriverRefusalKind::CapturedNativeIdentityMismatch,
                "has no receiving Product source custody",
            )
        })?;
        let supplier = declaration.source.producer.package;
        let dependency = declaration
            .source
            .requirement_path
            .split_once("::")
            .and_then(|(alias, _)| {
                sources
                    .product_dependency_target(supplier, alias)
                    .map(|package| (alias, package))
            });
        if dependency.map(|(alias, _)| alias) != declaration.dependency_alias.as_deref() {
            return Err(refuse(
                DriverRefusalKind::CapturedNativeScopeInvalid,
                "changed its original direct Product dependency scope",
            ));
        }
        let target = dependency.map_or(supplier, |(_, package)| package);
        // Rejoin has authenticated the complete source and declaration above.
        // Public toolchain Product declarations have no ordinary package owner;
        // they remain visible without inventing a dependency or package identity.
        let source = declaration.requirement.source();
        let public_toolchain_product = dependency.is_none()
            && owner.is_public
            && source.origin == source_admission::SourceOrigin::Toolchain
            && source.resolution_stratum == source_admission::SourceResolutionStratum::Base
            && source.dependency_scope == source_provenance::DependencyScope::Product;
        if !(program.symbols.symbol_product_package_identity(selected) == Some(target)
            || public_toolchain_product)
            || dependency.is_some() && !owner.is_public
            || source.dependency_scope != source_provenance::DependencyScope::Product
        {
            return Err(refuse(
                DriverRefusalKind::CapturedNativeScopeInvalid,
                "is not visible under its original Product package and temporal scope",
            ));
        }
        let application = declaration
            .application
            .as_ref()
            .map(|application| {
                retained_application::prepare(
                    application,
                    typed,
                    ProductOperandRole::Requirement,
                    selected,
                    &declaration.source.requirement_path,
                    source_provenance::DependencyScope::Product,
                )
                .map_err(|error| vec![error])
            })
            .transpose()?;
        let requirement = application.map_or(selected, |handle| {
            typed.product_operand_applications.get(handle).declaration
        });
        let program = &*typed;
        let (subject, requirement) = requirement_owner(program, requirement)
            .map_err(|reason| refuse(DriverRefusalKind::CapturedNativeIdentityMismatch, &reason))?;
        let (owner, signature) = program
            .trait_machine_signature(requirement)
            .ok_or_else(|| {
                refuse(
                    DriverRefusalKind::CapturedNativeIdentityMismatch,
                    "lost its exact Product signature",
                )
            })?;
        if program.trait_requirement_callable_identity_text(owner, signature)
            != declaration.requirement_identity
        {
            return Err(refuse(
                DriverRefusalKind::CapturedNativeIdentityMismatch,
                "changed its saved requirement ID",
            ));
        }
        resolved.push(Some((subject, requirement, application)));
    }
    let program = &*typed;
    let mut selections = Vec::with_capacity(intents.len());
    for intent in intents {
        let declaration = declarations
            .get(intent.declaration as usize)
            .ok_or_else(|| {
                vec![
                    Diagnostic::error("captured native effect lost its declared source occurrence")
                        .with_refusal_kind(DriverRefusalKind::BuildRequestOccurrenceMissing),
                ]
            })?;
        let Some((subject, requirement, application)) = resolved[intent.declaration as usize]
        else {
            continue;
        };
        let span = program
            .symbols
            .symbol_provenance_source_span(requirement)
            .ok_or_else(|| {
                vec![
                    Diagnostic::error(
                        "captured native requirement lost its checked Product source",
                    )
                    .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid),
                ]
            })?;
        if let semantic_vocabulary::NativeBindingLocator::FunctionField(binding) = &intent.locator {
            crate::source_state::native_locators::validate_function_field_binding(
                program,
                requirement,
                declaration.source.producer.package,
                binding,
            )
            .map_err(|reason| {
                vec![
                    Diagnostic::error(reason)
                        .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
                        .with_source_span(span),
                ]
            })?;
        }
        selections.push(NativeBindingSelection {
            application: application.map(provider_choice_inputs::application_id),
            subject,
            requirement,
            requirement_identity: declaration.requirement_identity.clone(),
            service_declaration: declaration.service_declaration,
            target: intent.target,
            locator: intent.locator.clone(),
            producer: declaration.source.producer.clone(),
            supplier_package: declaration.source.producer.package,
            source_occurrence_digest: declaration.source.source_occurrence_digest,
            source_span: span,
        });
    }
    Ok(selections)
}

#[cfg(test)]
mod tests;
