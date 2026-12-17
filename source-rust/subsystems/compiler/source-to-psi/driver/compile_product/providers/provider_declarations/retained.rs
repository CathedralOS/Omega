//! A package saves the source, span and identity of each declaration selected by
//! Build. The receiving compiler finds those declarations among its own symbols
//! and checks the selection again.
//!
//! If the selection has static arguments, the package also saves their expressions
//! and where their names were declared. The receiver forms the application again
//! and requires the same identity.

#[cfg(feature = "legacy-typed-trees")]
use super::form;
use super::record::SideTableProviderSelection;
use super::{
    ProviderPlanningContext, ProviderSelection, ProviderSelectionIdentity,
    ProviderSelectionSubject, identity,
};
use crate::compile_product::retained_application;
use crate::declaration_selection::ProductOperandRole;
#[cfg(feature = "legacy-typed-trees")]
use crate::source_state::TypedTrees;
use diagnostics::{Diagnostic, DriverRefusalKind};
use retained_product_selections::{
    RetainedOperatorCoordinate, RetainedOperatorFamily, RetainedProductApplication,
    RetainedProviderSelection, RetainedProviderSubject,
};
use source_admission::RetainedDeclaration;
use symbol_resolved_trees::side_table::ResolvedSideTable;
use symbols::SymbolHandle;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};

/// Side-table counterpart of [`rejoin_provider_defaults`]: rejoins retained
/// dependency default provider selections directly over frozen `SyntaxTrees` +
/// `ResolvedSideTable` + `SourceMap`, with zero `TypedTrees` dependency.
pub fn rejoin_provider_defaults_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    retained: &[RetainedProviderSelection],
) -> Result<Vec<SideTableProviderSelection>, Vec<Diagnostic>> {
    rejoin_in_scope_from_side_tables(
        syntax,
        dense_index,
        resolved,
        sources,
        retained,
        source_provenance::DependencyScope::Product,
        false,
    )
}

/// Side-table counterpart of [`rejoin_in_scope`]: rejoins retained provider
/// selections in `scope` directly over frozen `SyntaxTrees` +
/// `ResolvedSideTable` + `SourceMap`. When `defaults` is `true`, entries whose
/// subject source file is not loaded in `scope` are skipped; otherwise every
/// retained entry must resolve cleanly and re-anchor any retained applications.
#[allow(dead_code)]
pub(crate) fn rejoin_in_scope_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    retained: &[RetainedProviderSelection],
    scope: source_provenance::DependencyScope,
    defaults: bool,
) -> Result<Vec<SideTableProviderSelection>, Vec<Diagnostic>> {
    if retained.is_empty() {
        return Ok(Vec::new());
    }
    let mut rejoined = Vec::with_capacity(if defaults { 0 } else { retained.len() });
    for entry in retained {
        if defaults {
            let loaded = entry.subject.declarations().any(|member| {
                sources
                    .selected_files()
                    .any(|file| file.dependency_scope == scope && file.path == member.source().path)
            });
            if !loaded {
                continue;
            }
        }
        let subject_path = match &entry.subject {
            RetainedProviderSubject::Declaration {
                identity,
                application,
                ..
            } => {
                if let Some(application) = application {
                    retained_application::reanchor_retained_application_for_receiving_sources(
                        application,
                        sources,
                        identity,
                        scope,
                    )
                    .map_err(|diagnostic| vec![diagnostic])?;
                }
                identity.as_str()
            }
            RetainedProviderSubject::OperatorFamily(family) => family.canonical_path.as_str(),
        };
        if let Some(application) = &entry.provider_application {
            retained_application::reanchor_retained_application_for_receiving_sources(
                application,
                sources,
                &entry.provider_identity,
                scope,
            )
            .map_err(|diagnostic| vec![diagnostic])?;
        }
        let Some(subject) = super::record::resolve_provider_operand_in_scope(
            syntax,
            dense_index,
            resolved,
            sources,
            scope,
            subject_path,
            true,
        ) else {
            return Err(vec![
                Diagnostic::error(format!(
                    "retained default provider subject `{subject_path}` is absent from {:?} sources",
                    scope
                ))
                .with_refusal_kind(DriverRefusalKind::RetainedDeclarationMissing),
            ]);
        };
        let Some(provider) = super::record::resolve_provider_operand_in_scope(
            syntax,
            dense_index,
            resolved,
            sources,
            scope,
            &entry.provider_identity,
            false,
        ) else {
            return Err(vec![
                Diagnostic::error(format!(
                    "retained default provider `{}` is absent from {:?} sources",
                    entry.provider_identity, scope
                ))
                .with_refusal_kind(DriverRefusalKind::RetainedDeclarationMissing),
            ]);
        };
        rejoined.push(SideTableProviderSelection {
            subject,
            provider,
            target: entry.target,
            source_span: source_text::SourceSpan::default(),
        });
    }
    Ok(rejoined)
}

/// Side-table counterpart of [`capture_provider_selection`]: captures a
/// [`SideTableProviderSelection`] (and optional static operand application
/// graphs) into a [`RetainedProviderSelection`] directly over frozen
/// `SyntaxTrees` + `ResolvedSideTable` + `SourceMap`, with zero `TypedTrees`.
#[allow(dead_code, clippy::too_many_arguments)]
pub(crate) fn capture_provider_selection_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    scope: source_provenance::DependencyScope,
    selection: &SideTableProviderSelection,
    subject_application: Option<(
        crate::declaration_selection::product_operands::ProductStaticOperandGraph,
        String,
    )>,
    provider_application: Option<(
        crate::declaration_selection::product_operands::ProductStaticOperandGraph,
        String,
    )>,
    composition_mode: super::CompositionMode,
    origin: crate::declaration_selection::BuildSelectionOrigin,
) -> Result<RetainedProviderSelection, String> {
    let anchor = |symbol: symbol_resolved_trees::side_table::SymbolId,
                  label: &str|
     -> Result<RetainedDeclaration, String> {
        let Some((handle, span)) =
            super::record::item_in_scope(syntax, dense_index, resolved, sources, scope, symbol)
        else {
            return Err(format!(
                "provider selection `{label}` lost its declaration in {:?} sources",
                scope
            ));
        };
        let file = sources
            .get(span.source_id)
            .ok_or_else(|| format!("provider selection `{label}` lost its source file"))?;
        let kind = match syntax.root_item(handle) {
            syntax_trees::item::Item::Trait(_) => symbols::SymbolKind::Trait,
            syntax_trees::item::Item::Conformance(_) => symbols::SymbolKind::Conformance,
            syntax_trees::item::Item::Machine(_) => symbols::SymbolKind::Machine,
            syntax_trees::item::Item::Const(_) => symbols::SymbolKind::Const,
            syntax_trees::item::Item::Data(_) => symbols::SymbolKind::Data,
            _ => {
                return Err(format!(
                    "provider selection `{label}` does not name a retainable declaration"
                ));
            }
        };
        RetainedDeclaration::from_retained_parts(file.clone(), span.span, kind)
            .map_err(str::to_owned)
    };
    let subject_anchor = anchor(selection.subject.symbol, &selection.subject.path)?;
    let provider_anchor = anchor(selection.provider.symbol, &selection.provider.path)?;
    let captured_subject_app = subject_application
        .map(|(graph, identity)| {
            retained_application::capture_from_side_tables(graph, sources, identity)
        })
        .transpose()?;
    let captured_provider_app = provider_application
        .map(|(graph, identity)| {
            retained_application::capture_from_side_tables(graph, sources, identity)
        })
        .transpose()?;
    Ok(RetainedProviderSelection {
        subject: RetainedProviderSubject::Declaration {
            declaration: subject_anchor,
            identity: selection.subject.path.clone(),
            application: captured_subject_app,
        },
        provider: provider_anchor,
        record_constants: Vec::new(),
        provider_identity: selection.provider.path.clone(),
        provider_application: captured_provider_app,
        target: selection.target,
        composition_mode,
        origin,
    })
}

#[cfg(feature = "legacy-typed-trees")]
/// The closed application `identity` carries, as a consumer can form it
/// again; `None` for a declaration that applies nothing.
fn captured(
    typed: &TypedTrees,
    identity: &ProviderSelectionIdentity,
) -> Result<Option<RetainedProductApplication>, String> {
    let Some(text) = &identity.application_identity else {
        return if identity.applied {
            Err("an applied provider choice has no application identity".to_owned())
        } else {
            Ok(None)
        };
    };
    retained_application::capture(
        typed,
        super::source_application(identity.application),
        text.clone(),
    )
    .map(Some)
}

#[cfg(feature = "legacy-typed-trees")]
/// Forms a retained application again among `program`'s declarations and
/// returns it with the identity it has here.
///
/// The graph's declaration anchors are positions in the supplier's sources.
/// Each is moved to the same position of the same file as this program
/// numbers it; an anchor in a file this program did not load names nothing
/// here, and the application is refused.
fn applied(
    program: &mut TypedTrees,
    retained: &RetainedProductApplication,
    role: ProductOperandRole,
    declaration: SymbolHandle,
    selected: &mut ProviderSelectionIdentity,
    scope: source_provenance::DependencyScope,
) -> Result<(), Diagnostic> {
    selected.application = super::application_id(retained_application::prepare(
        retained,
        program,
        role,
        declaration,
        &selected.authored_path,
        scope,
    )?);
    selected.applied = true;
    selected.application_identity = Some(retained.identity.clone());
    Ok(())
}

#[cfg(feature = "legacy-typed-trees")]
/// A dependency may supply defaults for declarations outside this Product's source closure.
/// Resolve each loaded subject and its provider against the receiving declarations.
pub(crate) fn rejoin_provider_defaults(
    typed: &mut TypedTrees,
    retained: &[RetainedProviderSelection],
) -> Result<Vec<ProviderSelection>, Vec<Diagnostic>> {
    rejoin_in_scope(
        typed,
        retained,
        source_provenance::DependencyScope::Product,
        true,
    )
}

#[cfg(feature = "legacy-typed-trees")]
/// A dependency may publish defaults for schemas the receiver never loaded.
/// Explicit choices must rejoin their designated declarations.
pub(crate) fn rejoin_in_scope(
    typed: &mut TypedTrees,
    retained: &[RetainedProviderSelection],
    scope: source_provenance::DependencyScope,
    defaults: bool,
) -> Result<Vec<ProviderSelection>, Vec<Diagnostic>> {
    if retained.is_empty() {
        return Ok(Vec::new());
    }
    let mut candidates = crate::source_symbols::SourceSpanCandidates::default();
    let mut selections = Vec::with_capacity(if defaults { 0 } else { retained.len() });
    for choice in retained {
        if defaults {
            let sources = typed.symbols.source_map();
            let loaded = sources.as_ref().is_some_and(|sources| {
                choice.subject.declarations().any(|member| {
                    sources.selected_files().any(|file| {
                        file.dependency_scope == scope && file.path == member.source().path
                    })
                })
            });
            if !loaded {
                continue;
            }
        }
        let selection = rejoin_provider_selection(choice, typed, scope, &mut candidates)
            .map_err(|error| vec![error])?;
        selections.push(selection);
    }
    Ok(selections)
}

#[cfg(feature = "legacy-typed-trees")]
/// Record the exact source declarations and closed arguments selected by Build.
pub(crate) fn capture_provider_selection(
    typed: &TypedTrees,
    selection: &ProviderSelection,
) -> Result<RetainedProviderSelection, String> {
    let provider = &selection.provider_type;
    // Each compiler run assigns its own source IDs. Keep the declaration in package coordinates.
    let anchor = |symbol| {
        let selected = crate::source_symbols::retain_declaration(&typed.symbols, symbol)?;
        RetainedDeclaration::from_retained_parts(
            selected.source().clone(),
            selected.span(),
            selected.kind(),
        )
    };
    let subject = match &selection.subject {
        ProviderSelectionSubject::BoundaryTrait(identity)
        | ProviderSelectionSubject::BoundaryRequirement(identity) => {
            RetainedProviderSubject::Declaration {
                declaration: anchor(identity.symbol).map_err(str::to_owned)?,
                identity: typed.normalized_hermetic_symbol_identity(identity.symbol)?,
                application: captured(typed, identity)?,
            }
        }
        ProviderSelectionSubject::BoundaryOperatorFamily(family) => {
            let first = family
                .coordinates()
                .first()
                .ok_or("selected operator family is empty")?;
            if !typed.symbols.symbols().nodes().is_valid(first.symbol) {
                return Err("selected operator family has a stale representative".into());
            }
            let context =
                ProviderPlanningContext::new(typed, source_provenance::DependencyScope::Product);
            let current = super::operator_family(
                context,
                identity(context, first.symbol, &family.authored_path),
            )
            .map_err(|error| error.message)?;
            if &current != family {
                return Err(
                    "selected operator family differs from its complete source roster".into(),
                );
            }
            let members = family
                .coordinates()
                .iter()
                .map(|member| {
                    Ok(RetainedOperatorCoordinate {
                        declaration: anchor(member.symbol)?,
                        requirement_identity: member.requirement_identity.clone(),
                        static_parameter_count: member.static_parameter_count,
                    })
                })
                .collect::<Result<Vec<_>, &'static str>>()?;
            RetainedProviderSubject::OperatorFamily(RetainedOperatorFamily::new(
                family.canonical_path.clone(),
                members,
            )?)
        }
    };
    let authored_provider = selection
        .record_constants
        .last()
        .copied()
        .filter(|&constant| {
            typed
                .const_declaration_by_symbol(constant)
                .is_some_and(|declaration| {
                    declaration.evaluated_record_conformance == provider.symbol
                })
        })
        .unwrap_or(provider.symbol);
    Ok(RetainedProviderSelection {
        subject,
        provider: anchor(authored_provider).map_err(str::to_owned)?,
        record_constants: selection
            .record_constants
            .iter()
            .copied()
            .map(anchor)
            .collect::<Result<_, _>>()?,
        provider_identity: typed.normalized_hermetic_symbol_identity(authored_provider)?,
        provider_application: captured(typed, provider)?,
        target: selection.target,
        composition_mode: selection.composition_mode,
        origin: selection.origin.clone(),
    })
}

#[cfg(feature = "legacy-typed-trees")]
/// Find the selection in the receiving program using its original source and identity.
fn rejoin_provider_selection(
    retained: &RetainedProviderSelection,
    program: &mut TypedTrees,
    scope: source_provenance::DependencyScope,
    candidates: &mut crate::source_symbols::SourceSpanCandidates,
) -> Result<ProviderSelection, Diagnostic> {
    let missing = |reason: &str| {
        Diagnostic::error(reason).with_refusal_kind(DriverRefusalKind::RetainedDeclarationMissing)
    };
    let anchor_in_scope = |program: &TypedTrees, anchor: &RetainedDeclaration| {
        let sources = program.symbols.source_map().ok_or_else(|| {
            Diagnostic::error("provider handoff needs the receiving source inventory")
                .with_refusal_kind(DriverRefusalKind::RetainedDeclarationMissing)
        })?;
        let file = retained_application::receiving_file(&sources, anchor.source(), scope)
            .ok_or_else(|| {
                Diagnostic::error(format!(
                    "provider declaration in `{}` is missing or changed in the receiving {:?} sources",
                    anchor.source().path.display(),
                    scope,
                ))
                .with_refusal_kind(DriverRefusalKind::RetainedDeclarationMissing)
            })?;
        Ok::<_, Diagnostic>(RetainedDeclaration::from_source_occurrence(
            file.clone(),
            anchor.span(),
            anchor.kind(),
        ))
    };
    let first_record_constant = if let Some(first) = retained.record_constants.first() {
        let constant = crate::source_symbols::rejoin_declaration(
            &anchor_in_scope(program, first)?,
            &program.symbols,
            candidates
                .at_span(&program.symbols, first.span())
                .into_iter()
                .filter(|&symbol| program.const_declaration_by_symbol(symbol).is_some()),
        )
        .map_err(missing)?;
        let mut rejoin_accounting =
            crate::compile_time_invocations::SourceCompletionAccounting::default();
        super::evaluate_computed_provider_constants(
            program,
            scope,
            &[constant],
            &mut rejoin_accounting,
        )
        .map_err(|mut errors| errors.remove(0))?;
        Some(constant)
    } else {
        None
    };
    let mut rejoined = |program: &TypedTrees, anchor: &RetainedDeclaration, expected: &str| {
        crate::source_symbols::rejoin_declaration(
            &anchor_in_scope(program, anchor)?,
            &program.symbols,
            candidates
                .at_span(&program.symbols, anchor.span())
                .into_iter()
                .filter(|symbol| {
                    program.symbols.get(*symbol).kind == anchor.kind()
                        && program
                            .normalized_hermetic_symbol_identity(*symbol)
                            .is_ok_and(|actual| actual == expected)
                }),
        )
        .map_err(missing)
    };
    let rejoined_provider = rejoined(program, &retained.provider, &retained.provider_identity)?;
    let provider = if retained.provider.kind() == symbols::SymbolKind::Const {
        program
            .const_declaration_by_symbol(rejoined_provider)
            .map(|declaration| declaration.evaluated_record_conformance)
            .filter(|symbol| symbol.is_valid())
            .ok_or_else(|| {
                Diagnostic::error("retained computed provider constant lost its checked record")
                    .with_refusal_kind(DriverRefusalKind::RetainedApplicationMismatch)
            })?
    } else {
        rejoined_provider
    };
    let named = |program: &TypedTrees, symbol| {
        let symbols = &program.symbols;
        let canonical_path = symbols.display_path(symbol, "::");
        ProviderSelectionIdentity {
            symbol,
            application: Default::default(),
            applied: false,
            application_identity: None,
            package: symbols.symbol_package_identity(symbol),
            authored_path: canonical_path.clone(),
            canonical_path,
        }
    };
    let subject_identity = match &retained.subject {
        RetainedProviderSubject::Declaration {
            declaration,
            identity,
            application,
        } => {
            let subject = rejoined(program, declaration, identity)?;
            let mut subject_identity = named(program, subject);
            if let Some(application) = application {
                applied(
                    program,
                    application,
                    ProductOperandRole::BoundarySubject,
                    subject,
                    &mut subject_identity,
                    scope,
                )?;
            }
            subject_identity
        }
        RetainedProviderSubject::OperatorFamily(family) => {
            let first = &family.coordinates()[0];
            let matching = candidates
                .at_span(&program.symbols, first.declaration.span())
                .into_iter()
                .filter(|&symbol| {
                    if let Some((owner, member)) = program.boundary_token_requirement(symbol) {
                        return program.trait_requirement_callable_identity_text(owner, member)
                            == first.requirement_identity;
                    }
                    crate::source_state::operator::declaration_by_symbol(program, symbol)
                        .filter(|operator| operator.is_boundary)
                        .is_some_and(|operator| {
                            let coordinate =
                                program.boundary_operator_requirement_callable_identity(operator);
                            coordinate.is_valid()
                                && program.callable_identity_text(coordinate)
                                    == first.requirement_identity
                        })
                });
            let symbol = crate::source_symbols::rejoin_declaration(
                &anchor_in_scope(program, &first.declaration)?,
                &program.symbols,
                matching,
            )
            .map_err(missing)?;
            named(program, symbol)
        }
    };
    let record = first_record_constant.unwrap_or(provider);
    let mut provider_identity = named(program, record);
    if let Some(application) = &retained.provider_application {
        applied(
            program,
            application,
            ProductOperandRole::Provider,
            provider,
            &mut provider_identity,
            scope,
        )?;
    }
    let selection = form(
        ProviderPlanningContext::new(program, scope),
        subject_identity,
        provider_identity,
        retained.origin.clone(),
        retained.target,
        retained.composition_mode,
    )?;
    if selection.provider_type.symbol != provider
        || selection.record_constants.len() != retained.record_constants.len()
    {
        return Err(Diagnostic::error(
            "internal compiler error: saved provider constant changed its selected record",
        )
        .with_refusal_kind(DriverRefusalKind::RetainedApplicationMismatch));
    }
    for (&actual, saved) in selection
        .record_constants
        .iter()
        .zip(&retained.record_constants)
    {
        crate::source_symbols::rejoin_declaration(
            &anchor_in_scope(program, saved)?,
            &program.symbols,
            [actual],
        )
        .map_err(missing)?;
    }
    match (&retained.subject, &selection.subject) {
        (
            RetainedProviderSubject::OperatorFamily(family),
            ProviderSelectionSubject::BoundaryOperatorFamily(current),
        ) => {
            if family.canonical_path != current.canonical_path
                || family.coordinates().len() != current.coordinates().len()
            {
                return Err(Diagnostic::error(
                    "internal compiler error: saved provider family changed its source list",
                )
                .with_refusal_kind(DriverRefusalKind::RetainedApplicationMismatch));
            }
            for (expected, actual) in family.coordinates().iter().zip(current.coordinates()) {
                crate::source_symbols::rejoin_declaration(
                    &anchor_in_scope(program, &expected.declaration)?,
                    &program.symbols,
                    [actual.symbol],
                )
                .map_err(missing)?;
                if expected.requirement_identity != actual.requirement_identity
                    || expected.static_parameter_count != actual.static_parameter_count
                {
                    return Err(Diagnostic::error(
                        "internal compiler error: saved provider family changed an overload or static argument count",
                    )
                    .with_refusal_kind(DriverRefusalKind::RetainedApplicationMismatch));
                }
            }
        }
        (
            RetainedProviderSubject::Declaration { .. },
            ProviderSelectionSubject::BoundaryTrait(_)
            | ProviderSelectionSubject::BoundaryRequirement(_),
        ) => {}
        _ => {
            return Err(Diagnostic::error(
                "internal compiler error: saved provider choice changed its declaration role",
            )
            .with_refusal_kind(DriverRefusalKind::RetainedApplicationMismatch));
        }
    }
    Ok(selection)
}
