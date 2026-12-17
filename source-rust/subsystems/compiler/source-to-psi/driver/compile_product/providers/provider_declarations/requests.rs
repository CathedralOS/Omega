//! Join completed Build choices to the source requests that authorized them.
//! Targets and composition come from execution; source supplies the exact slot,
//! provider, and lexical author. Nothing here executes or accepts a provider body.

#[cfg(feature = "legacy-typed-trees")]
use super::form;
use super::record::{SideTableProviderSelection, resolve_provider_operand_in_syntax};
use super::{ProviderPlanningContext, ProviderSelection, ProviderSelectionIdentity, identity};
#[cfg(feature = "legacy-typed-trees")]
use crate::compile_product::declaration_lookup::authored_requests::AuthoredRequests;
use crate::compile_product::declaration_lookup::authored_requests::{
    SideTableAuthoredRequests, refusal,
};
use crate::declaration_selection::BuildOperation;
use crate::declaration_selection::ExecutedProductSelection;
use crate::declaration_selection::ProductDeclarationOperand;
use crate::declaration_selection::ProductDeclarationRequest;
use crate::declaration_selection::ProductOperandRole;
use crate::declaration_selection::product_operands::ProductStaticEnvironment;
use crate::source_state::product_operand::ProductDeclarationLookup;
use diagnostics::{Diagnostic, DriverRefusalKind};
use std::sync::Arc;
use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
use symbols::SymbolHandle;
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};

/// Side-table counterpart of [`collect_product_provider_selections`]: joins
/// executed Build provider selections to their authored requests and resolves
/// slot/provider operands directly over frozen `SyntaxTrees` + `ResolvedSideTable`
/// + `SourceMap`, with zero `TypedTrees` dependency.
#[allow(clippy::too_many_arguments)]
pub fn collect_product_provider_selections_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    activation: Option<SymbolId>,
    declared: &[Arc<ProductDeclarationRequest>],
    executed: &[ExecutedProductSelection],
    operation: BuildOperation,
) -> Result<Vec<SideTableProviderSelection>, Vec<Diagnostic>> {
    if !declared
        .iter()
        .any(|request| request.operation == operation)
        && !executed
            .iter()
            .any(|event| event.request.operation == operation)
    {
        return Ok(Vec::new());
    }
    let authored = SideTableAuthoredRequests::new_from_side_tables(
        syntax,
        dense_index,
        resolved,
        sources,
        declared,
        operation,
    )?;
    let resolve_request = |request: &ProductDeclarationRequest,
                           target: Option<
        semantic_vocabulary::source_selections::ProductTarget,
    >|
     -> Result<SideTableProviderSelection, Vec<Diagnostic>> {
        request.validate_shape().map_err(|reason| {
            refusal(
                request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                reason,
            )
        })?;
        let [subject_operand, provider_operand] = request.operands.as_ref() else {
            return Err(refusal(
                request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                "provider selection requires one subject and one provider operand",
            ));
        };
        let Some(subject) = resolve_provider_operand_in_syntax(
            syntax,
            dense_index,
            resolved,
            sources,
            &subject_operand.path,
            true,
        ) else {
            return Err(refusal(
                request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                format!(
                    "cannot select provider subject `{}` here; it must name one visible boundary trait",
                    subject_operand.path
                ),
            ));
        };
        let Some(provider) = resolve_provider_operand_in_syntax(
            syntax,
            dense_index,
            resolved,
            sources,
            &provider_operand.path,
            false,
        ) else {
            return Err(refusal(
                request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                format!(
                    "cannot select provider operand `{}` here; it must name one visible provider declaration",
                    provider_operand.path
                ),
            ));
        };
        Ok(SideTableProviderSelection {
            subject,
            provider,
            target,
            source_span: request.source_span,
        })
    };
    for row in authored.rows() {
        resolve_request(row.request, None)?;
    }
    let mut selections = Vec::new();
    for event in executed
        .iter()
        .filter(|event| event.request.operation == operation)
    {
        if activation.is_none() {
            return Err(refusal(
                &event.request,
                DriverRefusalKind::BuildRequestActivationMissing,
                "provider selection has no authoritative Build activation",
            ));
        }
        let row = authored.lookup_executed(event)?;
        let selection = resolve_request(row.request, event.target)?;
        if !selections.contains(&selection) {
            selections.push(selection);
        }
    }
    Ok(selections)
}

struct Formation {
    /// `None` for a request authored inside a generic helper: each executed
    /// choice forms its own selection from the helper's arguments.
    selection: Option<ProviderSelection>,
}

/// One operand of a request as the declaration it names and, when it is
/// applied to static arguments, the application typed preparation formed
/// for it (`typed_trees::product_operand::formation::prepare_product_operand_application`).
struct Operand {
    identity: ProviderSelectionIdentity,
    /// The operand names a parameter of the generic helper that wrote it,
    /// and this reading has no environment: the request as authored.
    open: bool,
}

#[cfg(feature = "legacy-typed-trees")]
fn operand(
    context: ProviderPlanningContext<'_>,
    declarations: &ProductDeclarationLookup<'_>,
    request: &ProductDeclarationRequest,
    operand: &ProductDeclarationOperand,
    role: ProductOperandRole,
    author: SymbolHandle,
    environment: Option<&ProductStaticEnvironment>,
) -> Result<Operand, Vec<Diagnostic>> {
    let typed = context.typed;
    let symbol = declarations
        .resolve(&operand.path, operand.source_span, role)
        .ok_or_else(|| {
            refusal(
                request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                format!(
                    "cannot select provider operand `{}` here; it must name one visible declaration of the required kind",
                    operand.path,
                ),
            )
        })?;
    let mut identity = identity(context, symbol, &operand.path);
    if operand.application.is_none() {
        return Ok(Operand {
            identity,
            open: false,
        });
    }
    let Some(application) = typed.prepared_product_operand(operand, environment, author, role)
    else {
        // Only the authored request of a generic helper is read without
        // its application: an executed choice always has one.
        return if environment.is_none() {
            Ok(Operand {
                identity,
                open: true,
            })
        } else {
            Err(refusal(
                request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                "executed provider choice lost the application of its operand",
            ))
        };
    };
    let text = typed
        .product_operand_application_identity(application)
        .map_err(|reason| {
            refusal(
                request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                reason,
            )
        })?;
    identity.application = super::application_id(application);
    identity.applied = text.is_some();
    identity.application_identity = text;
    Ok(Operand {
        identity,
        open: false,
    })
}

/// The selection a request describes under `environment`, or `None` for a
/// request authored inside a generic helper and read without the helper's
/// arguments: its operands name no application yet.
#[cfg(feature = "legacy-typed-trees")]
fn formation(
    context: ProviderPlanningContext<'_>,
    declarations: &ProductDeclarationLookup<'_>,
    request: &ProductDeclarationRequest,
    author: SymbolHandle,
    environment: Option<&ProductStaticEnvironment>,
) -> Result<Option<ProviderSelection>, Vec<Diagnostic>> {
    request.validate_shape().map_err(|reason| {
        refusal(
            request,
            DriverRefusalKind::BuildRequestOperandInvalid,
            reason,
        )
    })?;
    let [slot, provider] = request.operands.as_ref() else {
        return Err(refusal(
            request,
            DriverRefusalKind::BuildRequestOperandInvalid,
            "provider request needs an exact slot and provider",
        ));
    };
    let slot = operand(
        context,
        declarations,
        request,
        slot,
        ProductOperandRole::BoundarySubject,
        author,
        environment,
    )?;
    let provider = operand(
        context,
        declarations,
        request,
        provider,
        ProductOperandRole::Provider,
        author,
        environment,
    )?;
    if slot.open || provider.open {
        return Ok(None);
    }
    let span = context
        .typed
        .symbols
        .rejoin_product_occurrence(request.source_span);
    let origin = crate::compile_product::declaration_lookup::capture_build_selection_origin(
        &context.typed.symbols,
        author,
        author,
        span,
        None,
    )
    .map_err(|reason| {
        refusal(
            request,
            DriverRefusalKind::BuildRequestOperandInvalid,
            reason,
        )
    })?;
    form(
        context,
        slot.identity,
        provider.identity,
        origin,
        None,
        Default::default(),
    )
    .map(Some)
    .map_err(|diagnostic| vec![diagnostic.with_source_span(request.source_span)])
}

#[cfg(feature = "legacy-typed-trees")]
pub fn collect_product_provider_selections(
    context: ProviderPlanningContext<'_>,
    activation: Option<SymbolHandle>,
    declared: &[Arc<ProductDeclarationRequest>],
    executed: &[ExecutedProductSelection],
) -> Result<Vec<ProviderSelection>, Vec<Diagnostic>> {
    collect_provider_records(
        context,
        activation,
        declared,
        executed,
        BuildOperation::ProviderSelection,
    )
}

/// Export and local dispatch name the same kind of closed satisfaction. Keep
/// their executed authorizations separate: exporting a provider never selects
/// it for bare calls in the supplier.
#[cfg(feature = "legacy-typed-trees")]
pub(crate) fn collect_provider_records(
    context: ProviderPlanningContext<'_>,
    activation: Option<SymbolHandle>,
    declared: &[Arc<ProductDeclarationRequest>],
    executed: &[ExecutedProductSelection],
    operation: BuildOperation,
) -> Result<Vec<ProviderSelection>, Vec<Diagnostic>> {
    let has_declared = declared
        .iter()
        .any(|request| request.operation == operation);
    let mut events = executed
        .iter()
        .enumerate()
        .filter(|(_, event)| event.request.operation == operation)
        .peekable();
    if !has_declared && events.peek().is_none() {
        return Ok(Vec::new());
    }
    let typed = context.typed;
    let declarations = ProductDeclarationLookup::new(
        typed,
        &[
            ProductOperandRole::BoundarySubject,
            ProductOperandRole::Provider,
        ],
    );
    let authored = AuthoredRequests::new(typed, declared, operation)?;
    let mut formations = Vec::with_capacity(authored.rows().len());
    // Unexecuted requests still have to name valid declarations.
    for row in authored.rows() {
        formations.push(Formation {
            selection: formation(context, &declarations, row.request, row.author, None)?,
        });
    }
    let mut selections: Vec<ProviderSelection> = Vec::new();
    for (ordinal, event) in events {
        let request = &event.request;
        let (index, author, activation) = authored.execution(activation, event)?;
        let formation = &formations[index];
        // A choice whose operands are applied is formed from what this
        // execution gave the helper that made it: two calls of one helper
        // share the authored request and differ in their arguments.
        let applied = request
            .operands
            .iter()
            .any(|operand| operand.application.is_some());
        let formed = if applied {
            self::formation(
                context,
                &declarations,
                request,
                author,
                event.static_environment.as_deref(),
            )?
        } else {
            formation.selection.clone()
        };
        let mut selection = formed.ok_or_else(|| {
            refusal(
                request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                "executed provider choice names a helper parameter with no value",
            )
        })?;
        selection.target = event.target;
        if operation == BuildOperation::ProviderSelection {
            selection.composition_mode = event.composition.ok_or_else(|| {
                refusal(
                    request,
                    DriverRefusalKind::BuildRequestOperandInvalid,
                    "executed provider choice lost its evaluated composition mode",
                )
            })?;
        } else if event.composition.is_some()
            || event.target.is_some()
            || event.test_group.is_some()
        {
            return Err(refusal(
                request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                "a supplier export does not choose its receiver or target",
            ));
        }
        let span = typed.symbols.rejoin_product_occurrence(request.source_span);
        selection.origin =
            crate::compile_product::declaration_lookup::capture_build_selection_origin(
                &typed.symbols,
                activation,
                author,
                span,
                Some(u64::try_from(ordinal).map_err(|_| {
                    refusal(
                        request,
                        DriverRefusalKind::BuildRequestOperandInvalid,
                        "provider event ordinal exceeds its representation",
                    )
                })?),
            )
            .map_err(|reason| {
                refusal(
                    request,
                    DriverRefusalKind::BuildRequestOperandInvalid,
                    reason,
                )
            })?;
        // Preserve every choice and its order. Provider planning owns overlap,
        // composition, and complete coverage against the selected schemas.
        selections.push(selection);
    }
    Ok(selections)
}
