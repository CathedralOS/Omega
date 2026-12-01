//! Retain the restrictions the Build actually selected. Each evaluated enum
//! case or boundary-service operand is authenticated against its original Build
//! call and author before entering the canonical exclusion set.
use super::declaration_lookup::authored_requests::{AuthoredRequests, has_operation, refusal};
use crate::declaration_selection::{
    BuildOperation, ExclusionVocabulary, ExecutedEnumExclusion, ExecutedProductSelection,
    ProductDeclarationRequest, ProductOperandRole,
};
use build_model::behavior_exclusions::{AuthoredBehaviorExclusion, AuthoredBehaviorExclusionKind};
use diagnostics::{Diagnostic, DriverRefusalKind};
use semantic_vocabulary::{CrashCause, TerminalAuthorityClass};
use source_provenance::DependencyScope;
use std::sync::Arc;
use symbols::SymbolHandle;
use typed_trees::TypedTrees;
use typed_trees::expression::BuildSelectionRequest;
use typed_trees::product_operand::{
    ProductDeclarationLookup, ProductRequestAuthors, visit_build_selection_occurrences,
};

pub(in super::super) fn admit(
    typed: &TypedTrees,
    activation: Option<SymbolHandle>,
    declared: &[Arc<ProductDeclarationRequest>],
    executed: &[ExecutedProductSelection],
    enums: &[ExecutedEnumExclusion],
) -> Result<Vec<AuthoredBehaviorExclusion>, Vec<Diagnostic>> {
    let mut exclusions = admit_service_exclusions(typed, activation, declared, executed)?;
    let Some(first) = enums.first() else {
        return Ok(exclusions);
    };
    if activation.is_none_or(|machine| {
        typed.machine_by_symbol(machine).is_none()
            || !typed
                .symbols
                .symbol_is_in_dependency_scope(machine, DependencyScope::Build)
    }) {
        return Err(vec![
            Diagnostic::error("behavior exclusion has no authoritative Build activation")
                .with_refusal_kind(DriverRefusalKind::BuildRequestActivationMissing)
                .with_source_span(first.request.source_span),
        ]);
    }
    let authors = ProductRequestAuthors::new(typed);
    let mut occurrences = Vec::new();
    let machines = typed.machines().into_iter().filter(|machine| {
        typed.symbols.symbol_is_in_dependency_scope(
            typed.symbols.authored_origin(machine.symbol),
            DependencyScope::Build,
        )
    });
    visit_build_selection_occurrences(typed, machines, |machine, _, _, request| {
        if let BuildSelectionRequest::Exclusion(request) = request {
            occurrences.push((
                typed.symbols.authored_origin(machine),
                typed.symbols.rejoin_product_occurrence(request.source_span),
                request.vocabulary,
            ));
        }
    });
    for event in enums {
        let span = typed
            .symbols
            .rejoin_product_occurrence(event.request.source_span);
        let refuse = |kind: DriverRefusalKind, reason: String| {
            vec![
                Diagnostic::error(reason)
                    .with_refusal_kind(kind)
                    .with_source_span(span),
            ]
        };
        let author = authors
            .resolve(event.selecting_machine)
            .map_err(|reason| refuse(DriverRefusalKind::BuildRequestAuthorInvalid, reason))?;
        if !typed
            .symbols
            .symbol_is_in_dependency_scope(author, DependencyScope::Build)
            || !occurrences.contains(&(author, span, event.request.vocabulary))
        {
            return Err(refuse(
                DriverRefusalKind::BuildRequestOccurrenceMissing,
                "executed behavior exclusion has no matching call in its Build author".into(),
            ));
        }
        let kind =
            evaluated_case(typed, event.request.vocabulary, event.code).map_err(|reason| {
                refuse(
                    DriverRefusalKind::BuildRequestOperandInvalid,
                    reason.to_owned(),
                )
            })?;
        let selection = AuthoredBehaviorExclusion {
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

fn admit_service_exclusions(
    typed: &TypedTrees,
    activation: Option<SymbolHandle>,
    declared: &[Arc<ProductDeclarationRequest>],
    executed: &[ExecutedProductSelection],
) -> Result<Vec<AuthoredBehaviorExclusion>, Vec<Diagnostic>> {
    if !has_operation(declared, executed, BuildOperation::ServiceExclusion) {
        return Ok(Vec::new());
    }
    let authored = AuthoredRequests::new(typed, declared, BuildOperation::ServiceExclusion)?;
    let declarations = ProductDeclarationLookup::new(typed, &[ProductOperandRole::BoundarySubject]);
    // Every authored `Build::exclude_service` must name one exact visible
    // boundary trait, even if a branch does not execute it; only executed calls
    // enter the product's active exclusion set.
    let resolved = authored
        .rows()
        .iter()
        .map(|row| excluded_service(typed, &declarations, row.request))
        .collect::<Result<Vec<_>, _>>()?;
    let mut exclusions = Vec::new();
    for event in executed
        .iter()
        .filter(|event| event.request.operation == BuildOperation::ServiceExclusion)
    {
        if event.target.is_some() || event.composition.is_some() {
            return Err(refusal(
                &event.request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                "service exclusion does not accept target or composition arguments",
            ));
        }
        let (index, author, _) = authored.execution(activation, event)?;
        let (service_symbol, identity, name) = &resolved[index];
        let selection = AuthoredBehaviorExclusion {
            kind: AuthoredBehaviorExclusionKind::Service {
                identity: identity.clone(),
                name: name.clone(),
                service_symbol: *service_symbol,
            },
            selecting_machine: author,
            source_span: typed
                .symbols
                .rejoin_product_occurrence(event.request.source_span),
        };
        if !exclusions.contains(&selection) {
            exclusions.push(selection);
        }
    }
    Ok(exclusions)
}

fn excluded_service(
    typed: &TypedTrees,
    declarations: &ProductDeclarationLookup<'_>,
    request: &ProductDeclarationRequest,
) -> Result<(SymbolHandle, String, String), Vec<Diagnostic>> {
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
    let declaration = if operand.application.is_none() {
        declarations
            .resolve(
                &operand.path,
                operand.source_span,
                ProductOperandRole::BoundarySubject,
            )
            .and_then(|symbol| typed.trait_definition_by_symbol(symbol))
            .filter(|declaration| {
                declaration.is_boundary
                    && declaration.lifetime_parameters.is_empty()
                    && typed.trait_type_parameters(declaration).is_empty()
            })
    } else {
        None
    };
    let Some(declaration) = declaration else {
        return Err(refusal(
            request,
            DriverRefusalKind::BuildRequestOperandInvalid,
            format!(
                "service exclusion operand `{}` must name one visible boundary trait declaration",
                operand.path
            ),
        ));
    };
    let scope =
        crate::source_state::trait_definition::AppliedTraitScope::abstract_scope(declaration);
    let identity = scope
        .portable_application_identity(typed)
        .and_then(|identity| typed.type_identity_text(identity))
        .filter(|identity| !identity.is_empty())
        .ok_or_else(|| {
            refusal(
                request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                "excluded service has no complete exact application identity",
            )
        })?;
    Ok((
        declaration.symbol,
        identity,
        declaration.name.as_str().to_owned(),
    ))
}

fn evaluated_case(
    typed: &TypedTrees,
    vocabulary: ExclusionVocabulary,
    code: u64,
) -> Result<AuthoredBehaviorExclusionKind, &'static str> {
    let index = usize::try_from(code).map_err(|_| "behavior exclusion case is out of range")?;
    let name = vocabulary
        .cases()
        .get(index)
        .ok_or("behavior exclusion case is out of range")?;
    let type_name = vocabulary.type_name();
    let definitions = typed.data_definitions();
    let mut enums = typed
        .data_definition_positions_for_name(type_name)
        .into_iter()
        .filter_map(|position| definitions.get(position as usize))
        .filter(|declaration| {
            typed.is_exact_toolchain_build_prelude_data(declaration.symbol, type_name)
        });
    let declaration = enums
        .next()
        .filter(|_| enums.next().is_none())
        .ok_or("behavior exclusion requires one exact toolchain enum declaration")?;
    let mut variants = typed
        .data_members(declaration)
        .iter()
        .filter_map(|member| member.as_variant())
        .filter(|variant| variant.name.as_str() == *name);
    let variant = variants
        .next()
        .filter(|_| variants.next().is_none())
        .ok_or("behavior exclusion requires one exact toolchain case")?;
    if typed.symbols.get(variant.symbol).parent != declaration.symbol
        || !typed.data_payload_fields(variant).is_empty()
    {
        return Err("behavior exclusion requires a payload-free case of the toolchain enum");
    }
    let case_symbol = variant.symbol;
    Ok(match vocabulary {
        ExclusionVocabulary::CrashCause => {
            let cause = match *name {
                "Trap" => CrashCause::Trap,
                "Abort" => CrashCause::Abort,
                _ => return Err("unsupported Build crash cause"),
            };
            AuthoredBehaviorExclusionKind::CrashCause { cause, case_symbol }
        }
        ExclusionVocabulary::PhysicalAuthorityClass => {
            let class = TerminalAuthorityClass::ALL
                .get(index)
                .copied()
                .ok_or("unsupported physical authority class")?;
            AuthoredBehaviorExclusionKind::PhysicalAuthorityClass { class, case_symbol }
        }
    })
}
