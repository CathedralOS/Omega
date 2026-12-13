use crate::declaration_selection;
use crate::declaration_selection::BuildOperation;
use crate::declaration_selection::BuildSelectionRequest;
use crate::declaration_selection::ProductDeclarationOperand;
use crate::declaration_selection::ProductDeclarationRequest;
use crate::declaration_selection::ProductOperandRole;
use crate::expressions::expression::lower_static_machine_argument;
use crate::source_symbols::JoinedPath;
use diagnostics::Diagnostic;

pub(crate) struct Request {
    pub request: crate::source_state::expression::BuildSelectionRequest,
    pub inputs: Vec<crate::source_state::expression::BuildSelectionInput>,
}

/*
    `builder.tests.group<Requirement>()` is the testing facet's spelling of
    a designated Build registration (wiki/spec/build/testing.md). It shares
    the one designated-operand carrier with `Build::<operation><…>(builder)`:
    the `tests` facet becomes the one explicit argument and the Build
    prelude module the namespace, so typing, checking, execution and admission
    never see a second receiver-shaped route. A resolved user method keeps
    ordinary resolution; only the unresolved toolchain spelling with no
    ordinary arguments takes this route. The evaluator authenticates the
    activation's original tests facet when the registration executes and
    returns the checked mutable reference to that group's configuration.
*/
pub(crate) fn test_group_facet(
    source: &crate::source_resolved::SymbolResolvedTrees,
    expressions: &crate::source_resolved::expression::ExpressionTable,
    receiver: crate::source_resolved::expression::ExpressionHandle,
    target: symbols::SymbolHandle,
    name: &str,
    ordinary_count: usize,
) -> Option<symbols::SymbolHandle> {
    use crate::source_resolved::expression::ExpressionNode;
    if !BuildOperation::from_call_target(name).is_some_and(BuildOperation::uses_tests_facet)
        || target.is_valid()
        || ordinary_count != 0
        || !receiver.is_valid()
    {
        return None;
    }
    let facet = match expressions.expression(receiver) {
        ExpressionNode::Member(member) => {
            member.case_variant.is_none() && member.member.as_str() == "tests"
        }
        ExpressionNode::Name(path) => {
            path.members.count() >= 2
                && expressions
                    .name_path_members(path.members)
                    .last()
                    .is_some_and(|member| member.as_str() == "tests")
        }
        _ => false,
    };
    if !facet {
        return None;
    }
    source
        .symbols
        .find_top_level_by_name_and_kinds_from_source_matching(
            "Build",
            &[symbols::SymbolKind::Module],
            expressions.source_span(receiver),
            |namespace| source.symbols.is_build_prelude_symbol(namespace),
        )
}

pub(crate) fn request(
    source: &crate::source_resolved::SymbolResolvedTrees,
    typed: &mut crate::source_state::TypedTrees,
    exposure: Option<declaration_selection::AuthoredDeclarationSelectionExposure>,
    occurrences: &[crate::source_selections::AuthoredDeclarationSelectionOccurrenceId],
    namespace: symbols::SymbolHandle,
    target: symbols::SymbolHandle,
    name: &str,
    operands: &[crate::source_resolved::expression::StaticMachineArgument],
    ordinary_count: usize,
    evidence_count: usize,
    span: source_text::SourceSpan,
) -> Result<Option<Request>, Diagnostic> {
    // The Build prelude's operations live in its module `Build`, and
    // static normalization folds a module qualifier into the written
    // name. A designated operation has no declaration for that name to
    // resolve to, so its call arrives as `Build::bind_native` with no namespace
    // symbol at all. Read the qualifier back as the prelude module it
    // names, the same lookup the testing facet uses; any other qualifier
    // names no Build operation and stays an ordinary unresolved call.
    let (namespace, name) = match name.rsplit_once("::") {
        Some((qualifier, operation)) if !namespace.is_valid() && !target.is_valid() => (
            source
                .symbols
                .find_top_level_by_name_and_kinds_from_source_matching(
                    qualifier,
                    &[symbols::SymbolKind::Module],
                    span,
                    |namespace| source.symbols.is_build_prelude_symbol(namespace),
                )
                .unwrap_or_else(symbols::SymbolHandle::invalid),
            operation,
        ),
        _ => (namespace, name),
    };
    if target.is_valid() && source.symbols.is_build_prelude_symbol(target) {
        use crate::declaration_selection::EnumExclusionRequest;
        use crate::declaration_selection::ExclusionVocabulary;
        // The call resolved into the prelude, so the prelude machine it
        // calls names the operation. A call resolves to its callee's
        // entry state, whose parent is that machine. The written name
        // keeps its `Build::` qualifier here (only an unresolved call has
        // it folded away above), so matching the text never recognised
        // `Build::exclude_crash`: the Build ran it as the empty prelude
        // body and the Product never saw the exclusion.
        let callee = match source.symbols.get(target).kind {
            symbols::SymbolKind::State => source.symbols.get(target).parent,
            _ => target,
        };
        let vocabulary = match source.symbols.name(callee) {
            "exclude_crash" => Some(ExclusionVocabulary::CrashCause),
            "exclude_physical_authority" => Some(ExclusionVocabulary::PhysicalAuthorityClass),
            _ => None,
        };
        if let Some(vocabulary) = vocabulary {
            if ordinary_count != 2 || evidence_count != 0 || !operands.is_empty() {
                return Err(Diagnostic::error(
                    "behavior exclusion requires its mutable Build and one evaluated enum value",
                )
                .with_refusal_kind(diagnostics::TypingRefusalKind::BuildSelectionInvalid)
                .with_source_span(span));
            }
            return Ok(Some(Request {
                request: BuildSelectionRequest::Exclusion(EnumExclusionRequest {
                    source_span: span,
                    vocabulary,
                }),
                inputs: Vec::new(),
            }));
        }
    }
    let Some(operation) = BuildOperation::from_call_target(name)
        .filter(|operation| operation.has_designated_operands())
    else {
        return Ok(None);
    };
    if target.is_valid()
        || !namespace.is_valid()
        || !source.symbols.is_build_prelude_symbol(namespace)
        || source.symbols.get(namespace).kind != symbols::SymbolKind::Module
        || source.symbols.name(namespace) != "Build"
    {
        return Ok(None);
    }
    let operand_count_valid = if operation == BuildOperation::ProviderReadiness {
        operands.len() == 2
    } else {
        operation.product_operand_count_valid(operands.len())
    };
    if !operand_count_valid
        || evidence_count != 0
        || if matches!(
            operation,
            BuildOperation::NativeBinding | BuildOperation::NativeExport
        ) {
            ordinary_count != 3
        } else if operation == BuildOperation::ProviderSelection {
            !(1..=3).contains(&ordinary_count)
        } else {
            ordinary_count != 1
        }
    {
        return Err(Diagnostic::error(format!(
        "{} requires {} and {}",
        operation.authored_spelling(),
        match operation {
            BuildOperation::NativeBinding => "one exact requirement operand",
            BuildOperation::NativeExport => "one exact declaration operand",
            BuildOperation::EnableUnsafe | BuildOperation::ServiceExclusion
            | BuildOperation::ServiceAudit
            | BuildOperation::BoundaryAcceptance => "one bare declaration operand",
            BuildOperation::TestGroupRegistration => "one exact trait machine requirement and an optional adapter machine",
            BuildOperation::WireCompatibilityRequest =>
                "four schema declaration operands and compatibility facts",
            _ => "two bare declaration operands",
        },
        if matches!(
            operation,
            BuildOperation::NativeBinding | BuildOperation::NativeExport
        ) {
            "its explicit mutable Build, catalog target and owned native locator arguments"
        } else if operation == BuildOperation::ProviderSelection {
            "its mutable Build, optionally followed by a target or composition mode, or a target and an issued group or composition mode"
        } else {
            "its explicit mutable Build argument"
        },
    ))
    .with_refusal_kind(diagnostics::TypingRefusalKind::BuildSelectionInvalid)
    .with_source_span(span));
    }
    // A Build that is not supplied the service's file names it as a Product
    // declaration, resolved once the product's dependencies are admitted.
    let deferred_service =
        operation == BuildOperation::ServiceDescription && !operands[0].symbol.is_valid();
    let requirement = if !deferred_service
        && matches!(
            operation,
            BuildOperation::ProviderReadiness
                | BuildOperation::ServiceDescription
                | BuildOperation::EnableUnsafe
        ) {
        let operand = lower_static_machine_argument(Some(source), typed, exposure, &operands[0])?;
        let reference = typed
            .static_operand_type_reference(&operand)
            .map_err(|reason| {
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::TypingRefusalKind::BuildSelectionInvalid)
                    .with_source_span(span)
            })?;
        let requirement = typed.type_reference_table.type_symbol(reference);
        if !source
            .trait_definition(requirement)
            .is_some_and(|definition| definition.is_boundary)
        {
            return Err(Diagnostic::error(
                "Build selection requires an exact boundary service in the supplied Build sources",
            )
            .with_refusal_kind(diagnostics::TypingRefusalKind::BuildSelectionInvalid)
            .with_source_span(span));
        }
        Some(reference)
    } else {
        None
    };
    const OCCURRENCE_INLINE_LIMIT: usize = 16;
    let occurrence_slots = if occurrences.len() > OCCURRENCE_INLINE_LIMIT {
        use std::hash::BuildHasher;
        let capacity = occurrences
            .len()
            .saturating_mul(2)
            .max(OCCURRENCE_INLINE_LIMIT * 2)
            .next_power_of_two();
        let mask = capacity - 1;
        let mut slots = vec![None; capacity];
        for (occurrence_index, &occurrence) in occurrences.iter().enumerate() {
            let mut slot_position = (arena::BuildIndexHasher.hash_one(occurrence) as usize) & mask;
            loop {
                match slots[slot_position] {
                    Some(existing_index) if occurrences[existing_index] == occurrence => break,
                    Some(_) => slot_position = (slot_position + 1) & mask,
                    None => {
                        slots[slot_position] = Some(occurrence_index);
                        break;
                    }
                }
            }
        }
        slots
    } else {
        Vec::new()
    };
    let contains_occurrence = |target| {
        if occurrence_slots.is_empty() {
            return occurrences.contains(&target);
        }
        use std::hash::BuildHasher;
        let mask = occurrence_slots.len() - 1;
        let mut slot_position = (arena::BuildIndexHasher.hash_one(target) as usize) & mask;
        while let Some(existing_index) = occurrence_slots[slot_position] {
            if occurrences[existing_index] == target {
                return true;
            }
            slot_position = (slot_position + 1) & mask;
        }
        false
    };
    let mut inputs = Vec::new();
    for (position, operand) in operands.iter().enumerate() {
        if let Some(occurrence) = operand.authored_selection {
            if !contains_occurrence(occurrence) {
                return Err(Diagnostic::error(
                    "Build static input belongs to another original call",
                )
                .with_refusal_kind(diagnostics::TypingRefusalKind::BuildSelectionInvalid)
                .with_source_span(span));
            }
            let selection = typed
                .authored_declaration_selections()
                .get(occurrence)
                .ok_or_else(|| {
                    Diagnostic::error(
                        "internal compiler error: Build input references an unknown selection",
                    )
                    .with_refusal_kind(diagnostics::TypingRefusalKind::BuildSelectionInvalid)
                    .with_source_span(span)
                })?;
            if selection.top_level_static_argument_position() != Some(position) {
                return Err(Diagnostic::error(
                    "Build input selection has another original argument position",
                )
                .with_refusal_kind(diagnostics::TypingRefusalKind::BuildSelectionInvalid)
                .with_source_span(span));
            }
            inputs.push(crate::source_state::expression::BuildSelectionInput {
                occurrence,
                argument_ordinal: u32::try_from(position).map_err(|_| {
                    Diagnostic::error("Build static argument position exceeds u32")
                        .with_refusal_kind(diagnostics::TypingRefusalKind::BuildSelectionInvalid)
                })?,
                resolved_target: operand.authored_selection_target,
                target: selection.target(),
            });
        } else if operand.symbol.is_valid()
            && !matches!(
                source.symbols.get(operand.symbol).kind,
                symbols::SymbolKind::Local
                    | symbols::SymbolKind::Parameter
                    | symbols::SymbolKind::TypeParameter
                    | symbols::SymbolKind::ConformanceParameter
                    | symbols::SymbolKind::MachineParameter
                    | symbols::SymbolKind::PropositionParameter
                    | symbols::SymbolKind::PropositionMachineParameter
            )
            && operand.path.iter().any(|name| name.is_source_backed())
        {
            return Err(Diagnostic::error(
                "internal compiler error: Build declaration input is missing its argument binding",
            )
            .with_refusal_kind(diagnostics::TypingRefusalKind::BuildSelectionInvalid)
            .with_source_span(span));
        }
    }
    let first_designated = usize::from(requirement.is_some());
    let operands = operands.iter().enumerate().skip(first_designated).map(|(original_position, operand)| {
    let position = original_position - first_designated;
    let nominal_application = operand.application.is_some()
        && (matches!(
            operation.product_operand_role(position),
            Some(
                ProductOperandRole::BoundarySubject
                    | ProductOperandRole::Provider
                    | ProductOperandRole::RootGrantSubject
                    | ProductOperandRole::TestRequirement
            )
        ) || matches!(
            operation,
            BuildOperation::NativeBinding | BuildOperation::NativeExport
        ));
    if operand.type_reference.is_valid() || (operand.application.is_some() && !nominal_application)
        || operand.const_literal.is_some() || operand.evidence_projection.is_some()
        || operand.path.is_empty() {
        return Err(Diagnostic::error("Build selection operands must name bare declarations, not applied types, conformance applications, values or projections")
            .with_refusal_kind(diagnostics::TypingRefusalKind::BuildSelectionInvalid)
            .with_source_span(span));
    }
    let first = operand.path.first().expect("nonempty path checked").source_span();
    let last = operand.path.last().expect("nonempty path checked").source_span();
    if first.source_id != last.source_id || first.span.start >= last.span.end {
        return Err(Diagnostic::error("internal compiler error: Product operand has no single source location")
            .with_refusal_kind(diagnostics::TypingRefusalKind::BuildSelectionInvalid)
            .with_source_span(span));
    }
    let application = if nominal_application {
        let captured = crate::expressions::capture_product_operands::capture(
            source, typed, exposure, occurrences, operand,
            crate::expressions::capture_product_operands::Operand::Designated(u32::try_from(original_position).map_err(|_| {
                Diagnostic::error("Build static argument position exceeds u32")
                    .with_refusal_kind(diagnostics::TypingRefusalKind::BuildSelectionInvalid)
            })?),
        )?;
        inputs.extend(captured.inputs);
        Some(std::sync::Arc::new(captured.graph))
    } else {
        None
    };
    let leading = source_text::SourceSpan::new(first.source_id, source_text::Span::new(first.span.start, last.span.end));
    let source_span = application.as_ref().map_or(leading, |graph| graph.authored_operand_span(leading));
    let mut path = operand.path.joined_path();
    if operation.product_operand_role(position) == Some(ProductOperandRole::TestRequirement)
        && let Some(graph) = application.as_deref()
    {
        let root = graph.operands.get(graph.root);
        let member = graph.applications.get(root.application).member;
        if !graph.operands.is_valid(member) {
            return Err(Diagnostic::error("an applied test group must name a member of its concrete trait application")
                .with_refusal_kind(diagnostics::TypingRefusalKind::BuildSelectionInvalid)
                .with_source_span(source_span));
        }
        let member = graph.operands.get(member);
        let [name] = graph.names.span_or_empty(member.path) else {
            return Err(Diagnostic::error("a test group application must select one trait machine requirement")
                .with_refusal_kind(diagnostics::TypingRefusalKind::BuildSelectionInvalid)
                .with_source_span(source_span));
        };
        if member.application.is_valid() || member.structural_type.is_valid()
            || member.integer.is_some() || member.projection.is_some()
        {
            return Err(Diagnostic::error("an applied test group must name a concrete trait machine requirement")
                .with_refusal_kind(diagnostics::TypingRefusalKind::BuildSelectionInvalid)
                .with_source_span(source_span));
        }
        path.push_str("::");
        path.push_str(&name.text);
    }
    Ok(ProductDeclarationOperand { application, path, source_span })
}).collect::<Result<Vec<_>, Diagnostic>>()?.into_boxed_slice();
    if inputs.len() > 1 {
        if !inputs.is_sorted_by_key(|input| (input.argument_ordinal, input.occurrence.ordinal())) {
            inputs.sort_by_key(|input| (input.argument_ordinal, input.occurrence.ordinal()));
        }
        for pair in inputs.windows(2) {
            if pair[0].argument_ordinal == pair[1].argument_ordinal
                && pair[0].occurrence == pair[1].occurrence
                && pair[0].target != pair[1].target
            {
                return Err(Diagnostic::error(
                    "Build input occurrence changes its exact ledger target",
                )
                .with_refusal_kind(diagnostics::TypingRefusalKind::BuildSelectionInvalid)
                .with_source_span(span));
            }
        }
        inputs.dedup();
    }
    let request = if let Some(requirement) = requirement
        && matches!(
            operation,
            BuildOperation::ServiceDescription | BuildOperation::EnableUnsafe
        ) {
        use crate::declaration_selection::BuildServiceOperation;
        use language_core::core_vocabulary::CoreVocabulary;
        let use_service = if operation == BuildOperation::EnableUnsafe {
            let symbol = typed.type_reference_table.type_symbol(requirement);
            let Some(CoreVocabulary::UnsafeAtom(atom)) = source.symbols.core_vocabulary(symbol)
            else {
                return Err(Diagnostic::error(
                    "Build::enable_unsafe requires a specific Unsafe atom declared by core",
                )
                .with_refusal_kind(diagnostics::TypingRefusalKind::BuildSelectionInvalid)
                .with_source_span(span));
            };
            BuildServiceOperation::EnableUnsafe(atom)
        } else {
            BuildServiceOperation::Describe
        };
        BuildSelectionRequest::Service {
            operation: use_service,
            source_span: span,
            requirement,
        }
    } else if let Some(requirement) = requirement {
        BuildSelectionRequest::ProviderReadiness(declaration_selection::ProviderReadinessRequest {
            source_span: span,
            requirement,
            backing: operands[0].clone(),
        })
    } else {
        BuildSelectionRequest::Declaration(std::sync::Arc::new(ProductDeclarationRequest {
            source_span: span,
            operation,
            operands,
        }))
    };
    Ok(Some(Request { request, inputs }))
}
