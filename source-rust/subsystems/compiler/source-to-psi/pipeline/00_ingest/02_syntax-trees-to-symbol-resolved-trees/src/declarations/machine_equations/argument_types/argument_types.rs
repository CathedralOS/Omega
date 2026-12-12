/*
    Declared type observations for one exact selected ordinary call.

    Resolution owns the declaration selection; lowering records handle links to
    the corresponding authored type. These links survive provisional resolution
    without reselecting by a source coordinate or a leaf spelling. An initializer,
    literal element, flow predicate or private postcondition supplies no type.
    Open callee results first consume the exact selected argument substitution
    from the shared structural solver. Unapplied/underdetermined results remain
    obligations; this reader never inspects a callee body or replaces the later
    compatibility, formation, property and invocation-contract checks.
*/

use super::{ConstantSelection, SourceLinks};
use crate::source_resolved::data::DataMember;
use crate::source_resolved::types::TypeReference;
use crate::source_resolved::{SymbolResolvedTrees, expression, statement, types};
use crate::tables::body_expressions;
use crate::tables::resolved_declarations;
use arena::{Handle, HandleSpan};
use diagnostics::Diagnostic;
use expression::ExpressionNode;
use symbols::{SymbolHandle, SymbolKind};
use syntax_trees::SyntaxTrees;
use syntax_trees::types::{TypeReferenceHandle, TypeReferenceNode};

mod projections;

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub(crate) enum DeclaredTypeOrigin {
    Parameter(Handle<crate::source_resolved::signature::StateParameter>),
    Result(Handle<crate::source_resolved::state::State>),
    Field(Handle<DataMember>),
    Payload(Handle<crate::source_resolved::data::DataField>),
    Constant(usize),
}

impl DeclaredTypeOrigin {
    fn declaration(self, trees: &SymbolResolvedTrees) -> Option<(SymbolHandle, &TypeReference)> {
        let declarations = &trees.tables.declarations;
        match self {
            Self::Parameter(handle) => {
                let parameter = declarations.state_parameters.get(handle);
                Some((parameter.symbol, &parameter.type_reference))
            }
            Self::Result(handle) => {
                let state = trees.machine_state(handle);
                Some((state.symbol, state.return_type.as_ref()?))
            }
            Self::Field(handle) => {
                let DataMember::Field(field) = declarations.data_members.get(handle) else {
                    return None;
                };
                Some((field.symbol, &field.type_reference))
            }
            Self::Payload(handle) => {
                let field = declarations.data_payload_fields.get(handle);
                Some((field.symbol, &field.type_reference))
            }
            Self::Constant(index) => {
                let constant = &trees.roots.const_declarations[index];
                Some((constant.symbol, constant.declared_type.as_ref()?))
            }
        }
    }
}

/*
    Structural matching reads the resolver's selected value, not a second
    top-level lookup of the extent's spelling. Only completed integer constants
    supply geometry; a parameter, local, open binder or unfinished value does not.
    Source links join the authored occurrence to this exact provisional owner.
*/
pub(super) fn array_lengths(
    trees: &SymbolResolvedTrees,
    sources: &SourceLinks,
) -> Vec<(source_text::SourceSpan, Option<usize>)> {
    fn observe(
        trees: &SymbolResolvedTrees,
        reference: &TypeReference,
        lengths: &mut Vec<(source_text::SourceSpan, Option<usize>)>,
    ) {
        match reference {
            TypeReference::AliasUse {
                application,
                expansion,
                ..
            } => {
                observe(trees, application, lengths);
                observe(trees, expansion, lengths);
            }
            TypeReference::FixedArray(array) => {
                let types::FixedArrayLength::ConstParameter { symbol, name } = &array.length else {
                    return;
                };
                let length = symbol.is_valid()
                    .then(|| trees.symbols.get(*symbol).kind == SymbolKind::Const)
                    .filter(|is_constant| *is_constant)
                    .and_then(|_| trees.roots.const_declaration(*symbol))
                    .and_then(|declaration| declaration.evaluated_value.as_ref())
                    .and_then(|value| value.encoding())
                    .and_then(|encoding| {
                        application_identity::const_value::CanonicalConstValue::new("", encoding, "")
                            .decode_encoding()
                    })
                    .and_then(|value| match value {
                        application_identity::const_value::DecodedCanonicalConstValue::Integer { value, .. } => usize::try_from(value).ok(),
                        _ => None,
                    });
                lengths.push((name.source_span(), length));
            }
            _ => {}
        }
    }
    let mut lengths = Vec::new();
    for (_, reference) in trees.tables.declarations.child_type_references.iter() {
        observe(trees, reference, &mut lengths);
    }
    for (origin, _) in &sources.declared_types {
        if let Some((_, reference)) = origin.declaration(trees) {
            observe(trees, reference, &mut lengths);
        }
    }
    for (_, statement) in &sources.statements {
        if let statement::Statement::LocalData(local) =
            trees.tables.declarations.state_statements.get(*statement)
        {
            observe(trees, &local.type_reference, &mut lengths);
        }
    }
    lengths
}

pub(super) fn closed_type(trees: &SymbolResolvedTrees, root: &TypeReference) -> bool {
    let binder = |symbol: SymbolHandle| {
        symbol.is_valid()
            && matches!(
                trees.symbols.get(symbol).kind,
                SymbolKind::TypeParameter
                    | SymbolKind::Parameter
                    | SymbolKind::MachineParameter
                    | SymbolKind::ConformanceParameter
            )
    };
    let mut binders: Option<super::BinderClosures> = None;
    let mut pending: Vec<&TypeReference> = Vec::new();
    let mut current = Some(root);
    while let Some(reference) = current.take().or_else(|| pending.pop()) {
        match reference {
            TypeReference::AliasUse { expansion, .. } => current = Some(expansion),
            TypeReference::Named { symbol, .. } => {
                if binder(*symbol) {
                    return false;
                }
            }
            TypeReference::Reference(reference) => {
                current = Some(trees.child_type_reference(reference.referee));
            }
            TypeReference::Slice(slice) => {
                current = Some(trees.child_type_reference(slice.element_type));
            }
            TypeReference::FixedArray(array) => {
                match &array.length {
                    types::FixedArrayLength::Literal(_) => {}
                    types::FixedArrayLength::ConstParameter { symbol, .. }
                        if symbol.is_valid()
                            && trees.symbols.get(*symbol).kind == SymbolKind::Const => {}
                    _ => return false,
                }
                current = Some(trees.child_type_reference(array.element_type));
            }
            TypeReference::Constrained(constrained) => {
                current = Some(trees.child_type_reference(constrained.base_type));
                for constraint in trees
                    .tables
                    .types
                    .constraints
                    .span_or_empty(constrained.constraints)
                {
                    if let types::TypeConstraint::Domain(domain) = constraint {
                        pending.extend(
                            domain
                                .arguments
                                .handles()
                                .map(|handle| trees.child_type_reference(handle)),
                        );
                    }
                }
            }
            TypeReference::Generic(generic) => {
                if binder(generic.base_symbol) {
                    return false;
                }
                pending.extend(
                    generic
                        .arguments
                        .handles()
                        .map(|handle| trees.child_type_reference(handle)),
                );
            }
            TypeReference::Callable { contract, .. } => {
                let binders = binders.get_or_insert_with(|| super::BinderClosures::build(trees));
                if super::classify_callable_contract(binders, trees, *contract, &[], 0)
                    != super::ArgumentClosure::Closed
                {
                    return false;
                }
            }
            TypeReference::ConstExpression(_) => return false,
            TypeReference::Unit => {}
        }
    }
    true
}

fn declared_type<'trees>(
    syntax: &SyntaxTrees,
    trees: &'trees SymbolResolvedTrees,
    sources: &SourceLinks,
    symbol: SymbolHandle,
    result: bool,
) -> Option<(TypeReferenceHandle, &'trees TypeReference)> {
    if !symbol.is_valid() {
        return None;
    }
    for &(origin, authored) in &sources.declared_types {
        if result != matches!(origin, DeclaredTypeOrigin::Result(_)) {
            continue;
        }
        if let Some((selected, reference)) = origin.declaration(trees)
            && selected == symbol
            && closed_type(trees, reference)
        {
            return Some((authored, reference));
        }
    }
    if !result {
        for &(authored, resolved) in &sources.statements {
            if let statement::Statement::LocalData(local) =
                trees.tables.declarations.state_statements.get(resolved)
                && local.symbol == symbol
                && !local.type_is_inferred
                && closed_type(trees, &local.type_reference)
                && let syntax_trees::statement::StatementNode::LocalData(authored_local) =
                    syntax.statements.statement(authored)
            {
                return authored_local
                    .type_reference
                    .is_valid()
                    .then_some((authored_local.type_reference, &local.type_reference));
            }
        }
    }
    None
}

/*
    Early type observations are evidence for inference, not a second call
    admission boundary. A producer whose telescope cannot yet be observed keeps
    its diagnostic here; an independently determined consumer may proceed to
    ordinary checking of the unchanged call. If the consumer also lacks a tuple,
    its refusal includes the retained producer explanation.
*/
pub(super) struct CallTypeObservations {
    pub(super) types: Vec<(TypeReferenceHandle, TypeReferenceHandle)>,
    pub(super) pending_diagnostics: Vec<Diagnostic>,
}

fn expression_types<'trees>(
    syntax: &mut SyntaxTrees,
    trees: &'trees SymbolResolvedTrees,
    sources: &SourceLinks,
    expression: expression::ExpressionHandle,
    selection: &ConstantSelection<'_>,
    pending_diagnostics: &mut Vec<Diagnostic>,
) -> Option<Vec<(TypeReferenceHandle, &'trees TypeReference)>> {
    match trees.tables.bodies.expressions.expression(expression) {
        ExpressionNode::Name(name) if !name.static_application.is_valid() => {
            declared_type(syntax, trees, sources, name.symbol, false)
                .map(|reference| vec![reference])
        }
        ExpressionNode::Borrow(borrow) => {
            let targets = expression_types(
                syntax,
                trees,
                sources,
                borrow.target,
                selection,
                pending_diagnostics,
            )?;
            let mut borrowed = Vec::with_capacity(targets.len());
            for (target, declaration) in targets {
                let referee = match syntax.type_references.type_reference(target) {
                    TypeReferenceNode::Reference { referee, .. } => *referee,
                    _ => target,
                };
                let reference = syntax
                    .tables
                    .type_references
                    .insert_reference(referee, borrow.access);
                borrowed.push((reference, declaration));
            }
            Some(borrowed)
        }
        ExpressionNode::Member(member) => projections::member_types(
            syntax,
            trees,
            sources,
            member,
            selection,
            pending_diagnostics,
        ),
        ExpressionNode::Call(call) => {
            if let Some(reference) = declared_type(syntax, trees, sources, call.target_symbol, true)
            {
                return Some(vec![reference]);
            }
            let index = super::selected_machine(trees, call.target_symbol)?;
            let (authored_result, resolved_result) =
                sources
                    .declared_types
                    .iter()
                    .find_map(|&(origin, authored)| {
                        if !matches!(origin, DeclaredTypeOrigin::Result(_)) {
                            return None;
                        }
                        let (symbol, resolved) = origin.declaration(trees)?;
                        (symbol == call.target_symbol).then_some((authored, resolved))
                    })?;
            let (original, _) = sources
                .expressions
                .iter()
                .find(|(_, resolved)| *resolved == expression)?;
            let (authored_target, authored_machine_arguments) =
                match syntax.expressions.expression(*original) {
                    syntax_trees::expression::ExpressionNode::Call(authored) => {
                        (authored.target.clone(), authored.machine_arguments.clone())
                    }
                    _ => return None,
                };
            let ordinary_types =
                call_constraints(syntax, trees, sources, call, Some(expression), selection);
            pending_diagnostics.extend(ordinary_types.pending_diagnostics);
            let completed = super::complete_arguments(
                syntax,
                index,
                &authored_target,
                &authored_machine_arguments,
                Some(authored_result),
                &ordinary_types.types,
                sources,
                selection,
            );
            match completed {
                Ok((_, result)) => result.map(|result| vec![(result, resolved_result)]),
                Err(reason) => {
                    pending_diagnostics.push(reason);
                    None
                }
            }
        }
        ExpressionNode::Block(block) if block.tail.is_valid() => expression_types(
            syntax,
            trees,
            sources,
            block.tail,
            selection,
            pending_diagnostics,
        ),
        ExpressionNode::Match(dispatch) => {
            let mut references = Vec::new();
            for arm in trees.tables.bodies.expressions.match_arms(dispatch.arms) {
                let observed = expression_types(
                    syntax,
                    trees,
                    sources,
                    arm.value,
                    selection,
                    pending_diagnostics,
                )?;
                references.extend(observed);
            }
            (!references.is_empty()).then_some(references)
        }
        _ => None,
    }
}

fn constraints(
    syntax: &mut SyntaxTrees,
    trees: &SymbolResolvedTrees,
    sources: &SourceLinks,
    target: SymbolHandle,
    arguments: HandleSpan<expression::ExpressionHandle>,
    selection: &ConstantSelection<'_>,
    pending_diagnostics: &mut Vec<Diagnostic>,
) -> Vec<(TypeReferenceHandle, TypeReferenceHandle)> {
    let mut observations = Vec::new();
    let arguments = body_expressions(trees).expression_handles(arguments);
    if arguments.is_empty() {
        return observations;
    }
    let Some((_, state)) = resolved_declarations(trees)
        .machine_states
        .iter()
        .find(|(_, state)| state.symbol == target)
    else {
        return observations;
    };
    if arguments.len() != state.parameters.count() as usize {
        return observations;
    }
    for (parameter, argument) in state.parameters.handles().zip(arguments) {
        let Some((_, formal)) = sources
            .declared_types
            .iter()
            .find(|(origin, _)| *origin == DeclaredTypeOrigin::Parameter(parameter))
        else {
            continue;
        };
        if let Some(actuals) = expression_types(
            syntax,
            trees,
            sources,
            *argument,
            selection,
            pending_diagnostics,
        ) {
            observations.extend(actuals.into_iter().map(|(actual, _)| (*formal, actual)));
        }
    }
    observations
}

pub(super) fn call_constraints(
    syntax: &mut SyntaxTrees,
    trees: &SymbolResolvedTrees,
    sources: &SourceLinks,
    call: &expression::TableCallExpression,
    occurrence: Option<expression::ExpressionHandle>,
    selection: &ConstantSelection<'_>,
) -> CallTypeObservations {
    let mut pending_diagnostics = Vec::new();
    let mut observations = constraints(
        syntax,
        trees,
        sources,
        call.target_symbol,
        call.arguments,
        selection,
        &mut pending_diagnostics,
    );
    let formal = sources
        .declared_types
        .iter()
        .find_map(|&(origin, authored)| {
            if let DeclaredTypeOrigin::Result(_) = origin
                && origin
                    .declaration(trees)
                    .is_some_and(|(symbol, _)| symbol == call.target_symbol)
            {
                Some(authored)
            } else {
                None
            }
        });
    if let (Some(formal), Some(occurrence)) = (formal, occurrence) {
        for &(authored, resolved) in &sources.statements {
            if let statement::Statement::LocalData(local) =
                trees.tables.declarations.state_statements.get(resolved)
                && local.initial_value == occurrence
                && !local.type_is_inferred
                && closed_type(trees, &local.type_reference)
                && let syntax_trees::statement::StatementNode::LocalData(local) =
                    syntax.statements.statement(authored)
                && local.type_reference.is_valid()
            {
                observations.push((formal, local.type_reference));
            }
        }
    }
    CallTypeObservations {
        types: observations,
        pending_diagnostics,
    }
}

pub(super) fn statement_constraints(
    syntax: &mut SyntaxTrees,
    trees: &SymbolResolvedTrees,
    sources: &SourceLinks,
    call: &statement::Call,
    selection: &ConstantSelection<'_>,
) -> CallTypeObservations {
    let mut pending_diagnostics = Vec::new();
    let types = constraints(
        syntax,
        trees,
        sources,
        call.target_symbol,
        call.arguments,
        selection,
        &mut pending_diagnostics,
    );
    CallTypeObservations {
        types,
        pending_diagnostics,
    }
}
