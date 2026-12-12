/*
    Give equality operands their selected type role before value preparation.
    A spelling never supplies this role: ordinary lexical selection has already
    distinguished data/type binders from constants, locals and value binders.
*/

use crate::source_resolved::data::TypeParameterKind;
use crate::source_resolved::name::DiagnosticName;
use crate::source_resolved::{
    SymbolResolvedTrees,
    expression::{BinaryOperator, ExpressionHandle, ExpressionNode},
    types::TypeReference,
};
use crate::source_selections::AuthoredDeclarationSelectionOccurrenceId;
use crate::source_symbols::JoinedPath;
use crate::tables::body_expressions;
use diagnostics::Diagnostic;
use symbols::{Symbol, SymbolKind};

pub(crate) fn retain_operands(
    program: &mut SymbolResolvedTrees,
    expressions: &[ExpressionHandle],
) -> Result<(), Vec<Diagnostic>> {
    let mut type_parameters: Option<arena::HandleSet<Symbol>> = None;
    for &expression in expressions {
        let ExpressionNode::Binary(binary) =
            program.tables.bodies.expressions.expression(expression)
        else {
            continue;
        };
        if !matches!(
            binary.operator,
            BinaryOperator::Equal | BinaryOperator::NotEqual
        ) {
            continue;
        }
        let (left, right) = (binary.left, binary.right);
        let left_is_type = has_type_role(program, left, &mut type_parameters);
        let right_is_type = has_type_role(program, right, &mut type_parameters);
        match [left_is_type, right_is_type] {
            [false, false] => continue,
            [true, true] => {
                for operand in [left, right] {
                    if matches!(
                        program.tables.bodies.expressions.expression(operand),
                        ExpressionNode::TypeExpression(_)
                    ) {
                        continue;
                    }
                    let (reference, occurrences) =
                        materialize_type_operand(program, operand, &mut type_parameters);
                    let reference = program
                        .tables
                        .declarations
                        .child_type_references
                        .append(reference);
                    program
                        .tables
                        .bodies
                        .expressions
                        .attach_authored_selection_occurrences(operand, occurrences);
                    *program.tables.bodies.expressions.expression_mut(operand) =
                        ExpressionNode::TypeExpression(reference);
                }
            }
            [left_is_type, _] => {
                let value = if left_is_type { right } else { left };
                return Err(vec![
                    Diagnostic::error(mixed_equality_message(program, value))
                        .with_source_span(program.tables.bodies.expressions.source_span(expression))
                        .with_refusal_kind(
                            diagnostics::ResolutionRefusalKind::StructuralEquationConflict,
                        ),
                ]);
            }
        }
    }
    Ok(())
}

/*
    A value binding never hides a builtin type, so in `requires T == i32`
    with a parameter `i32` in scope the operand reads the parameter and
    the equality mixes a type with a value. Name both meanings so the
    author can see which one was read and how to reach the other.
*/
fn mixed_equality_message(program: &SymbolResolvedTrees, value: ExpressionHandle) -> String {
    const MIXED: &str = "static type equality cannot mix a type operand with a runtime value";
    let ExpressionNode::Name(path) = program.tables.bodies.expressions.expression(value) else {
        return MIXED.to_owned();
    };
    let [name] = body_expressions(program).name_path_members(path.members) else {
        return MIXED.to_owned();
    };
    let name = name.as_str();
    if !crate::source_symbols::is_builtin_type_spelling(name) || !path.symbol.is_valid() {
        return MIXED.to_owned();
    }
    let meaning = match program.symbols.get(path.symbol).kind {
        SymbolKind::Parameter => "parameter",
        SymbolKind::Local => "local",
        SymbolKind::Const => "constant",
        SymbolKind::TypeParameter => "generic value binder",
        _ => "value",
    };
    format!(
        "{MIXED}: `{name}` here is the {meaning} `{name}`, a value, not the builtin type \
             `{name}`; rename the {meaning} or name the type through a type alias"
    )
}

pub(crate) fn is_type_predicate_cached(
    program: &SymbolResolvedTrees,
    expression: ExpressionHandle,
    type_parameters: &mut Option<arena::HandleSet<Symbol>>,
) -> bool {
    matches!(program.tables.bodies.expressions.expression(expression), ExpressionNode::Binary(binary)
    if matches!(binary.operator, BinaryOperator::Equal | BinaryOperator::NotEqual)
    && has_type_role(program, binary.left, type_parameters)
    && has_type_role(program, binary.right, type_parameters))
}

fn type_parameter_symbols(program: &SymbolResolvedTrees) -> arena::HandleSet<Symbol> {
    let mut set = arena::HandleSet::new();
    for (_, parameter) in program.tables.declarations.data_type_parameters.iter() {
        if parameter.symbol.is_valid() && matches!(parameter.kind, TypeParameterKind::Type) {
            set.insert(parameter.symbol);
        }
    }
    set
}

fn is_named_type_operand(
    program: &SymbolResolvedTrees,
    expression: ExpressionHandle,
    type_parameters: &mut Option<arena::HandleSet<Symbol>>,
) -> bool {
    match program.tables.bodies.expressions.expression(expression) {
        ExpressionNode::TypeExpression(_) => true,
        ExpressionNode::Name(path) if path.symbol.is_valid() => {
            let kind = program.symbols.get(path.symbol).kind;
            if matches!(
                kind,
                SymbolKind::BuiltinType | SymbolKind::Data | SymbolKind::Domain
            ) {
                return true;
            }
            if kind != SymbolKind::TypeParameter {
                return false;
            }
            let set = type_parameters.get_or_insert_with(|| type_parameter_symbols(program));
            set.contains(&path.symbol)
        }
        _ => false,
    }
}

fn named_type_operand(
    program: &SymbolResolvedTrees,
    expression: ExpressionHandle,
    type_parameters: &mut Option<arena::HandleSet<Symbol>>,
) -> Option<TypeReference> {
    match program.tables.bodies.expressions.expression(expression) {
        ExpressionNode::TypeExpression(reference) => {
            Some(program.child_type_reference(*reference).clone())
        }
        ExpressionNode::Name(path)
            if is_named_type_operand(program, expression, type_parameters) =>
        {
            let name = body_expressions(program)
                .name_path_members(path.members)
                .joined_path();
            Some(TypeReference::Named {
                supplied_operand_owner: Default::default(),
                symbol: path.symbol,
                name: DiagnosticName::new(
                    name,
                    program.tables.bodies.expressions.source_span(expression),
                ),
            })
        }
        _ => None,
    }
}

/*
    Value borrow/array syntax receives type role only when every nested name
    already selects a type. No spelling or compatible storage chooses the role.
*/
fn has_type_role(
    program: &SymbolResolvedTrees,
    mut expression: ExpressionHandle,
    type_parameters: &mut Option<arena::HandleSet<Symbol>>,
) -> bool {
    for _ in 0..128 {
        if !expression.is_valid() {
            return false;
        }
        match program.tables.bodies.expressions.expression(expression) {
            ExpressionNode::TypeExpression(_) => return true,
            ExpressionNode::Name(path) if path.symbol.is_valid() => {
                let kind = program.symbols.get(path.symbol).kind;
                if matches!(
                    kind,
                    SymbolKind::BuiltinType | SymbolKind::Data | SymbolKind::Domain
                ) {
                    return true;
                }
                if kind != SymbolKind::TypeParameter {
                    return false;
                }
                let set = type_parameters.get_or_insert_with(|| type_parameter_symbols(program));
                return set.contains(&path.symbol);
            }
            ExpressionNode::Borrow(borrow) => {
                expression = borrow.target;
            }
            ExpressionNode::ArrayLiteral(elements) => {
                match body_expressions(program).expression_handles(*elements) {
                    [element] => expression = *element,
                    _ => return false,
                }
            }
            _ => return false,
        }
    }
    false
}

fn materialize_type_operand(
    program: &mut SymbolResolvedTrees,
    expression: ExpressionHandle,
    type_parameters: &mut Option<arena::HandleSet<Symbol>>,
) -> (TypeReference, Vec<AuthoredDeclarationSelectionOccurrenceId>) {
    let mut occurrences = Vec::new();
    let reference =
        materialize_type_operand_into(program, expression, type_parameters, &mut occurrences);
    (reference, occurrences)
}

fn materialize_type_operand_into(
    program: &mut SymbolResolvedTrees,
    expression: ExpressionHandle,
    type_parameters: &mut Option<arena::HandleSet<Symbol>>,
    occurrences: &mut Vec<AuthoredDeclarationSelectionOccurrenceId>,
) -> TypeReference {
    use crate::source_resolved::types::{
        ReferenceTypeReference, ReferenceTypeReferenceStorage, SliceTypeReference,
        SliceTypeReferenceStorage,
    };
    occurrences.extend(body_expressions(program).authored_selection_occurrences(expression));
    if let Some(reference) = named_type_operand(program, expression, type_parameters) {
        return reference;
    }
    enum CompoundOperand<A> {
        Borrow { target: ExpressionHandle, access: A },
        Slice(ExpressionHandle),
    }
    let compound = match body_expressions(program).expression(expression) {
        ExpressionNode::Borrow(borrow) => CompoundOperand::Borrow {
            target: borrow.target,
            access: borrow.access,
        },
        ExpressionNode::ArrayLiteral(elements) => {
            CompoundOperand::Slice(body_expressions(program).expression_handles(*elements)[0])
        }
        _ => unreachable!("classified structural type operand"),
    };
    match compound {
        CompoundOperand::Borrow { target, access } => {
            let reference =
                materialize_type_operand_into(program, target, type_parameters, occurrences);
            let referee = program
                .tables
                .declarations
                .child_type_references
                .append(reference);
            TypeReference::Reference(ReferenceTypeReference {
                storage: ReferenceTypeReferenceStorage {
                    supplied_operand_owner: Default::default(),
                    referee,
                    access,
                    lifetime: None,
                },
            })
        }
        CompoundOperand::Slice(element) => {
            let reference =
                materialize_type_operand_into(program, element, type_parameters, occurrences);
            let element_type = program
                .tables
                .declarations
                .child_type_references
                .append(reference);
            TypeReference::Slice(SliceTypeReference {
                storage: SliceTypeReferenceStorage {
                    supplied_operand_owner: Default::default(),
                    element_type,
                },
            })
        }
    }
}

/*
    The source-role producer identifies type syntax before value-operator
    occurrences are issued. Bounds remain ordinary value expressions.
*/
pub(crate) fn type_operand_nodes(
    program: &SymbolResolvedTrees,
    mut expression: ExpressionHandle,
    type_parameters: &mut Option<arena::HandleSet<Symbol>>,
    output: &mut arena::HandleSet<ExpressionNode>,
) {
    if !expression.is_valid()
        || output.contains(&expression)
        || !has_type_role(program, expression, type_parameters)
    {
        return;
    }
    while expression.is_valid() && output.insert(expression) {
        match program.tables.bodies.expressions.expression(expression) {
            ExpressionNode::Borrow(borrow) => {
                expression = borrow.target;
            }
            ExpressionNode::ArrayLiteral(elements) => {
                match body_expressions(program).expression_handles(*elements) {
                    [element] => expression = *element,
                    _ => break,
                }
            }
            _ => break,
        }
    }
}
