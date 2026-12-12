/*
    Recover static arguments from declared structural type equations.

    A `requires` equation such as `Backing == [Element; Count]` relates exact
    type structure. A partial argument tuple can recover omitted binders from
    that structure; every complete tuple still proves the entire equation.
    Predicates on runtime scalar values are ordinary contract obligations and
    do not define structural type arguments.

    Fixed arrays, slices, anonymous references and declared generic applications
    retain ordinary type trees.
    Their type and canonical const positions recursively recover binders, or build
    an omitted type once those binders are known. `type_structure` owns this
    traversal: nominal heads join by selected declaration, never layout or leaf
    spelling. Declared domains join the same traversal by declaration and
    carrier — the `u64::AtMost<N>` head and the `u64 in AtMost<N>` constraint
    name one application whose indices are the family's declared binders.
    Closed leaves still use `closed_argument_identity`.
    Name operands retain their complete path and authored selection span. Only
    bare names may capture template binders; qualification neither turns a type
    into a value nor grants type authority to a constant. Closed-name recovery
    checks the same selected type as matching before publishing a named binding.
    Borrow and singleton-array operands gain type role only opposite a declared
    type binder. They materialize into that same type tree; ordinary value-borrow
    equalities remain value facts, never parser guesses about identifier spelling.
    Runtime contents and compatible storage sizes never supply an argument.
    Data synthesis and machine-call preparation supply their exact selected
    declaration telescopes; this solver owns neither call selection nor
    publication. Machine preparation combines closed declared ordinary types
    with fixed explicit arguments and sends completed type roots through data normalization;
    an equation does not discharge the selected constructor's own obligations.
*/

use crate::declarations::declaration_selection;
use crate::declarations::generic_data::ClosedArgumentIdentity;
use crate::declarations::generic_data::closed_argument_identity;
use crate::declarations::generic_data::closed_name_identity;

use crate::declarations::generic_data::selected_data_item;
use application_identity::const_value::{
    CanonicalConstValue, DecodedCanonicalConstValue, boolean_literal_spelling,
};
use bignum::BigInt;
use diagnostics::Diagnostic;
use numeric_literals::LandedIntegerType;
use source_text::SourceSpan;
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::{BinaryOperator, ExpressionHandle, ExpressionNode, UnaryOperator};
use syntax_trees::identifier::Identifier;
use syntax_trees::identifier::JoinedSyntaxPath;
use syntax_trees::item::{ProofFact, TypeParameter, TypeParameterKind};
use syntax_trees::types::{TypeReferenceHandle, TypeReferenceNode};
use type_structure::collect_binder_mentions;

#[path = "type_structure/type_structure.rs"]
mod type_structure;

pub(crate) fn type_reference_parameter_mentions(
    syntax: &SyntaxTrees,
    reference: TypeReferenceHandle,
    names: &[String],
) -> Vec<usize> {
    let mut mentions = Vec::new();
    if reference.is_valid() {
        collect_binder_mentions(syntax, reference, names, &mut mentions);
    }
    mentions
}

/*
    One declaration-level `requires` fact that states a type equation, by its offset in
    the template's fact span. Instances never carry it: applying the template
    decides it against the complete argument tuple.
*/
#[derive(Clone)]
pub(crate) struct TypeEquation {
    pub(crate) fact_offset: usize,
    definition: ExpressionHandle,
    shape: EquationShape,
}

impl TypeEquation {
    /*
        Conjunctions can recover bindings from their structural leaves. A fixed
        constructor may also eliminate an alternative. Negation binds nothing.
    */
    pub(crate) fn requires_argument_recovery(&self) -> bool {
        match &self.shape {
            EquationShape::Structural { .. } => true,
            EquationShape::Boolean {
                operator: TypeBooleanOperator::And | TypeBooleanOperator::Or,
                operands,
                ..
            } => operands.iter().any(Self::requires_argument_recovery),
            EquationShape::Boolean { .. } | EquationShape::KindMismatch { .. } => false,
        }
    }

    /*
        The classifier, rather than an expression's spelling, gives this
        operand type role. Retain the equation in that declaration's scope.
    */
    pub(crate) fn structural_definitions(
        &self,
        syntax: &SyntaxTrees,
        binders: &[String],
        definitions: &mut Vec<(usize, ExpressionHandle)>,
    ) {
        match &self.shape {
            EquationShape::Structural { binder, .. } if self.defines_structure(syntax, binders) => {
                definitions.push((*binder, self.definition));
            }
            EquationShape::Boolean {
                operator: TypeBooleanOperator::And,
                operands,
                ..
            } => {
                for operand in operands {
                    operand.structural_definitions(syntax, binders, definitions);
                }
            }
            EquationShape::Structural { .. }
            | EquationShape::Boolean { .. }
            | EquationShape::KindMismatch { .. } => {}
        }
    }

    /*
        A machine `requires` fact joins structural recovery only when its
        definition names another of the declaration's binders (`binders` lists
        its type parameters, then its lifetimes): only then can a call recover
        that binder from the defined one. A closed definition pins the binder
        exactly as an entry type predicate does, so it stays one. A mixed-kind
        equation stays here so it is rejected.
    */
    pub(crate) fn defines_structure(&self, syntax: &SyntaxTrees, binders: &[String]) -> bool {
        match &self.shape {
            EquationShape::Structural {
                binder, structure, ..
            } => structure
                .binder_mentions(syntax, binders)
                .iter()
                .any(|mention| mention != binder),
            EquationShape::KindMismatch { .. } => true,
            EquationShape::Boolean {
                operator: TypeBooleanOperator::And | TypeBooleanOperator::Or,
                operands,
                ..
            } => operands
                .iter()
                .any(|operand| operand.defines_structure(syntax, binders)),
            EquationShape::Boolean { .. } => false,
        }
    }

    /*
        Keep non-equation telescope slots out of structural matching without
        letting their names be reselected as closed declarations.
    */
    pub(crate) fn mentions_parameter(
        &self,
        syntax: &SyntaxTrees,
        names: &[String],
        index: usize,
    ) -> bool {
        match &self.shape {
            EquationShape::Structural {
                binder, structure, ..
            } => *binder == index || structure.binder_mentions(syntax, names).contains(&index),
            EquationShape::Boolean { operands, .. } => operands
                .iter()
                .any(|operand| operand.mentions_parameter(syntax, names, index)),
            EquationShape::KindMismatch { .. } => false,
        }
    }

    pub(crate) fn validate_kind(&self, declaration: &str) -> Result<(), Diagnostic> {
        if let EquationShape::Boolean { operands, .. } = &self.shape {
            for operand in operands {
                operand.validate_kind(declaration)?;
            }
        }
        if let EquationShape::KindMismatch { span, description } = &self.shape {
            return Err(Diagnostic::error(format!(
                "{declaration} requires equation mixes type and value kinds: {description}"
            ))
            .with_source_span(*span)
            .with_refusal_kind(diagnostics::ResolutionRefusalKind::StructuralEquationConflict));
        }
        Ok(())
    }

    fn validate_names(
        &self,
        syntax: &SyntaxTrees,
        selection: Option<&declaration_selection::ConstantSelection>,
    ) -> Result<(), Diagnostic> {
        self.validate_kind("declaration")?;
        match &self.shape {
            EquationShape::Structural {
                structure: Structure::Name { name, binder: None },
                span,
                ..
            } => validate_closed_name_type(syntax, selection, name).map_err(|reason| {
                Diagnostic::error(reason)
                    .with_source_span(*span)
                    .with_refusal_kind(
                        diagnostics::ResolutionRefusalKind::StructuralEquationConflict,
                    )
            }),
            EquationShape::Boolean { operands, .. } => {
                for operand in operands {
                    operand.validate_names(syntax, selection)?;
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    /*
        Closed names in a machine `requires` equation are entry predicates, not
        argument-recovery structure. Reject a const or missing operand here,
        before operand retention reads the same equality as a mixed type/value
        comparison. A selected data type stays for the later predicate check.
    */
    pub(crate) fn reject_unclosed_names(
        &self,
        syntax: &SyntaxTrees,
        selection: Option<&declaration_selection::ConstantSelection>,
    ) -> Result<(), Diagnostic> {
        match &self.shape {
            EquationShape::Structural {
                structure: Structure::Name { name, binder: None },
                span,
                ..
            } => validate_closed_name_type(syntax, selection, name).map_err(|reason| {
                Diagnostic::error(reason)
                    .with_source_span(*span)
                    .with_refusal_kind(
                        diagnostics::ResolutionRefusalKind::StructuralEquationConflict,
                    )
            }),
            EquationShape::Boolean { operands, .. } => {
                for operand in operands {
                    operand.reject_unclosed_names(syntax, selection)?;
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }
}

/*
    Static type equations remain specialization obligations, rather than value
    operators on a template's type binders. Named operands require the same
    selected, complete type identity that synthesis consumes. Range expressions
    still retain provisional resolution for their value-position endpoints.
    Closed instances must already have discharged equations and take no exemption.
*/
pub(crate) fn template_type_equation_offsets(
    syntax: &SyntaxTrees,
    definition: &syntax_trees::item::DataDefinition,
    selection: Option<&declaration_selection::ConstantSelection>,
) -> Result<Vec<usize>, Diagnostic> {
    if definition.type_parameters.is_empty() {
        return Ok(Vec::new());
    }
    let mut offsets = Vec::new();
    for equation in classify_type_equations(
        syntax,
        syntax.items.type_parameters(definition.type_parameters),
        syntax.items.proof_facts(definition.requires_facts),
    ) {
        match equation.shape {
            EquationShape::Boolean { ref operands, .. } => {
                for operand in operands {
                    operand.validate_names(syntax, selection)?;
                }
                offsets.push(equation.fact_offset);
            }
            EquationShape::Structural {
                structure: Structure::TypeReference(_) | Structure::TypeOperand(_),
                ..
            } => offsets.push(equation.fact_offset),
            EquationShape::Structural {
                structure: Structure::Name { name, binder },
                span,
                ..
            } => {
                if binder.is_none() {
                    validate_closed_name_type(syntax, selection, &name).map_err(|reason| {
                        Diagnostic::error(format!(
                            "generic data `{}` {reason}",
                            definition.name.as_str(syntax),
                        ))
                        .with_source_span(span)
                        .with_refusal_kind(
                            diagnostics::ResolutionRefusalKind::StructuralEquationConflict,
                        )
                    })?;
                }
                offsets.push(equation.fact_offset);
            }

            EquationShape::KindMismatch { span, description } => {
                return Err(Diagnostic::error(format!(
                    "generic data `{}` requires equation mixes type and value kinds: {description}",
                    definition.name.as_str(syntax),
                ))
                .with_source_span(span)
                .with_refusal_kind(
                    diagnostics::ResolutionRefusalKind::StructuralEquationConflict,
                ));
            }
        }
    }
    Ok(offsets)
}

/*
    Both template admission and specialization use the selected declaration's
    complete type role. A known generic head still owes its argument tuple.
*/
fn validate_closed_name_type(
    syntax: &SyntaxTrees,
    selection: Option<&declaration_selection::ConstantSelection>,
    name: &Identifier,
) -> Result<(), String> {
    let Some(identity) = closed_name_identity(syntax, selection, name) else {
        return Err(format!(
            "requires type equation operand `{}` does not name a closed type",
            name.as_str(syntax),
        ));
    };
    let complete = match identity {
        ClosedArgumentIdentity::Builtin(_) => true,
        ClosedArgumentIdentity::Nominal(declaration) => {
            syntax.root_item(declaration).as_data().is_some_and(|data| {
                data.type_parameters.is_empty() && data.lifetime_parameters.is_empty()
            })
        }
        ClosedArgumentIdentity::RetainedNominal(selected) => selection
            .and_then(|selection| selection.retained_data_header(selected))
            .is_some_and(|data| {
                data.type_parameters.is_empty() && data.lifetime_parameters.is_empty()
            }),
        _ => false,
    };
    if !complete {
        return Err(
            "requires type equation requires a complete constructor argument tuple".to_owned(),
        );
    }
    Ok(())
}

/*
    Synthesis may defer containers it cannot specialize (for example, an
    independently generic attached method). Such a surviving application has
    not discharged the type-reference equation and cannot use the runtime-fact
    exemption. Closed instances lower as Named references; only their retained
    application metadata may still describe the original generic tuple.
*/
pub(crate) fn validate_materialized_type_equations(
    syntax: &SyntaxTrees,
    reference: TypeReferenceHandle,
    selection: Option<&declaration_selection::ConstantSelection>,
) -> Result<(), Diagnostic> {
    let TypeReferenceNode::Generic { base_name, .. } =
        syntax.type_references.type_reference(reference)
    else {
        return Ok(());
    };
    let Some(declaration) = selected_data_item(syntax, selection, base_name) else {
        return Ok(());
    };
    let Some(definition) = syntax.root_item(declaration).as_data() else {
        return Ok(());
    };
    if !template_type_equation_offsets(syntax, definition, selection)?.is_empty() {
        return Err(Diagnostic::error(format!(
            "generic data `{}` retains unsolved type equations; its application requires closed instance specialization",
            definition.name.as_str(syntax),
        ))
        .with_source_span(base_name.source_span())
        .with_refusal_kind(
            diagnostics::ResolutionRefusalKind::UnsolvedStructuralEquationSelection,
        ));
    }
    Ok(())
}

#[derive(Clone)]
enum EquationShape {
    /*
        A Boolean condition over exact type equations. Alternatives constrain an
        already determined tuple; they never select one possible type for an
        omitted argument or supply implicit conformance evidence.
    */
    Boolean {
        operator: TypeBooleanOperator,
        operands: Vec<TypeEquation>,
        span: SourceSpan,
    },
    /* `binder == structure` with a `type` binder on the binder side. */
    Structural {
        binder: usize,
        structure: Structure,
        span: SourceSpan,
    },
    /*
        One side names a type constructor or binder, but the other side is
        a value, a const binder, or a value binder: the sides cannot be
        equated as types, and nothing converts a type to a value.
    */
    KindMismatch {
        span: SourceSpan,
        description: String,
    },
}

#[derive(Clone, Copy)]
enum TypeBooleanOperator {
    And,
    Or,
    Not,
}

#[derive(Clone)]
enum Structure {
    /*
        Borrow/singleton-array syntax whose type role follows from the opposite
        declared type binder, not from parser guesses about identifier spelling.
    */
    TypeOperand(ExpressionHandle),
    /*
        Type-role syntax retains recursive constructors instead of rendering them
        as names or treating their operands as runtime array elements.
    */
    TypeReference(TypeReferenceHandle),
    /* `carrier[minimum..maximum]` or `carrier[minimum..=maximum]`. */

    /* A single name: a closed type, or another type binder. */
    Name {
        name: Identifier,
        binder: Option<usize>,
    },
}

impl Structure {
    fn collect_binder_mentions(
        &self,
        syntax: &SyntaxTrees,
        parameters: &[String],
        mentions: &mut Vec<usize>,
    ) {
        match self {
            Structure::TypeOperand(expression) => {
                collect_expression_binder_mentions(syntax, *expression, parameters, mentions);
            }
            Structure::TypeReference(reference) => {
                collect_binder_mentions(syntax, *reference, parameters, mentions);
            }
            Structure::Name { name, binder } => mentions.extend(binder.or_else(|| {
                parameters
                    .iter()
                    .position(|parameter| parameter == name.as_str(syntax))
            })),
        }
    }

    fn binder_mentions(&self, syntax: &SyntaxTrees, parameters: &[String]) -> Vec<usize> {
        let mut mentions = Vec::new();
        self.collect_binder_mentions(syntax, parameters, &mut mentions);
        mentions
    }
}

enum Side {
    AmbiguousTypeOperand(ExpressionHandle),
    TypeStructure(TypeReferenceHandle),
    TypeBinder(usize),
    ValueBinder(usize),
    ClosedName(Identifier),

    Other(&'static str),
}

fn binder_index<'parameters>(
    syntax_trees: &SyntaxTrees,
    parameters: &'parameters [TypeParameter],
    name: &str,
) -> Option<(usize, &'parameters TypeParameterKind)> {
    parameters
        .iter()
        .position(|parameter| parameter.name.as_str(syntax_trees) == name)
        .map(|index| (index, &parameters[index].kind))
}

/*
    Classify every declaration-level `requires` fact that equates a type binder or a
    type constructor. Facts over const binders and values alone (`Capacity > 0`)
    stay ordinary instantiation obligations for the const evaluator.
    A machine's structural equations among its `requires` facts; see
    [`TypeEquation::defines_structure`].
*/
pub(crate) fn classify_machine_equations(
    syntax: &SyntaxTrees,
    parameters: &[TypeParameter],
    lifetimes: &[Identifier],
    requirements: &[ProofFact],
) -> Vec<TypeEquation> {
    if parameters.is_empty() || requirements.is_empty() {
        return Vec::new();
    }
    let equations = classify_type_equations(syntax, parameters, requirements);
    if equations.is_empty() {
        return equations;
    }
    let binders = parameters
        .iter()
        .map(|parameter| &parameter.name)
        .chain(lifetimes)
        .map(|name| name.as_str(syntax).to_owned())
        .collect::<Vec<_>>();
    equations
        .into_iter()
        .filter(|equation| equation.defines_structure(syntax, &binders))
        .collect()
}

fn classify_type_equation_expression(
    syntax: &SyntaxTrees,
    parameters: &[TypeParameter],
    fact_offset: usize,
    expression: ExpressionHandle,
) -> Option<TypeEquation> {
    let span = syntax.expressions.source_span(expression);
    match syntax.expressions.expression(expression) {
        ExpressionNode::Binary(binary)
            if matches!(binary.operator, BinaryOperator::And | BinaryOperator::Or) =>
        {
            let operator = if binary.operator == BinaryOperator::And {
                TypeBooleanOperator::And
            } else {
                TypeBooleanOperator::Or
            };
            let left = classify_type_equation_expression(syntax, parameters, 0, binary.left)?;
            let right = classify_type_equation_expression(syntax, parameters, 0, binary.right)?;
            Some(TypeEquation {
                fact_offset,
                definition: expression,
                shape: EquationShape::Boolean {
                    operator,
                    operands: vec![left, right],
                    span,
                },
            })
        }
        ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::LogicalNot => {
            let operand = classify_type_equation_expression(syntax, parameters, 0, unary.operand)?;
            Some(TypeEquation {
                fact_offset,
                definition: expression,
                shape: EquationShape::Boolean {
                    operator: TypeBooleanOperator::Not,
                    operands: vec![operand],
                    span,
                },
            })
        }
        ExpressionNode::Binary(binary)
            if matches!(
                binary.operator,
                BinaryOperator::Equal | BinaryOperator::NotEqual
            ) =>
        {
            let left = classify_side(syntax, parameters, binary.left);
            let right = classify_side(syntax, parameters, binary.right);
            let definition = if matches!(left, Side::TypeBinder(_)) {
                binary.right
            } else {
                binary.left
            };
            let shape = match (left, right) {
                (Side::TypeBinder(binder), other) | (other, Side::TypeBinder(binder)) => {
                    equation_shape(syntax, parameters, binder, other, span)
                }
                (Side::TypeStructure(_), other) | (other, Side::TypeStructure(_)) => {
                    EquationShape::KindMismatch {
                        span,
                        description: format!(
                            "{} cannot equal a type structure",
                            describe_side(syntax, parameters, &other)
                        ),
                    }
                }
                _ => return None,
            };
            let equation = TypeEquation {
                fact_offset,
                definition,
                shape,
            };
            Some(if binary.operator == BinaryOperator::NotEqual {
                TypeEquation {
                    fact_offset,
                    definition: expression,
                    shape: EquationShape::Boolean {
                        operator: TypeBooleanOperator::Not,
                        operands: vec![equation],
                        span,
                    },
                }
            } else {
                equation
            })
        }
        _ => None,
    }
}

pub(crate) fn classify_type_equations(
    syntax: &SyntaxTrees,
    parameters: &[TypeParameter],
    requires_facts: &[ProofFact],
) -> Vec<TypeEquation> {
    if parameters.is_empty() || requires_facts.is_empty() {
        return Vec::new();
    }
    requires_facts
        .iter()
        .enumerate()
        .filter_map(|(fact_offset, fact)| {
            let ProofFact::Expression(expression) = fact else {
                return None;
            };
            classify_type_equation_expression(syntax, parameters, fact_offset, *expression)
        })
        .collect()
}

/// Prepare the type side of a declaration equation before either argument
/// recovery or machine-body lowering reads it. The same applied path in a
/// value expression remains a declaration reference.
pub(super) fn normalize_applied_operands(syntax: &mut SyntaxTrees) -> Result<(), Diagnostic> {
    let mut items = syntax.root_item_handles().to_vec();
    let mut operands = Vec::new();
    let mut memberships = Vec::new();
    let mut pending = Vec::new();
    while let Some(handle) = items.pop() {
        let item = syntax.items.item(handle);
        pending.clear();
        let parameters = match item {
            syntax_trees::item::Item::Data(data)
                if !data.type_parameters.is_empty() && !data.requires_facts.is_empty() =>
            {
                pending.extend(
                    syntax
                        .items
                        .proof_facts(data.requires_facts)
                        .iter()
                        .filter_map(|fact| match fact {
                            ProofFact::Expression(expression) => Some(*expression),
                            _ => None,
                        }),
                );
                data.type_parameters
            }
            syntax_trees::item::Item::Machine(machine) => {
                items.extend(
                    (0..machine.nested_machines.count())
                        .map(|i| machine.nested_machines.handle_at(i)),
                );
                if machine.type_parameters.is_empty() {
                    continue;
                }
                pending.extend(
                    syntax
                        .items
                        .requirement_facts(machine.contracts)
                        .into_iter()
                        .filter_map(|fact| match fact {
                            ProofFact::Expression(expression) => Some(expression),
                            _ => None,
                        }),
                );
                machine.type_parameters
            }
            _ => continue,
        };
        if pending.is_empty() {
            continue;
        }
        let parameters = syntax.items.type_parameters(parameters);
        while let Some(expression) = pending.pop() {
            match syntax.expressions.expression(expression) {
                ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::LogicalNot => {
                    pending.push(unary.operand)
                }
                ExpressionNode::Binary(binary)
                    if matches!(binary.operator, BinaryOperator::And | BinaryOperator::Or) =>
                {
                    pending.extend([binary.left, binary.right])
                }
                ExpressionNode::Binary(binary)
                    if matches!(
                        binary.operator,
                        BinaryOperator::Equal | BinaryOperator::NotEqual
                    ) =>
                {
                    for (operand, opposite) in
                        [(binary.left, binary.right), (binary.right, binary.left)]
                    {
                        if let ExpressionNode::Name {
                            members,
                            application: Some(application),
                        } = syntax.expressions.expression(operand)
                            && !application.member.is_valid()
                            && matches!(
                                classify_side(syntax, parameters, opposite),
                                Side::TypeBinder(_)
                            )
                        {
                            operands.push((
                                operand,
                                syntax_trees::expression::StaticMachineArgument {
                                    path: syntax
                                        .expressions
                                        .identifier_path_members(*members)
                                        .into(),
                                    application: Some(application.clone()),
                                    ..Default::default()
                                },
                            ));
                        } else if let ExpressionNode::Membership(membership) =
                            syntax.expressions.expression(operand)
                            && matches!(
                                classify_side(syntax, parameters, opposite),
                                Side::TypeBinder(_)
                            )
                        {
                            memberships.push((operand, *membership));
                        }
                    }
                }
                _ => {}
            }
        }
    }
    for (operand, path) in operands {
        let reference = super::static_type_arguments::argument_type(syntax, &path)?;
        syntax
            .expressions
            .replace_expression(operand, ExpressionNode::TypeExpression(reference));
    }
    for (operand, membership) in memberships {
        let base_type = match syntax.expressions.expression(membership.value) {
            ExpressionNode::TypeExpression(reference) => *reference,
            ExpressionNode::Name {
                members,
                application: None,
            } => {
                let parts = syntax.expressions.identifier_path_members(*members);
                let Some(first) = parts.first() else {
                    continue;
                };
                let mut span = first.source_span();
                if let Some(last) = parts.last() {
                    span.span.end = last.source_span().span.end;
                }
                let name = Identifier::new(parts.joined_path_in(syntax), span);
                syntax
                    .type_references
                    .insert(TypeReferenceNode::Named(name))
            }
            _ => continue,
        };
        let domain_parts = syntax
            .expressions
            .identifier_path_members(membership.domain);
        let Some(first) = domain_parts.first() else {
            continue;
        };
        let mut domain_span = first.source_span();
        if let Some(last) = domain_parts.last() {
            domain_span.span.end = last.source_span().span.end;
        }
        let domain_name = Identifier::new(domain_parts.joined_path_in(syntax), domain_span);
        let mut constraints = arena::HandleSpan::empty();
        constraints.push_contiguous(syntax.type_references.append_constraint(
            syntax_trees::types::TypeConstraintNode::Domain(
                syntax_trees::types::DomainConstraint {
                    name: domain_name,
                    arguments: membership.domain_arguments,
                },
            ),
        ));
        let reference = syntax
            .type_references
            .insert(TypeReferenceNode::Constrained {
                base_type,
                constraints,
            });
        syntax
            .expressions
            .replace_expression(operand, ExpressionNode::TypeExpression(reference));
    }
    Ok(())
}

fn classify_side(
    syntax: &SyntaxTrees,
    parameters: &[TypeParameter],
    expression: ExpressionHandle,
) -> Side {
    match syntax.expressions.expression(expression) {
        ExpressionNode::Borrow(_) | ExpressionNode::ArrayLiteral(_) => {
            Side::AmbiguousTypeOperand(expression)
        }
        ExpressionNode::TypeExpression(reference) => Side::TypeStructure(*reference),
        ExpressionNode::Name {
            members: path,
            application: path_application,
        } if path_application.is_none() => {
            let members = syntax.expressions.identifier_path_members(path.to_owned());
            if let [member] = members
                && let Some((index, kind)) = binder_index(syntax, parameters, member.as_str(syntax))
            {
                return if matches!(kind, TypeParameterKind::Type) {
                    Side::TypeBinder(index)
                } else {
                    Side::ValueBinder(index)
                };
            }
            let Some(first) = members.first() else {
                return Side::Other("an absent name");
            };
            let mut span = first.source_span();
            span.span.end = members
                .last()
                .expect("name has a first member")
                .source_span()
                .span
                .end;
            Side::ClosedName(Identifier::new(members.joined_path_in(syntax), span))
        }
        _ => Side::Other("a value expression"),
    }
}

fn describe_side(syntax_trees: &SyntaxTrees, parameters: &[TypeParameter], side: &Side) -> String {
    match side {
        Side::AmbiguousTypeOperand(_) => "a reference or slice operand".to_owned(),
        Side::TypeStructure(_) => "a type structure".to_owned(),
        Side::TypeBinder(index) => format!(
            "type binder `{}`",
            parameters[*index].name.as_str(syntax_trees)
        ),
        Side::ValueBinder(index) => {
            format!(
                "value binder `{}`",
                parameters[*index].name.as_str(syntax_trees)
            )
        }
        Side::ClosedName(name) => format!("`{}`", name.as_str(syntax_trees)),

        Side::Other(what) => (*what).to_owned(),
    }
}

fn equation_shape(
    syntax: &SyntaxTrees,
    parameters: &[TypeParameter],
    binder: usize,
    other: Side,
    span: SourceSpan,
) -> EquationShape {
    let binder_name = parameters[binder].name.as_str(syntax);
    let mismatch = |description: String| EquationShape::KindMismatch { span, description };
    let structure = match other {
        Side::AmbiguousTypeOperand(expression) => {
            if let Some(reason) = type_operand_kind_error(syntax, parameters, expression) {
                return mismatch(reason.to_owned());
            }
            Structure::TypeOperand(expression)
        }
        Side::TypeStructure(reference) => Structure::TypeReference(reference),
        Side::TypeBinder(index) => Structure::Name {
            name: parameters[index].name.clone(),
            binder: Some(index),
        },
        Side::ClosedName(name) => Structure::Name { name, binder: None },
        Side::ValueBinder(index) => {
            return mismatch(format!(
                "type binder `{binder_name}` cannot equal value binder `{}`",
                parameters[index].name.as_str(syntax)
            ));
        }
        Side::Other(what) => {
            return mismatch(format!("type binder `{binder_name}` cannot equal {what}"));
        }
    };
    EquationShape::Structural {
        binder,
        structure,
        span,
    }
}

/*
    Resolve the operand's role only after the opposite side selected a declared
    type binder. Ordinary borrow/array equalities remain value propositions.
*/
fn type_operand_kind_error(
    syntax: &SyntaxTrees,
    parameters: &[TypeParameter],
    expression: ExpressionHandle,
) -> Option<&'static str> {
    match syntax.expressions.expression(expression) {
        ExpressionNode::Name {
            members: path,
            application: path_application,
        } if path_application.is_none() => {
            if let [name] = syntax.expressions.identifier_path_members(path.to_owned())
                && binder_index(syntax, parameters, name.as_str(syntax))
                    .is_some_and(|(_, kind)| !matches!(kind, TypeParameterKind::Type))
            {
                return Some("a value binder cannot supply a reference or slice element type");
            }
            None
        }
        ExpressionNode::Borrow(borrow) => {
            type_operand_kind_error(syntax, parameters, borrow.target)
        }
        ExpressionNode::ArrayLiteral(elements) => {
            let [element] = syntax.expressions.expression_handles(*elements) else {
                return Some("a slice type requires exactly one element type");
            };
            type_operand_kind_error(syntax, parameters, *element)
        }
        ExpressionNode::TypeExpression(_) => None,
        _ => Some("a value expression cannot supply a reference or slice element type"),
    }
}

fn collect_expression_binder_mentions(
    syntax: &SyntaxTrees,
    expression: ExpressionHandle,
    parameters: &[String],
    mentions: &mut Vec<usize>,
) {
    if !expression.is_valid() {
        return;
    }
    match syntax.expressions.expression(expression) {
        ExpressionNode::Borrow(borrow) => {
            collect_expression_binder_mentions(syntax, borrow.target, parameters, mentions);
        }
        ExpressionNode::ArrayLiteral(elements) => {
            for element in syntax.expressions.expression_handles(*elements) {
                collect_expression_binder_mentions(syntax, *element, parameters, mentions);
            }
        }
        ExpressionNode::TypeExpression(reference) => {
            collect_binder_mentions(syntax, *reference, parameters, mentions);
        }
        ExpressionNode::Name {
            members: path,
            application: path_application,
        } => {
            if let Some(application) = &path_application {
                for argument in &application.arguments {
                    collect_static_argument_binder_mentions(syntax, argument, parameters, mentions);
                }
                if let Some(member) = syntax.expressions.static_member(application.member) {
                    collect_static_argument_binder_mentions(syntax, member, parameters, mentions);
                }
            }
            if let [member] = syntax.expressions.identifier_path_members(path.to_owned())
                && let Some(index) = parameters
                    .iter()
                    .position(|parameter| parameter == member.as_str(syntax))
            {
                mentions.push(index);
            }
        }
        ExpressionNode::Binary(binary) => {
            collect_expression_binder_mentions(syntax, binary.left, parameters, mentions);
            collect_expression_binder_mentions(syntax, binary.right, parameters, mentions);
        }
        ExpressionNode::Unary(unary) => {
            collect_expression_binder_mentions(syntax, unary.operand, parameters, mentions);
        }
        ExpressionNode::Indexed(indexed) => {
            collect_expression_binder_mentions(syntax, indexed.collection, parameters, mentions);
            collect_expression_binder_mentions(syntax, indexed.index, parameters, mentions);
        }
        ExpressionNode::Range(range) => {
            collect_expression_binder_mentions(syntax, range.start, parameters, mentions);
            collect_expression_binder_mentions(syntax, range.end, parameters, mentions);
        }
        ExpressionNode::Member(member) => {
            collect_expression_binder_mentions(syntax, member.receiver, parameters, mentions);
        }
        ExpressionNode::Call(call) => {
            collect_expression_binder_mentions(syntax, call.callee, parameters, mentions);
            collect_expression_binder_mentions(syntax, call.receiver, parameters, mentions);
            if let Some(index) = parameters
                .iter()
                .position(|parameter| parameter == call.target.as_str(syntax))
            {
                mentions.push(index);
            }
            for argument in &call.machine_arguments {
                collect_static_argument_binder_mentions(syntax, argument, parameters, mentions);
            }
            for argument in syntax.expressions.expression_handles(call.arguments) {
                collect_expression_binder_mentions(syntax, *argument, parameters, mentions);
            }
        }
        _ => {}
    }
}

fn collect_static_argument_binder_mentions(
    syntax: &SyntaxTrees,
    argument: &syntax_trees::expression::StaticMachineArgument,
    parameters: &[String],
    mentions: &mut Vec<usize>,
) {
    if argument.type_reference.is_valid() {
        collect_binder_mentions(syntax, argument.type_reference, parameters, mentions);
    }
    let name = match (&*argument.path, &argument.evidence_projection) {
        ([name], _) => Some(name),
        (_, Some(projection)) => Some(&projection.term),
        _ => None,
    };
    if let Some(name) = name
        && let Some(index) = parameters
            .iter()
            .position(|parameter| parameter == name.as_str(syntax))
    {
        mentions.push(index);
    }
    if let Some(application) = &argument.application {
        for argument in &application.arguments {
            collect_static_argument_binder_mentions(syntax, argument, parameters, mentions);
        }
        if let Some(member) = syntax.expressions.static_member(application.member) {
            collect_static_argument_binder_mentions(syntax, member, parameters, mentions);
        }
    }
}

/*
    Declaration-neutral inputs for structural equation completion. Data and
    machine applications retain their own selection and publication owners.
*/
#[derive(Clone, Copy)]
pub(crate) struct EquationTemplate<'template> {
    pub(crate) kind: &'static str,
    pub(crate) name: &'template str,
    pub(crate) parameters: arena::HandleSpan<TypeParameter>,
    /* Fresh invocation regions, separate from runtime generic arguments. */
    pub(crate) invocation_lifetimes: &'template [Identifier],
    pub(crate) parameter_names: &'template [String],
    pub(crate) const_parameter_types: &'template [Option<TypeReferenceHandle>],
    pub(crate) type_equations: &'template [TypeEquation],
}

pub(crate) fn complete_equation_arguments(
    syntax: &mut SyntaxTrees,
    base_info: EquationTemplate<'_>,
    base_name: &Identifier,
    supplied: &[TypeReferenceHandle],
    selection: Option<&declaration_selection::ConstantSelection>,
) -> Result<Vec<TypeReferenceHandle>, Diagnostic> {
    complete_equation_arguments_with_types(syntax, base_info, base_name, supplied, &[], selection)
}

/*
    Ordinary call types and declaration equations share one substitution. The
    exact formal/actual observations come from selected declarations, never
    runtime elements or compatible value bounds. Explicit arguments are fixed
    before compatibility; only patterns mentioning an omitted binder contribute
    inference, and every such occurrence is checked even after it is bound.
    Canonical generics.md (e3d20c0c1f44d36ac6221811e46446975bea57e8):
    "All applicable occurrences must be consistent, not just the first one visited."
    "Inference selects arguments before checking ordinary compatibility."
*/
pub(crate) fn complete_equation_arguments_with_types(
    syntax: &mut SyntaxTrees,
    base_info: EquationTemplate<'_>,
    base_name: &Identifier,
    supplied: &[TypeReferenceHandle],
    ordinary_types: &[(TypeReferenceHandle, TypeReferenceHandle)],
    selection: Option<&declaration_selection::ConstantSelection>,
) -> Result<Vec<TypeReferenceHandle>, Diagnostic> {
    let bindings = {
        let mut solver = Solver::new(&mut *syntax, base_info, base_name, supplied, selection);
        let mut mentions = Vec::new();
        for &(formal, actual) in ordinary_types {
            mentions.clear();
            collect_binder_mentions(
                solver.syntax,
                formal,
                base_info.parameter_names,
                &mut mentions,
            );
            if mentions.iter().any(|index| *index >= supplied.len()) {
                solver.match_type_structure(formal, actual, base_name.source_span())?;
            }
        }
        solver.solve()?;
        solver.bindings
    };
    let mut tuple = Vec::with_capacity(bindings.len());
    tuple.extend_from_slice(supplied);
    for binding in bindings.into_iter().skip(supplied.len()) {
        let node = match binding {
            Some(Binding::Type(handle)) => {
                tuple.push(handle);
                continue;
            }
            Some(Binding::NamedType(name)) => {
                TypeReferenceNode::Named(Identifier::new(name.as_str(syntax), name.source_span()))
            }
            Some(Binding::Integer(value)) => {
                TypeReferenceNode::Named(Identifier::generated(value.to_string()))
            }
            Some(Binding::Boolean(value)) => TypeReferenceNode::Named(Identifier::generated(
                CanonicalConstValue::boolean(value).atom(),
            )),
            Some(Binding::Constant(reference)) => {
                tuple.push(reference);
                continue;
            }
            None => {
                unreachable!("solving binds every omitted binder or rejects")
            }
        };
        tuple.push(syntax.tables.type_references.insert(node));
    }
    Ok(tuple)
}

/*
    Instantiate a selected signature from its already completed argument tuple.
    This is the same constructor traversal used to synthesize an equation's
    omitted type, so composing a generic call cannot erase index/carrier identity
    or reconstruct a type from the callee's implementation or runtime contents.
*/
pub(crate) fn materialize_completed_type(
    syntax: &mut SyntaxTrees,
    base_info: EquationTemplate<'_>,
    base_name: &Identifier,
    arguments: &[TypeReferenceHandle],
    result: TypeReferenceHandle,
    selection: Option<&declaration_selection::ConstantSelection>,
) -> Result<TypeReferenceHandle, Diagnostic> {
    let mut solver = Solver::new(syntax, base_info, base_name, arguments, selection);
    solver
        .construct_type_structure(result, base_name.source_span())?
        .ok_or_else(|| {
            solver.reject("retains an undetermined result type after argument inference".to_owned())
        })
}

#[derive(Clone)]
enum Binding {
    /* A supplied or forwarded type argument. */
    Type(TypeReferenceHandle),
    /*
        A type binder recovered from a closed name equation; materialized as a
        fresh `Named` leaf once solving completes.
    */
    NamedType(Identifier),
    Integer(BigInt),
    /* Boolean index identity never participates in integer endpoint arithmetic. */
    Boolean(bool),
    /*
        A canonical non-scalar index retains its original reference, including
        declaration/expression custody. Its identity never enters endpoint arithmetic.
    */
    Constant(TypeReferenceHandle),
}

enum Outcome {
    Settled,
    Deferred,
}

struct Solver<'a, 's> {
    /* Constructing an omitted type argument appends its ordinary type tree. */
    syntax: &'a mut SyntaxTrees,
    base_info: EquationTemplate<'a>,
    base_name: &'a Identifier,
    selection: Option<&'a declaration_selection::ConstantSelection<'s>>,
    supplied_count: usize,
    bindings: Vec<Option<Binding>>,
    settled: Vec<bool>,
}

impl<'a, 's> Solver<'a, 's> {
    fn new(
        syntax: &'a mut SyntaxTrees,
        base_info: EquationTemplate<'a>,
        base_name: &'a Identifier,
        supplied: &[TypeReferenceHandle],
        selection: Option<&'a declaration_selection::ConstantSelection<'s>>,
    ) -> Self {
        let mut bindings = vec![None; base_info.parameter_names.len()];
        for (index, argument) in supplied.iter().enumerate() {
            bindings[index] = Some(if base_info.const_parameter_types[index].is_some() {
                match syntax.tables.type_references.type_reference(*argument) {
                    TypeReferenceNode::Named(value) => {
                        if let Some(value) = normalized_boolean_argument(value.as_str(syntax)) {
                            Binding::Boolean(value)
                        } else {
                            value
                                .as_str(syntax)
                                .parse::<i128>()
                                .map_or(Binding::Constant(*argument), |value| {
                                    Binding::Integer(BigInt::from_i128(value))
                                })
                        }
                    }
                    _ => Binding::Constant(*argument),
                }
            } else {
                Binding::Type(*argument)
            });
        }
        Self {
            syntax,
            base_info,
            base_name,
            selection,
            supplied_count: supplied.len(),
            bindings,
            settled: vec![false; base_info.type_equations.len()],
        }
    }

    fn reject(&self, message: String) -> Diagnostic {
        Diagnostic::error(format!(
            "generic {} `{}` {message}",
            self.base_info.kind, self.base_info.name
        ))
        .with_refusal_kind(diagnostics::ResolutionRefusalKind::StructuralEquationConflict)
        .with_source_span(self.base_name.source_span())
    }

    fn binder_name(&self, index: usize) -> &str {
        self.base_info.parameter_names[index].as_str()
    }

    fn solve(&mut self) -> Result<(), Diagnostic> {
        loop {
            let mut progress = false;
            for index in 0..self.base_info.type_equations.len() {
                if self.settled[index] {
                    continue;
                }
                let equation = &self.base_info.type_equations[index];
                if let Outcome::Settled = self.apply(equation)? {
                    self.settled[index] = true;
                    progress = true;
                }
            }
            if !progress {
                break;
            }
        }
        if let Some(index) = self.bindings.iter().position(Option::is_none) {
            let binder = self.binder_name(index);
            if self.defined_through_cycle(index) {
                return Err(self.reject(format!(
                    "requires equations define `{binder}` through itself; supply the argument explicitly"
                )));
            }
            return Err(self.reject(format!(
                "cannot determine `{binder}` from its requires equations; supply the argument explicitly"
            )));
        }
        if let Some(index) = self.settled.iter().position(|settled| !settled) {
            if let EquationShape::Boolean { span, .. } = &self.base_info.type_equations[index].shape
            {
                return Err(self
                    .reject(
                        "requires type predicate cannot be decided from the supplied arguments"
                            .to_owned(),
                    )
                    .with_source_span(*span));
            }
            let EquationShape::Structural { binder, span, .. } =
                &self.base_info.type_equations[index].shape
            else {
                unreachable!("kind mismatches reject when applied");
            };
            return Err(self
                .reject(format!(
                    "requires equation on `{}` cannot be decided from the supplied arguments",
                    self.binder_name(*binder)
                ))
                .with_source_span(*span));
        }
        Ok(())
    }

    fn equations_defining(&self, binder: usize) -> impl Iterator<Item = &Structure> {
        self.base_info
            .type_equations
            .iter()
            .filter_map(move |equation| match &equation.shape {
                EquationShape::Structural {
                    binder: defined,
                    structure,
                    ..
                } if *defined == binder => Some(structure),
                _ => None,
            })
    }

    /*
        Whether following `binder == structure` edges from `start` returns to
        `start`: the binder is defined through itself.
    */
    fn defined_through_cycle(&self, start: usize) -> bool {
        let mut stack = vec![start];
        let mut visited = Vec::new();
        let mut mentions = Vec::new();
        while let Some(node) = stack.pop() {
            for structure in self.equations_defining(node) {
                mentions.clear();
                structure.collect_binder_mentions(
                    self.syntax,
                    self.base_info.parameter_names,
                    &mut mentions,
                );
                for &mention in &mentions {
                    if mention == start {
                        return true;
                    }
                    if !visited.contains(&mention) {
                        visited.push(mention);
                        stack.push(mention);
                    }
                }
            }
        }
        false
    }

    fn apply(&mut self, equation: &TypeEquation) -> Result<Outcome, Diagnostic> {
        match &equation.shape {
            EquationShape::Boolean {
                operator,
                operands,
                span,
            } => {
                equation.validate_names(self.syntax, self.selection)?;
                if matches!(operator, TypeBooleanOperator::And) {
                    let mut settled = true;
                    for operand in operands {
                        settled &= matches!(self.apply(operand)?, Outcome::Settled);
                    }
                    return Ok(if settled {
                        Outcome::Settled
                    } else {
                        Outcome::Deferred
                    });
                }
                if matches!(operator, TypeBooleanOperator::Or)
                    && let [left, right] = operands.as_slice()
                {
                    // Only a refuted alternative lets the other one recover arguments.
                    // Two live alternatives still need an independently determined tuple.
                    let selected = match (
                        self.has_distinct_constructors(left)?,
                        self.has_distinct_constructors(right)?,
                    ) {
                        (false, true) => Some((left, right)),
                        (true, false) => Some((right, left)),
                        _ => None,
                    };
                    if let Some((selected, excluded)) = selected {
                        let outcome = self.apply(selected)?;
                        // A false alternative must still form a well-typed predicate.
                        self.predicate_value(excluded)?;
                        return Ok(outcome);
                    }
                }
                match self.predicate_value(equation)? {
                    Some(true) => Ok(Outcome::Settled),
                    Some(false) => Err(self
                        .reject(
                            "requires type predicate does not hold for the supplied arguments"
                                .to_owned(),
                        )
                        .with_source_span(*span)),
                    None => Ok(Outcome::Deferred),
                }
            }
            EquationShape::KindMismatch { span, description } => Err(self
                .reject(format!(
                    "requires equation mixes type and value kinds: {description}"
                ))
                .with_source_span(*span)),
            EquationShape::Structural {
                binder,
                structure,
                span,
            } => {
                if let Structure::Name { name, binder: None } = structure {
                    validate_closed_name_type(self.syntax, self.selection, name)
                        .map_err(|reason| self.reject(reason).with_source_span(*span))?;
                }
                if structure
                    .binder_mentions(self.syntax, self.base_info.parameter_names)
                    .contains(binder)
                {
                    return Err(self
                        .reject(format!(
                            "requires equations define `{}` through itself; supply the argument explicitly",
                            self.binder_name(*binder)
                        ))
                        .with_source_span(*span));
                }
                match &self.bindings[*binder] {
                    Some(Binding::Type(handle)) => {
                        let handle = *handle;
                        self.match_structure(*binder, handle, structure, *span)
                    }
                    Some(Binding::NamedType(name)) => {
                        let Structure::Name {
                            name: other,
                            binder: other_binder,
                        } = structure
                        else {
                            return Err(self
                                .reject(format!(
                                    "cannot construct type binder `{}` from its requires equation; supply the argument explicitly",
                                    self.binder_name(*binder)
                                ))
                                .with_source_span(*span));
                        };
                        let expected = closed_name_identity(self.syntax, self.selection, name);
                        self.match_name(*binder, expected, other, *other_binder, *span)
                    }
                    Some(Binding::Integer(_) | Binding::Boolean(_) | Binding::Constant(_)) => Err(self
                        .reject(format!(
                            "requires equation mixes type and value kinds: type binder `{}` received a value argument",
                            self.binder_name(*binder)
                        ))
                        .with_source_span(*span)),
                    None => self.recover_binder(*binder, structure, *span),
                }
            }
        }
    }

    fn has_distinct_constructors(&mut self, equation: &TypeEquation) -> Result<bool, Diagnostic> {
        if let EquationShape::Boolean {
            operator, operands, ..
        } = &equation.shape
            && let [left, right] = operands.as_slice()
        {
            let left = self.has_distinct_constructors(left)?;
            let right = self.has_distinct_constructors(right)?;
            return Ok(match operator {
                TypeBooleanOperator::And => left || right,
                TypeBooleanOperator::Or => left && right,
                TypeBooleanOperator::Not => false,
            });
        }
        let EquationShape::Structural {
            binder,
            structure,
            span,
        } = &equation.shape
        else {
            return Ok(false);
        };
        let Some(Binding::Type(actual)) = self.bindings[*binder] else {
            return Ok(false);
        };
        let pattern = match structure {
            Structure::TypeReference(reference) => *reference,
            Structure::TypeOperand(expression) => {
                self.type_operand_reference(*expression, *span)?
            }
            Structure::Name { .. } => return Ok(false),
        };
        self.distinct_constructors(actual, pattern, *span)
    }

    /*
        Decide a condition without using an alternative as inference. Reuse the
        ordinary structural constructor, restoring the original binder before
        observing either outcome. Every leaf is formed, including on an arm
        whose Boolean value is already determined by its sibling.
    */
    fn predicate_value(&mut self, equation: &TypeEquation) -> Result<Option<bool>, Diagnostic> {
        match &equation.shape {
            EquationShape::Boolean {
                operator, operands, ..
            } => match (*operator, operands.as_slice()) {
                (TypeBooleanOperator::Not, [operand]) => {
                    Ok(self.predicate_value(operand)?.map(|value| !value))
                }
                (TypeBooleanOperator::And, [left, right]) => {
                    let left = self.predicate_value(left)?;
                    let right = self.predicate_value(right)?;
                    Ok(match (left, right) {
                        (Some(left), Some(right)) => Some(left && right),
                        _ => None,
                    })
                }
                (TypeBooleanOperator::Or, [left, right]) => {
                    let left = self.predicate_value(left)?;
                    let right = self.predicate_value(right)?;
                    Ok(match (left, right) {
                        (Some(left), Some(right)) => Some(left || right),
                        _ => None,
                    })
                }
                _ => {
                    for operand in operands {
                        self.predicate_value(operand)?;
                    }
                    Ok(None)
                }
            },
            EquationShape::Structural {
                binder,
                structure,
                span,
            } => {
                let actual = self.bindings[*binder].clone();
                let formed = self.recover_binder(*binder, structure, *span);
                let expected = std::mem::replace(&mut self.bindings[*binder], actual);
                let formed = formed?;
                if self.has_distinct_constructors(equation)? {
                    return Ok(Some(false));
                }
                if matches!(formed, Outcome::Deferred) {
                    return Ok(None);
                }
                let Some(actual) =
                    self.predicate_binding_identity(self.bindings[*binder].as_ref(), *span)?
                else {
                    return Ok(None);
                };
                let Some(expected) = self.predicate_binding_identity(expected.as_ref(), *span)?
                else {
                    return Ok(None);
                };
                Ok(Some(actual == expected))
            }
            EquationShape::KindMismatch { .. } => {
                equation.validate_kind("declaration")?;
                unreachable!("kind mismatch must refuse")
            }
        }
    }

    fn predicate_binding_identity(
        &self,
        binding: Option<&Binding>,
        span: SourceSpan,
    ) -> Result<Option<ClosedArgumentIdentity>, Diagnostic> {
        let identity = match binding {
            None => return Ok(None),
            Some(Binding::Type(reference)) => {
                closed_argument_identity(self.syntax, self.selection, *reference, false)
            }
            Some(Binding::NamedType(name)) => {
                validate_closed_name_type(self.syntax, self.selection, name)
                    .map_err(|reason| self.reject(reason).with_source_span(span))?;
                closed_name_identity(self.syntax, self.selection, name)
            }
            Some(Binding::Integer(_) | Binding::Boolean(_) | Binding::Constant(_)) => {
                return Err(self
                    .reject("requires type predicate received a value operand".to_owned())
                    .with_source_span(span));
            }
        };
        identity.map(Some).ok_or_else(|| {
            self.reject(
                "requires type predicate operand has no complete exact type identity".to_owned(),
            )
            .with_source_span(span)
        })
    }

    /*
        The binder side is unbound: a closed name, an already bound type
        binder, or the equation's own type structure defines it.
    */
    fn recover_binder(
        &mut self,
        binder: usize,
        structure: &Structure,
        span: SourceSpan,
    ) -> Result<Outcome, Diagnostic> {
        let (name, other) = match structure {
            Structure::TypeOperand(expression) => {
                let pattern = self.type_operand_reference(*expression, span)?;
                let Some(reference) = self.construct_type_structure(pattern, span)? else {
                    return Ok(Outcome::Deferred);
                };
                self.bindings[binder] = Some(Binding::Type(reference));
                return Ok(Outcome::Settled);
            }
            Structure::TypeReference(reference) => {
                let Some(reference) = self.construct_type_structure(*reference, span)? else {
                    return Ok(Outcome::Deferred);
                };
                self.bindings[binder] = Some(Binding::Type(reference));
                return Ok(Outcome::Settled);
            }
            Structure::Name {
                name,
                binder: other,
            } => (name, other),
        };
        let binding = match other {
            None => Binding::NamedType(name.clone()),
            Some(other) => match &self.bindings[*other] {
                Some(Binding::Type(handle)) => Binding::Type(*handle),
                Some(Binding::NamedType(name)) => Binding::NamedType(name.clone()),
                Some(Binding::Integer(_) | Binding::Boolean(_) | Binding::Constant(_)) => {
                    unreachable!("a type binder holds a type binding")
                }
                None => return Ok(Outcome::Deferred),
            },
        };
        self.bindings[binder] = Some(binding);
        Ok(Outcome::Settled)
    }

    fn match_structure(
        &mut self,
        binder: usize,
        handle: TypeReferenceHandle,
        structure: &Structure,
        span: SourceSpan,
    ) -> Result<Outcome, Diagnostic> {
        match structure {
            Structure::TypeOperand(expression) => {
                let pattern = self.type_operand_reference(*expression, span)?;
                self.match_type_structure(pattern, handle, span)?;
                Ok(Outcome::Settled)
            }
            Structure::TypeReference(reference) => {
                self.match_type_structure(*reference, handle, span)?;
                Ok(Outcome::Settled)
            }
            Structure::Name {
                name,
                binder: other,
            } => {
                self.require_lifetime_free_argument(handle, span)?;
                let actual = closed_argument_identity(self.syntax, self.selection, handle, false);
                self.match_name(binder, actual, name, *other, span)
            }
        }
    }

    fn match_name(
        &mut self,
        binder: usize,
        actual: Option<ClosedArgumentIdentity>,
        name: &Identifier,
        other: Option<usize>,
        span: SourceSpan,
    ) -> Result<Outcome, Diagnostic> {
        let expected = match other {
            None => closed_name_identity(self.syntax, self.selection, name),
            Some(index) => match &self.bindings[index] {
                None => {
                    self.bindings[index] = Some(match self.bindings[binder].clone() {
                        Some(binding) => binding,
                        None => unreachable!("the binder side is bound before matching"),
                    });
                    return Ok(Outcome::Settled);
                }
                Some(Binding::Type(bound)) => {
                    let bound = *bound;
                    self.require_lifetime_free_argument(bound, span)?;
                    closed_argument_identity(self.syntax, self.selection, bound, false)
                }
                Some(Binding::NamedType(bound)) => {
                    closed_name_identity(self.syntax, self.selection, bound)
                }
                Some(Binding::Integer(_) | Binding::Boolean(_) | Binding::Constant(_)) => {
                    unreachable!("a type binder holds a type binding")
                }
            },
        };
        match (expected, actual) {
            (Some(expected), Some(actual)) if expected == actual => Ok(Outcome::Settled),
            (Some(_), Some(_)) => {
                let binder_name = self.binder_name(binder);
                Err(self
                    .reject(format!(
                        "requires equation on `{binder_name}` does not hold: the supplied `{binder_name}` argument is not `{}`",
                        name.as_str(self.syntax)
                    ))
                    .with_source_span(span))
            }
            _ => {
                let binder_name = self.binder_name(binder);
                Err(self
                    .reject(format!(
                        "requires equation on `{binder_name}` cannot be decided: `{}` or the supplied `{binder_name}` argument does not name a closed type",
                        name.as_str(self.syntax)
                    ))
                    .with_source_span(span))
            }
        }
    }

    fn bind_integer(
        &mut self,
        index: usize,
        value: BigInt,
        span: SourceSpan,
    ) -> Result<(), Diagnostic> {
        match &self.bindings[index] {
            Some(Binding::Integer(existing)) if *existing == value => Ok(()),
            Some(Binding::Integer(existing)) => {
                let name = self.binder_name(index);
                Err(self
                    .reject(if index < self.supplied_count {
                        format!(
                            "requires equation binds `{name}` to {value} but its explicit argument is {existing}"
                        )
                    } else {
                        format!("requires equations bind `{name}` to both {existing} and {value}")
                    })
                    .with_source_span(span))
            }
            Some(Binding::Boolean(_) | Binding::Constant(_)) => {
                let name = self.binder_name(index);
                Err(self
                    .reject(format!(
                        "requires equation mixes type and value kinds: const binder `{name}` holds a non-integer argument"
                    ))
                    .with_source_span(span))
            }
            Some(Binding::Type(_) | Binding::NamedType(_)) => {
                unreachable!("classification admits only value binders as endpoints")
            }
            None => {
                let Some(parameter_type) = self.base_info.const_parameter_types[index] else {
                    let name = self.binder_name(index);
                    return Err(self
                        .reject(format!(
                            "requires equation cannot recover `{name}` statically: it is a runtime-capable value binder, not a `const` binder"
                        ))
                        .with_source_span(span));
                };
                let Some(type_name) = self
                    .syntax
                    .tables
                    .type_references
                    .type_reference(parameter_type)
                    .as_named()
                else {
                    let name = self.binder_name(index);
                    return Err(self
                        .reject(format!(
                            "requires equation mixes type and value kinds: const binder `{name}` is not a builtin integer"
                        ))
                        .with_source_span(span));
                };
                let Some((minimum, maximum)) = const_binder_envelope(type_name.as_str(self.syntax))
                else {
                    let name = self.binder_name(index);
                    return Err(self
                        .reject(format!(
                            "requires equation mixes type and value kinds: const binder `{name}` of type `{}` cannot hold a range endpoint",
                            type_name.as_str(self.syntax)
                        ))
                        .with_source_span(span));
                };
                if value < minimum || value > maximum {
                    let name = self.binder_name(index);
                    return Err(self
                        .reject(format!(
                            "requires equation binds `{name}` to {value}, outside its declared `{}`",
                            type_name.as_str(self.syntax)
                        ))
                        .with_source_span(span));
                }
                self.bindings[index] = Some(Binding::Integer(value));
                Ok(())
            }
        }
    }
}

/*
    Only already closed Boolean spelling or the shared canonical value atom.
    Constructor matching does not evaluate expressions or reinterpret integers.
*/
pub(super) fn normalized_boolean_argument(text: &str) -> Option<bool> {
    if let Some(value) = boolean_literal_spelling(text) {
        return Some(value);
    }
    let value = CanonicalConstValue::from_atom(text)?;
    if value.type_name != "bool" {
        return None;
    }
    match value.decode_encoding()? {
        DecodedCanonicalConstValue::Boolean(value) => Some(value),
        _ => None,
    }
}

pub(super) fn const_binder_envelope(type_name: &str) -> Option<(BigInt, BigInt)> {
    let (minimum, maximum) = LandedIntegerType::from_name(type_name)?.bounds()?;
    Some((BigInt::from_i128(minimum), BigInt::from_i128(maximum)))
}
