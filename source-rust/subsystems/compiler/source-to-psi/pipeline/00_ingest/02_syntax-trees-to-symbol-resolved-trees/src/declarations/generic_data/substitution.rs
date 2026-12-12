use bignum::BigInt;
/* Member and type-reference substitution. */
use super::{SortedMap, SortedSet};
use crate::declarations::declaration_selection;
use crate::declarations::generic_data::ClosedArgumentIdentity;
use crate::declarations::generic_data::EvaluatedConst;
use crate::declarations::generic_data::evaluate_const_argument_expression;
use crate::declarations::generic_data::generic_const_integer_types;
use crate::declarations::generic_data::selected_data_item;
use crate::tables::syntax_expressions;
use crate::tables::syntax_items;
use crate::tables::syntax_type_references;
use arena::Handle;
use arena::HandleSpan;
use diagnostics::Diagnostic;
use numeric_literals::IntegerLiteral;
use numeric_literals::IntegerRadix;
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::BinaryOperator;
use syntax_trees::expression::ExpressionHandle;
use syntax_trees::expression::ExpressionNode;
use syntax_trees::expression::UnaryOperator;
use syntax_trees::identifier::Identifier;
use syntax_trees::item::DataMember;
use syntax_trees::item::ProofFact;
use syntax_trees::types::DomainConstraint;
use syntax_trees::types::FixedArrayLength;
use syntax_trees::types::TypeConstraintNode;
use syntax_trees::types::TypeReferenceHandle;
use syntax_trees::types::TypeReferenceNode;

/*
    Close the copied type graph in any declaration, including type payloads
    nested inside range expressions and static applications. Replacing only
    field roots leaves those copied children referring to erased binders.
*/
pub(super) fn substitute_copied_type_names(
    syntax: &mut SyntaxTrees,
    copied_names: impl IntoIterator<Item = (TypeReferenceHandle, String)>,
    substitution: &SortedMap<String, TypeReferenceHandle>,
) {
    if substitution.is_empty() {
        return;
    }
    for (handle, name) in copied_names {
        let Some(argument) = substitution.get(&name) else {
            continue;
        };
        let replacement = syntax.type_references.type_reference(*argument).clone();
        syntax
            .type_references
            .replace_type_reference(handle, replacement);
        let application = syntax.type_references.generic_application_origin(*argument);
        if application.is_valid() {
            syntax
                .type_references
                .retain_generic_application_origin(handle, application);
        }
        syntax
            .type_references
            .retain_copied_operand_owner(*argument, handle);
    }
}

/*
    Clone a member with the type parameters substituted. Only reached for a base
    `base_is_fully_monomorphizable` accepted. A field that IS a parameter points
    at the argument; a NESTED generic (`a: Box<T>`) becomes a fresh concrete
    spelling (`Box<i32>`) the fixpoint monomorphizes; a parameter-free field is
    shared unchanged.
*/
pub(crate) fn substitute_member(
    syntax: &mut SyntaxTrees,
    snapshot: &SyntaxTrees,
    member: DataMember,
    substitution: &SortedMap<String, TypeReferenceHandle>,
    impossible_variants: &SortedSet<String>,
    selection: Option<&crate::declarations::declaration_selection::ConstantSelection>,
    warnings: &mut Vec<Diagnostic>,
) -> Result<DataMember, Diagnostic> {
    let member = match member {
        DataMember::Field(field) => DataMember::Field(substitute_data_field(
            syntax,
            snapshot,
            field,
            substitution,
            selection,
            warnings,
        )),
        DataMember::Variant(mut variant) => {
            variant.payload = if variant.payload.is_empty() {
                HandleSpan::empty()
            } else {
                let mut first = Handle::invalid();
                let mut count = 0u32;
                for field in syntax_items(snapshot).data_payload_fields(variant.payload) {
                    let field = substitute_data_field(
                        syntax,
                        snapshot,
                        field.clone(),
                        substitution,
                        selection,
                        warnings,
                    );
                    let handle = syntax.tables.items.append_data_payload_field(field);
                    if count == 0 {
                        first = handle;
                    }
                    count = count
                        .checked_add(1)
                        .expect("generic sum payload field count overflow");
                }
                HandleSpan::from_parts(first, count)
            };
            let mut copied_facts = HandleSpan::empty();
            for fact in variant.requires_facts.handles() {
                copied_facts.push_contiguous(syntax.copy_proof_fact_from(snapshot, fact));
            }
            variant.requires_facts = copied_facts;
            if !impossible_variants.is_empty()
                && impossible_variants.contains(variant.name.as_str(syntax))
            {
                let witness = syntax.expressions.insert(ExpressionNode::Integer(
                    IntegerLiteral::from_parts(false, IntegerRadix::Decimal, "0")
                        .expect("literal `0` is a valid integer literal"),
                ));
                let fact = syntax
                    .items
                    .append_proof_fact(ProofFact::Expression(witness));
                variant.requires_facts.push_contiguous(fact);
            }
            DataMember::Variant(variant)
        }
        DataMember::Retired(identity) => DataMember::Retired(identity),
    };
    Ok(member)
}

fn expression_mentions_in<V>(
    syntax: &SyntaxTrees,
    expression: ExpressionHandle,
    members: &SortedMap<String, V>,
) -> bool {
    match syntax.expressions.expression(expression) {
        ExpressionNode::Name {
            members: path,
            application: path_application,
        } if path_application.is_none() => {
            let [member] = syntax.expressions.identifier_path_members(*path) else {
                return false;
            };
            members.contains_key(member.as_str(syntax))
        }
        ExpressionNode::Binary(binary) => {
            expression_mentions_in(syntax, binary.left, members)
                || expression_mentions_in(syntax, binary.right, members)
        }
        ExpressionNode::Unary(unary) => expression_mentions_in(syntax, unary.operand, members),
        ExpressionNode::Integer(_)
        | ExpressionNode::Boolean(_)
        | ExpressionNode::Float(_)
        | ExpressionNode::String(_) => false,
        _ => true,
    }
}

/* Substitute and decide type equations in the complete declaration predicate. */
pub(crate) fn decide_instance_type_equalities(
    syntax: &mut SyntaxTrees,
    expression: ExpressionHandle,
    type_identities: &SortedMap<String, ClosedArgumentIdentity>,
    selection: Option<&declaration_selection::ConstantSelection>,
    instance_name: &str,
) -> Result<(), Vec<Diagnostic>> {
    if type_identities.is_empty() {
        return Ok(());
    }
    fn single_name(syntax: &SyntaxTrees, side: ExpressionHandle) -> Option<&Identifier> {
        let ExpressionNode::Name {
            members: path,
            application: path_application,
        } = syntax.expressions.expression(side)
        else {
            return None;
        };
        if path_application.is_some() {
            return None;
        }
        let [member] = syntax.expressions.identifier_path_members(*path) else {
            return None;
        };
        Some(member)
    }
    match *syntax.expressions.expression(expression) {
        ExpressionNode::Binary(binary) => {
            if matches!(
                binary.operator,
                BinaryOperator::Equal | BinaryOperator::NotEqual
            ) {
                let decided = {
                    let binder = match (
                        single_name(syntax, binary.left),
                        single_name(syntax, binary.right),
                    ) {
                        (Some(left), Some(right))
                            if type_identities.contains_key(left.as_str(syntax)) =>
                        {
                            Some((left, right))
                        }
                        (Some(left), Some(right))
                            if type_identities.contains_key(right.as_str(syntax)) =>
                        {
                            Some((right, left))
                        }
                        _ => None,
                    };
                    if let Some((parameter, other)) = binder {
                        let parameter_identity = type_identities
                            .get(parameter.as_str(syntax))
                            .expect("the gate admits only listed type binders");
                        let Some(other_identity) = closed_name_identity(syntax, selection, other)
                        else {
                            return Err(vec![
                                Diagnostic::error(format!(
                                    "data constraint on generic instance `{instance_name}` cannot decide `{}`: the opposite side does not name a closed type",
                                    parameter.as_str(syntax),
                                ))
                                .with_refusal_kind(
                                    diagnostics::ResolutionRefusalKind::StructuralEquationConflict,
                                ),
                            ]);
                        };
                        let equal = *parameter_identity == other_identity;
                        Some(match binary.operator {
                            BinaryOperator::Equal => equal,
                            BinaryOperator::NotEqual => !equal,
                            _ => unreachable!("the equality check above admits only == or !="),
                        })
                    } else {
                        None
                    }
                };
                if let Some(holds) = decided {
                    syntax
                        .expressions
                        .replace_expression(expression, ExpressionNode::Boolean(holds));
                    return Ok(());
                }
            }
            for operand in [binary.left, binary.right] {
                decide_instance_type_equalities(
                    syntax,
                    operand,
                    type_identities,
                    selection,
                    instance_name,
                )?;
            }
            Ok(())
        }
        ExpressionNode::Unary(unary) => decide_instance_type_equalities(
            syntax,
            unary.operand,
            type_identities,
            selection,
            instance_name,
        ),
        _ => Ok(()),
    }
}

/*
    Fold each `self in Type::Case` atom of a copied data `requires` against
    the instance's impossible-case roster: a case the replay refuted has no
    admissible value on this carrier, so the atom is a constant `false` and
    the surrounding `&&`/`||`/`!` propagate the literals it leaves behind.
    The impossible case has no structural representation on the closed
    instance, so the atom must not survive to lowering as a membership;
    possible-case memberships stay symbolic -- `self`'s case is not known
    inside the fact, and they remain the terms the carrier must satisfy.
*/
pub(crate) fn fold_impossible_case_memberships(
    syntax: &mut SyntaxTrees,
    expression: ExpressionHandle,
    type_name: &str,
    impossible_variants: &SortedSet<String>,
) {
    if impossible_variants.is_empty() {
        return;
    }
    match *syntax.expressions.expression(expression) {
        ExpressionNode::Membership(membership) => {
            let is_self = matches!(
                syntax.expressions.expression(membership.value),
                ExpressionNode::Name { members: path, application: path_application }
                    if path_application.is_none() && matches!(
                        syntax.expressions.identifier_path_members(*path),
                        [member] if member.as_str(syntax) == "self"
                    )
            );
            let impossible_case = matches!(
                syntax.expressions.identifier_path_members(membership.domain),
                [head, case]
                    if head.as_str(syntax) == type_name
                        && impossible_variants.contains(case.as_str(syntax))
            );
            if is_self && impossible_case {
                syntax
                    .expressions
                    .replace_expression(expression, ExpressionNode::Boolean(false));
            }
        }
        ExpressionNode::Binary(binary) => {
            fold_impossible_case_memberships(syntax, binary.left, type_name, impossible_variants);
            fold_impossible_case_memberships(syntax, binary.right, type_name, impossible_variants);
            fold_instance_boolean_node(syntax, expression);
        }
        ExpressionNode::Unary(unary) => {
            fold_impossible_case_memberships(syntax, unary.operand, type_name, impossible_variants);
            fold_instance_boolean_node(syntax, expression);
        }
        _ => {}
    }
}

/*
    Propagate `Boolean` literals through a copied fact's boolean skeleton
    (`x && false`, `x || true`, `!true`), replacing a decided node with its
    surviving operand's subtree so the closed instance carries only the
    terms it still owes.
*/
fn fold_instance_boolean_node(syntax: &mut SyntaxTrees, expression: ExpressionHandle) {
    let truth = |handle: ExpressionHandle| -> Option<bool> {
        match syntax.expressions.expression(handle) {
            ExpressionNode::Boolean(value) => Some(*value),
            _ => None,
        }
    };
    match *syntax.expressions.expression(expression) {
        ExpressionNode::Binary(binary) => {
            let decided = match binary.operator {
                BinaryOperator::And => match (truth(binary.left), truth(binary.right)) {
                    (Some(false), _) | (_, Some(false)) => Some(ExpressionNode::Boolean(false)),
                    (Some(true), _) => Some(syntax.expressions.expression(binary.right).clone()),
                    (_, Some(true)) => Some(syntax.expressions.expression(binary.left).clone()),
                    _ => None,
                },
                BinaryOperator::Or => match (truth(binary.left), truth(binary.right)) {
                    (Some(true), _) | (_, Some(true)) => Some(ExpressionNode::Boolean(true)),
                    (Some(false), _) => Some(syntax.expressions.expression(binary.right).clone()),
                    (_, Some(false)) => Some(syntax.expressions.expression(binary.left).clone()),
                    _ => None,
                },
                _ => None,
            };
            if let Some(node) = decided {
                syntax.expressions.replace_expression(expression, node);
            }
        }
        ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::LogicalNot => {
            if let Some(value) = truth(unary.operand) {
                syntax
                    .expressions
                    .replace_expression(expression, ExpressionNode::Boolean(!value));
            }
        }
        _ => {}
    }
}

/*
    What one copied data `requires` fact says about one case holding on this
    instance: `self in DataName::Case` membership leaves decide for and
    against the candidate. Boolean literals, including the result of a closed
    type equality, decide themselves. Integer operands stay undecided until
    the enclosing proposition is checked. `&&`, `||` and `!` combine verdicts.
    `Refuted` means the fact cannot hold while the value's case is
    `variant_name`, so this instance can never carry it; `Undecided` keeps the
    case possible, since establishment and observation still own those terms.
*/
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum VariantFactVerdict {
    Holds,
    Refuted,
    Undecided,
}

pub(crate) fn variant_fact_verdict(
    syntax: &SyntaxTrees,
    expression: ExpressionHandle,
    type_name: &str,
    variant_name: &str,
) -> VariantFactVerdict {
    use VariantFactVerdict::*;
    match syntax.expressions.expression(expression) {
        ExpressionNode::Boolean(value) => {
            if *value {
                Holds
            } else {
                Refuted
            }
        }
        ExpressionNode::Membership(membership) => {
            let ExpressionNode::Name {
                members: path,
                application: path_application,
            } = syntax.expressions.expression(membership.value)
            else {
                return Undecided;
            };
            if path_application.is_some() {
                return Undecided;
            }
            let [self_member] = syntax.expressions.identifier_path_members(*path) else {
                return Undecided;
            };
            if self_member.as_str(syntax) != "self" {
                return Undecided;
            }
            match syntax_expressions(syntax).identifier_path_members(membership.domain) {
                [head, case] if head.as_str(syntax) == type_name => {
                    if case.as_str(syntax) == variant_name {
                        Holds
                    } else {
                        Refuted
                    }
                }
                _ => Undecided,
            }
        }
        ExpressionNode::Binary(binary) if binary.operator == BinaryOperator::And => {
            let left = variant_fact_verdict(syntax, binary.left, type_name, variant_name);
            if left == Refuted {
                return Refuted;
            }
            match (
                left,
                variant_fact_verdict(syntax, binary.right, type_name, variant_name),
            ) {
                (_, Refuted) => Refuted,
                (Holds, Holds) => Holds,
                _ => Undecided,
            }
        }
        ExpressionNode::Binary(binary) if binary.operator == BinaryOperator::Or => {
            let left = variant_fact_verdict(syntax, binary.left, type_name, variant_name);
            if left == Holds {
                return Holds;
            }
            match (
                left,
                variant_fact_verdict(syntax, binary.right, type_name, variant_name),
            ) {
                (_, Holds) => Holds,
                (Refuted, Refuted) => Refuted,
                _ => Undecided,
            }
        }
        ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::LogicalNot => {
            match variant_fact_verdict(syntax, unary.operand, type_name, variant_name) {
                Holds => Refuted,
                Refuted => Holds,
                Undecided => Undecided,
            }
        }
        _ => Undecided,
    }
}

/*
    Facts and type references use the same identity for a closed name.
    A selected builtin can be a width-specific integer installed for this source.
*/
pub(crate) fn closed_name_identity(
    syntax: &SyntaxTrees,
    selection: Option<&declaration_selection::ConstantSelection>,
    name: &Identifier,
) -> Option<ClosedArgumentIdentity> {
    let builtin = match selection {
        Some(selection) => selection.builtin_type(syntax, name),
        None => crate::names::builtin_type_atom_by_symbol_name(name.as_str(syntax)),
    };
    if let Some(atom) = builtin {
        return Some(ClosedArgumentIdentity::Builtin(atom));
    }
    if let Some(declaration) = selected_data_item(syntax, selection, name) {
        Some(ClosedArgumentIdentity::Nominal(declaration))
    } else {
        Some(ClosedArgumentIdentity::RetainedNominal(
            selection?.retained_identity(syntax, name, symbols::SymbolKind::Data)?,
        ))
    }
}

pub(crate) fn substitute_data_field(
    syntax: &mut SyntaxTrees,
    snapshot: &SyntaxTrees,
    mut field: syntax_trees::item::DataField,
    substitution: &SortedMap<String, TypeReferenceHandle>,
    selection: Option<&crate::declarations::declaration_selection::ConstantSelection>,
    warnings: &mut Vec<Diagnostic>,
) -> syntax_trees::item::DataField {
    if field.type_reference.is_valid() {
        field.type_reference = substitute_type_reference(
            syntax,
            snapshot,
            field.type_reference,
            substitution,
            selection,
            warnings,
        );
    }
    if let Some(math_type) = field.mathematical_type {
        field.mathematical_type = Some(substitute_mathematical_type(
            syntax,
            snapshot,
            math_type,
            substitution,
            selection,
            warnings,
        ));
    }
    field
}

fn substitute_mathematical_type(
    syntax: &mut SyntaxTrees,
    snapshot: &SyntaxTrees,
    handle: syntax_trees::item::MathematicalTypeHandle,
    substitution: &SortedMap<String, TypeReferenceHandle>,
    selection: Option<&crate::declarations::declaration_selection::ConstantSelection>,
    warnings: &mut Vec<Diagnostic>,
) -> syntax_trees::item::MathematicalTypeHandle {
    use syntax_trees::item::MathematicalTypeNode;
    match syntax.items.mathematical_type(handle) {
        MathematicalTypeNode::Ordinary(type_reference) => {
            let type_reference = *type_reference;
            let substituted = substitute_type_reference(
                syntax,
                snapshot,
                type_reference,
                substitution,
                selection,
                warnings,
            );
            if substituted == type_reference {
                return handle;
            }
            syntax
                .items
                .insert_mathematical_type(MathematicalTypeNode::Ordinary(substituted))
        }
        MathematicalTypeNode::Arrow {
            binder,
            domain,
            codomain,
        } => {
            let domain = *domain;
            let codomain = *codomain;
            let shadow_name = binder
                .as_ref()
                .map(|ident| ident.as_str(syntax))
                .filter(|name| substitution.contains_key(*name))
                .map(str::to_owned);
            let new_domain = substitute_mathematical_type(
                syntax,
                snapshot,
                domain,
                substitution,
                selection,
                warnings,
            );
            let new_codomain = if let Some(name_str) = shadow_name {
                let mut inner = substitution.clone();
                inner.remove(&name_str);
                substitute_mathematical_type(
                    syntax, snapshot, codomain, &inner, selection, warnings,
                )
            } else {
                substitute_mathematical_type(
                    syntax,
                    snapshot,
                    codomain,
                    substitution,
                    selection,
                    warnings,
                )
            };
            if new_domain == domain && new_codomain == codomain {
                return handle;
            }
            let binder = match syntax.items.mathematical_type(handle) {
                MathematicalTypeNode::Arrow { binder, .. } => binder.clone(),
                _ => unreachable!("matched Arrow above"),
            };
            syntax
                .items
                .insert_mathematical_type(MathematicalTypeNode::Arrow {
                    binder,
                    domain: new_domain,
                    codomain: new_codomain,
                })
        }
        MathematicalTypeNode::Application { callee, arguments } => {
            let callee = *callee;
            let arguments = *arguments;
            let new_callee = substitute_mathematical_type(
                syntax,
                snapshot,
                callee,
                substitution,
                selection,
                warnings,
            );
            let mut changed = new_callee != callee;
            let new_arguments = if arguments.is_empty() {
                HandleSpan::empty()
            } else {
                let argument_handles = syntax.expressions.expression_handles(arguments).to_vec();
                let mut args_changed = false;
                let mut substituted_arguments = Vec::with_capacity(argument_handles.len());
                for argument in argument_handles {
                    let substituted =
                        substitute_math_expression(syntax, snapshot, argument, substitution);
                    args_changed |= substituted != argument;
                    substituted_arguments.push(substituted);
                }
                if args_changed {
                    changed = true;
                    syntax
                        .expressions
                        .insert_expression_handles(substituted_arguments)
                } else {
                    arguments
                }
            };
            if !changed {
                return handle;
            }
            syntax
                .items
                .insert_mathematical_type(MathematicalTypeNode::Application {
                    callee: new_callee,
                    arguments: new_arguments,
                })
        }
    }
}

fn substitute_math_expression(
    syntax: &mut SyntaxTrees,
    snapshot: &SyntaxTrees,
    handle: ExpressionHandle,
    substitution: &SortedMap<String, TypeReferenceHandle>,
) -> ExpressionHandle {
    let copied = syntax.copy_expression_from(snapshot, handle);
    substitute_copied_math_expression(syntax, copied, substitution)
}

fn substitute_copied_math_expression(
    syntax: &mut SyntaxTrees,
    handle: ExpressionHandle,
    substitution: &SortedMap<String, TypeReferenceHandle>,
) -> ExpressionHandle {
    if substitution.is_empty() {
        return handle;
    }
    match syntax.expressions.expression(handle) {
        ExpressionNode::Name {
            members,
            application,
        } => {
            if application.is_none()
                && let [member] = syntax.expressions.identifier_path_members(*members)
                && let Some(&replacement) = substitution.get(member.as_str(syntax))
            {
                match syntax.type_references.type_reference(replacement).clone() {
                    TypeReferenceNode::Named(ident) => {
                        let mut new_members = HandleSpan::empty();
                        new_members.push_contiguous(
                            syntax.expressions.append_identifier_path_member(ident),
                        );
                        return syntax.expressions.insert(ExpressionNode::Name {
                            members: new_members,
                            application: None,
                        });
                    }
                    TypeReferenceNode::StaticSelection(selected)
                        if selected.application.is_none() =>
                    {
                        let mut new_members = HandleSpan::empty();
                        for ident in selected.path.iter() {
                            new_members.push_contiguous(
                                syntax
                                    .expressions
                                    .append_identifier_path_member(ident.clone()),
                            );
                        }
                        return syntax.expressions.insert(ExpressionNode::Name {
                            members: new_members,
                            application: None,
                        });
                    }
                    TypeReferenceNode::ConstExpression(expr) => {
                        return expr;
                    }
                    _ => {}
                }
            }
            handle
        }
        ExpressionNode::Call(call) => {
            let orig_callee = call.callee;
            let orig_arguments = call.arguments;
            let callee = substitute_copied_math_expression(syntax, orig_callee, substitution);
            let mut changed = callee != orig_callee;
            let arguments = if orig_arguments.is_empty() {
                HandleSpan::empty()
            } else {
                let raw_arguments = syntax
                    .expressions
                    .expression_handles(orig_arguments)
                    .to_vec();
                let mut args_changed = false;
                let mut substituted = Vec::with_capacity(raw_arguments.len());
                for arg in raw_arguments {
                    let next = substitute_copied_math_expression(syntax, arg, substitution);
                    args_changed |= next != arg;
                    substituted.push(next);
                }
                if args_changed {
                    changed = true;
                    syntax.expressions.insert_expression_handles(substituted)
                } else {
                    orig_arguments
                }
            };
            if !changed {
                return handle;
            }
            let ExpressionNode::Call(call) = syntax.expressions.expression(handle) else {
                unreachable!("matched Call above");
            };
            let mut call = call.clone();
            call.callee = callee;
            call.arguments = arguments;
            syntax.expressions.insert(ExpressionNode::Call(call))
        }
        ExpressionNode::Binary(binary) => {
            let mut binary = *binary;
            let new_left = substitute_copied_math_expression(syntax, binary.left, substitution);
            let new_right = substitute_copied_math_expression(syntax, binary.right, substitution);
            if new_left == binary.left && new_right == binary.right {
                return handle;
            }
            binary.left = new_left;
            binary.right = new_right;
            syntax.expressions.insert(ExpressionNode::Binary(binary))
        }
        ExpressionNode::Unary(unary) => {
            let mut unary = *unary;
            let new_operand =
                substitute_copied_math_expression(syntax, unary.operand, substitution);
            if new_operand == unary.operand {
                return handle;
            }
            unary.operand = new_operand;
            syntax.expressions.insert(ExpressionNode::Unary(unary))
        }
        _ => handle,
    }
}

pub(crate) fn substitute_type_reference(
    syntax: &mut SyntaxTrees,
    snapshot: &SyntaxTrees,
    type_reference: TypeReferenceHandle,
    substitution: &SortedMap<String, TypeReferenceHandle>,
    selection: Option<&crate::declarations::declaration_selection::ConstantSelection>,
    warnings: &mut Vec<Diagnostic>,
) -> TypeReferenceHandle {
    match syntax_type_references(syntax).type_reference(type_reference) {
        TypeReferenceNode::Named(name) => substitution
            .get(name.as_str(syntax))
            .copied()
            .unwrap_or(type_reference),
        TypeReferenceNode::Slice { element_type } => {
            let element_type = *element_type;
            let substituted_element = substitute_type_reference(
                syntax,
                snapshot,
                element_type,
                substitution,
                selection,
                warnings,
            );
            if substituted_element == element_type {
                return type_reference;
            }
            syntax
                .tables
                .type_references
                .insert(TypeReferenceNode::Slice {
                    element_type: substituted_element,
                })
        }
        TypeReferenceNode::Constrained {
            base_type,
            constraints,
        } => {
            let base_type = *base_type;
            let constraints = *constraints;
            substitute_constrained_type_reference(
                syntax,
                snapshot,
                type_reference,
                base_type,
                constraints,
                substitution,
                selection,
                warnings,
            )
        }
        TypeReferenceNode::Reference { referee, .. } => {
            let referee = *referee;
            let substituted_referee = substitute_type_reference(
                syntax,
                snapshot,
                referee,
                substitution,
                selection,
                warnings,
            );
            if substituted_referee == referee {
                return type_reference;
            }
            let TypeReferenceNode::Reference {
                access, lifetime, ..
            } = syntax_type_references(syntax)
                .type_reference(type_reference)
                .clone()
            else {
                unreachable!("matched Reference above");
            };
            syntax
                .tables
                .type_references
                .insert(TypeReferenceNode::Reference {
                    referee: substituted_referee,
                    access,
                    lifetime,
                })
        }
        TypeReferenceNode::Generic { arguments, .. } => {
            let arguments = *arguments;
            if arguments.is_empty() {
                return type_reference;
            }
            let argument_handles: Vec<TypeReferenceHandle> = syntax_type_references(syntax)
                .type_reference_handles(arguments)
                .to_vec();
            let mut const_context = None;
            let mut any_changed = false;
            let mut substituted_arguments = Vec::with_capacity(argument_handles.len());
            for (index, argument) in argument_handles.into_iter().enumerate() {
                let substituted = match syntax_type_references(syntax).type_reference(argument) {
                    TypeReferenceNode::Named(name) => substitution
                        .get(name.as_str(syntax))
                        .copied()
                        .unwrap_or(argument),
                    TypeReferenceNode::ConstExpression(expression) => {
                        let expression = *expression;
                        let (integer_types, const_bindings) =
                            const_context.get_or_insert_with(|| {
                                let TypeReferenceNode::Generic { base_name, .. } =
                                    syntax_type_references(syntax).type_reference(type_reference)
                                else {
                                    unreachable!("matched Generic above");
                                };
                                let integer_types =
                                    generic_const_integer_types(syntax, base_name, selection);
                                let const_bindings: SortedMap<String, BigInt> = substitution
                                    .iter()
                                    .filter_map(|(name, argument)| {
                                        let value = syntax_type_references(syntax)
                                            .type_reference(*argument)
                                            .as_named()?;
                                        Some((
                                            name.clone(),
                                            value.as_str(syntax).parse::<BigInt>().ok()?,
                                        ))
                                    })
                                    .collect();
                                (integer_types, const_bindings)
                            });
                        let warning_watermark = warnings.len();
                        match evaluate_const_argument_expression(
                            syntax,
                            expression,
                            selection,
                            const_bindings,
                            &SortedSet::new(),
                            integer_types.get(index).copied().flatten(),
                            warnings,
                        )
                        .and_then(EvaluatedConst::into_concrete)
                        {
                            Ok(value) => syntax
                                .tables
                                .type_references
                                .insert_named(Identifier::generated(value.to_string())),
                            Err(_) => {
                                warnings.truncate(warning_watermark);
                                argument
                            }
                        }
                    }
                    _ => substitute_type_reference(
                        syntax,
                        snapshot,
                        argument,
                        substitution,
                        selection,
                        warnings,
                    ),
                };
                any_changed |= substituted != argument;
                substituted_arguments.push(substituted);
            }
            if !any_changed {
                return type_reference;
            }
            let TypeReferenceNode::Generic {
                base_name,
                lifetime_arguments,
                ..
            } = syntax_type_references(syntax)
                .type_reference(type_reference)
                .clone()
            else {
                unreachable!("matched Generic above");
            };
            let new_span = syntax
                .tables
                .type_references
                .insert_type_reference_handles(substituted_arguments);
            syntax
                .tables
                .type_references
                .insert(TypeReferenceNode::Generic {
                    base_name,
                    lifetime_arguments,
                    arguments: new_span,
                })
        }
        TypeReferenceNode::FixedArray {
            element_type,
            length,
        } => {
            let element_type = *element_type;
            let length_update = match length {
                FixedArrayLength::Expression(value) => Some(FixedArrayLength::Expression(*value)),
                FixedArrayLength::ConstParameter(name) => substitution
                    .get(name.as_str(syntax))
                    .and_then(|argument| {
                        match syntax.tables.type_references.type_reference(*argument) {
                            TypeReferenceNode::Named(value) => {
                                value.as_str(syntax).parse::<usize>().ok()
                            }
                            _ => None,
                        }
                    })
                    .map(FixedArrayLength::Literal),
                FixedArrayLength::Literal(_) | FixedArrayLength::ConstCall(_) => None,
            };
            let substituted_element = substitute_type_reference(
                syntax,
                snapshot,
                element_type,
                substitution,
                selection,
                warnings,
            );
            let substituted_length = match length_update {
                Some(FixedArrayLength::Expression(value)) => Some(FixedArrayLength::Expression(
                    syntax.copy_type_reference_handle(snapshot, value),
                )),
                Some(literal) => Some(literal),
                None => None,
            };
            if substituted_element == element_type && substituted_length.is_none() {
                return type_reference;
            }
            let length = match substituted_length {
                Some(length) => length,
                None => {
                    let TypeReferenceNode::FixedArray { length, .. } =
                        syntax_type_references(syntax)
                            .type_reference(type_reference)
                            .clone()
                    else {
                        unreachable!("matched FixedArray above");
                    };
                    length
                }
            };
            syntax
                .tables
                .type_references
                .insert(TypeReferenceNode::FixedArray {
                    element_type: substituted_element,
                    length,
                })
        }
        _ => type_reference,
    }
}

/*
    Substitute through one constrained type. A constraint that carries no
    substituted binder keeps the template's node so identity and provenance
    keyed on the authored occurrence still match; a `Counted<N>` domain index
    or a `0..N` range endpoint that does mention one is rebuilt onto the
    instance so the open binder never escapes its owning telescope.
*/
#[allow(clippy::too_many_arguments)]
fn substitute_constrained_type_reference(
    syntax: &mut SyntaxTrees,
    snapshot: &SyntaxTrees,
    type_reference: TypeReferenceHandle,
    base_type: TypeReferenceHandle,
    constraints: HandleSpan<TypeConstraintNode>,
    substitution: &SortedMap<String, TypeReferenceHandle>,
    selection: Option<&crate::declarations::declaration_selection::ConstantSelection>,
    warnings: &mut Vec<Diagnostic>,
) -> TypeReferenceHandle {
    let substituted_base = substitute_type_reference(
        syntax,
        snapshot,
        base_type,
        substitution,
        selection,
        warnings,
    );
    let has_domain_arguments = !constraints.is_empty()
        && syntax_type_references(syntax)
            .constraints(constraints)
            .iter()
            .any(|constraint| {
                matches!(
                    constraint,
                    TypeConstraintNode::Domain(domain) if !domain.arguments.is_empty()
                )
            });
    if !has_domain_arguments {
        if substituted_base == base_type {
            return type_reference;
        }
        return syntax
            .tables
            .type_references
            .insert(TypeReferenceNode::Constrained {
                base_type: substituted_base,
                constraints,
            });
    }
    let source_constraints = syntax_type_references(syntax)
        .constraints(constraints)
        .to_vec();
    let mut changed = substituted_base != base_type;
    let mut rewritten = Vec::with_capacity(source_constraints.len());
    for constraint in source_constraints {
        let (constraint, constraint_changed) = match constraint {
            TypeConstraintNode::Domain(domain) if !domain.arguments.is_empty() => {
                let arguments = syntax_type_references(syntax)
                    .type_reference_handles(domain.arguments)
                    .to_vec();
                let mut domain_changed = false;
                let mut substituted_arguments = Vec::with_capacity(arguments.len());
                for argument in arguments {
                    let substituted = substitute_domain_index_argument(
                        syntax,
                        snapshot,
                        argument,
                        substitution,
                        selection,
                        warnings,
                    );
                    domain_changed |= substituted != argument;
                    substituted_arguments.push(substituted);
                }
                if domain_changed {
                    let arguments = syntax
                        .tables
                        .type_references
                        .insert_type_reference_handles(substituted_arguments);
                    (
                        TypeConstraintNode::Domain(DomainConstraint {
                            name: domain.name,
                            arguments,
                        }),
                        true,
                    )
                } else {
                    (TypeConstraintNode::Domain(domain), false)
                }
            }

            constraint => (constraint, false),
        };
        changed |= constraint_changed;
        rewritten.push(constraint);
    }
    if !changed {
        return type_reference;
    }
    let constraints = syntax.tables.type_references.insert_constraints(rewritten);
    syntax
        .tables
        .type_references
        .insert(TypeReferenceNode::Constrained {
            base_type: substituted_base,
            constraints,
        })
}

/*
    Substitute one domain-index argument inside a constrained type. A bare
    `N` takes the closed argument handle directly; an open `ConstExpression`
    is copied out of the snapshot so the caller's const-binder rewrite lands
    on the instance's own subtree and the authored operator spelling (and any
    retained normalization provenance on the template node) is preserved;
    anything richer recurses through the ordinary substitution.
*/
fn substitute_domain_index_argument(
    syntax: &mut SyntaxTrees,
    snapshot: &SyntaxTrees,
    argument: TypeReferenceHandle,
    substitution: &SortedMap<String, TypeReferenceHandle>,
    selection: Option<&crate::declarations::declaration_selection::ConstantSelection>,
    warnings: &mut Vec<Diagnostic>,
) -> TypeReferenceHandle {
    match syntax_type_references(syntax).type_reference(argument) {
        TypeReferenceNode::Named(name) => substitution
            .get(name.as_str(syntax))
            .copied()
            .unwrap_or(argument),
        TypeReferenceNode::ConstExpression(expression) => {
            let expression = *expression;
            if !expression_mentions_parameter(syntax, expression, substitution) {
                return argument;
            }
            let copied = syntax.copy_expression_from(snapshot, expression);
            syntax
                .tables
                .type_references
                .insert(TypeReferenceNode::ConstExpression(copied))
        }
        _ => substitute_type_reference(
            syntax,
            snapshot,
            argument,
            substitution,
            selection,
            warnings,
        ),
    }
}

/*
    Whether an expression mentions a bare name the substitution rewrites. Only
    the expression shapes generic substitution rebuilds leaf-by-leaf unfold;
    anything richer conservatively counts as a mention so the endpoint or index
    is copied rather than shared into the instance unchanged.
*/
fn expression_mentions_parameter(
    syntax: &SyntaxTrees,
    expression: ExpressionHandle,
    substitution: &SortedMap<String, TypeReferenceHandle>,
) -> bool {
    expression_mentions_in(syntax, expression, substitution)
}

/*
    Whether a type reference mentions any of the substituted parameter names
    (recursively through composite nodes). Conservative: on an unhandled node
    shape it returns `true` so the caller rejects rather than silently sharing a
    parameter-bearing type.
*/
pub(crate) fn type_reference_mentions_parameter(
    syntax: &SyntaxTrees,
    handle: TypeReferenceHandle,
    substitution: &SortedMap<String, TypeReferenceHandle>,
) -> bool {
    match syntax.tables.type_references.type_reference(handle) {
        TypeReferenceNode::Named(name) => substitution.contains_key(name.as_str(syntax)),
        TypeReferenceNode::Generic {
            base_name,
            arguments,
            ..
        } => {
            let base_str = base_name.as_str(syntax);
            let head = base_str.split_once("::").map_or(base_str, |(head, _)| head);
            substitution.contains_key(head)
                || syntax_type_references(syntax)
                    .type_reference_handles(*arguments)
                    .iter()
                    .any(|&argument| {
                        type_reference_mentions_parameter(syntax, argument, substitution)
                    })
        }
        TypeReferenceNode::Constrained {
            base_type,
            constraints,
        } => {
            type_reference_mentions_parameter(syntax, *base_type, substitution)
                || syntax_type_references(syntax)
                    .constraints(*constraints)
                    .iter()
                    .any(|constraint| match constraint {
                        TypeConstraintNode::Domain(domain) => syntax_type_references(syntax)
                            .type_reference_handles(domain.arguments)
                            .iter()
                            .any(|&argument| {
                                type_reference_mentions_parameter(syntax, argument, substitution)
                            }),

                        TypeConstraintNode::Named(_) | TypeConstraintNode::ArithmeticDomain(_) => {
                            false
                        }
                    })
        }
        TypeReferenceNode::FixedArray { element_type, .. } => {
            type_reference_mentions_parameter(syntax, *element_type, substitution)
        }
        TypeReferenceNode::Slice { element_type } => {
            type_reference_mentions_parameter(syntax, *element_type, substitution)
        }
        TypeReferenceNode::Reference { referee, .. } => {
            type_reference_mentions_parameter(syntax, *referee, substitution)
        }
        _ => true,
    }
}

/*
    Substitute the complete static application selected by a data default
    domain. Arguments keep their structural kind, including nested applications;
    the declaration path itself remains an exact authored selection.
*/
pub(super) fn substitute_cleanup_selection(
    syntax: &mut SyntaxTrees,
    snapshot: &SyntaxTrees,
    mut cleanup: syntax_trees::expression::StaticMachineArgument,
    substitution: &SortedMap<String, TypeReferenceHandle>,
    selection: Option<&crate::declarations::declaration_selection::ConstantSelection>,
    warnings: &mut Vec<Diagnostic>,
) -> syntax_trees::expression::StaticMachineArgument {
    if cleanup.type_reference.is_valid() {
        cleanup.type_reference = substitute_type_reference(
            syntax,
            snapshot,
            cleanup.type_reference,
            substitution,
            selection,
            warnings,
        );
    } else if let [name] = cleanup.path.as_ref()
        && cleanup.application.is_none()
        && let Some(actual) = substitution.get(name.as_str(syntax))
    {
        cleanup.type_reference = *actual;
        cleanup.path = Box::default();
    }
    if let Some(application) = &mut cleanup.application {
        for argument in application.arguments.iter_mut() {
            let owned = std::mem::take(argument);
            *argument = substitute_cleanup_selection(
                syntax,
                snapshot,
                owned,
                substitution,
                selection,
                warnings,
            );
        }
    }
    cleanup
}
