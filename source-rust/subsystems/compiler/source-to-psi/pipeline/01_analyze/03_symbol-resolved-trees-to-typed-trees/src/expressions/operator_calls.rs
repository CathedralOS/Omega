//! Close an operator occurrence to its ordinary declaration, after operand
//! qualifications have settled. The selected machine retains its full contract;
//! this pass supplies no checking evidence and changes no argument evaluation.

use crate::declaration_selection::AuthoredDeclarationSelectionKind as Kind;
use crate::declaration_selection::AuthoredDeclarationSelectionLateBinding as Late;
use crate::declaration_selection::AuthoredDeclarationSelectionTarget as Target;
use crate::source_state::TypedTrees;
use crate::source_state::expression::{ExpressionNode, TableCallExpression};
use crate::source_state::operator::{BoundTraitOperatorMeaning, ClosedOperatorApplicationArgument};
use crate::source_state::static_applications::{StaticMachineBinding, StaticMachineBindingValue};
use crate::source_state::types::TypeReferenceHandle;
use diagnostics::{Diagnostic, TypingRefusalKind};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct SelectedOperator {
    target: symbols::SymbolHandle,
    pub result_type: Option<TypeReferenceHandle>,
    label: crate::source_state::name::Identifier,
    receiver: Option<symbols::SymbolHandle>,
    pub arguments: Vec<ClosedOperatorApplicationArgument>,
    collection_borrow: Option<language_core::ReferenceAccess>,
}

/// One way an occurrence can apply an operator declaration: the fixed token
/// and the operand expressions the declaration receives, in parameter order
/// (expressions.md, "Operator families"). `indexed` marks indexing, whose
/// collection operand matches under the collection-view rules.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct OperatorForm {
    pub spelling: language_core::operator_spelling::OperatorSpelling,
    operands: [crate::source_state::expression::ExpressionHandle; 3],
    count: usize,
    pub indexed: bool,
}

impl OperatorForm {
    fn new(
        spelling: language_core::operator_spelling::OperatorSpelling,
        written: &[crate::source_state::expression::ExpressionHandle],
        indexed: bool,
    ) -> Self {
        let mut operands = [crate::source_state::expression::ExpressionHandle::invalid(); 3];
        operands[..written.len()].copy_from_slice(written);
        Self {
            spelling,
            operands,
            count: written.len(),
            indexed,
        }
    }

    pub(crate) fn operands(&self) -> &[crate::source_state::expression::ExpressionHandle] {
        &self.operands[..self.count]
    }
}

/// The forms an occurrence may apply, the more specific first. Prefix
/// negation `-x` applies a one-operand `-` before its `0 - x` meaning;
/// `c[i]` applies `[]` to the collection and index, and `c[a..b]` applies
/// `[..]` to the collection and both written endpoints. Suffixed policy
/// operators bind no declaration, and a range with an omitted or inclusive
/// end has no operand tuple a declaration could receive.
pub(crate) fn forms(
    program: &TypedTrees,
    handle: crate::source_state::expression::ExpressionHandle,
) -> [Option<OperatorForm>; 2] {
    use language_core::operator_spelling::OperatorSpelling;
    match program.expression_table.expression(handle) {
        ExpressionNode::Binary(binary)
            if binary.policy == numerics::arithmetic::ArithmeticDomain::Exact =>
        {
            let Some(spelling) =
                crate::source_state::operator::binary_operator_spelling(binary.operator)
            else {
                return [None, None];
            };
            let both = OperatorForm::new(spelling, &[binary.left, binary.right], false);
            if binary.negation {
                [
                    Some(OperatorForm::new(spelling, &[binary.right], false)),
                    Some(both),
                ]
            } else {
                [Some(both), None]
            }
        }
        ExpressionNode::Unary(unary)
            if unary.operator == crate::source_state::expression::UnaryOperator::BitwiseNot =>
        {
            [
                Some(OperatorForm::new(
                    OperatorSpelling::BitNot,
                    &[unary.operand],
                    false,
                )),
                None,
            ]
        }
        ExpressionNode::Indexed(indexed) => {
            let table = &program.expression_table;
            let form = match table.range_node(indexed.index) {
                None => OperatorForm::new(
                    OperatorSpelling::Index,
                    &[indexed.collection, indexed.index],
                    true,
                ),
                Some(range)
                    if !range.end_inclusive
                        && table.expression_is_valid(range.start)
                        && table.expression_is_valid(range.end) =>
                {
                    OperatorForm::new(
                        OperatorSpelling::Range,
                        &[indexed.collection, range.start, range.end],
                        true,
                    )
                }
                Some(_) => return [None, None],
            };
            [Some(form), None]
        }
        _ => [None, None],
    }
}

/// One declaration/type query shared by call preparation and domain-cast result
/// accounting. Unknown nonliteral types never act as wildcard operands. The
/// first form with a matching declaration is the occurrence's selection.
fn selection_in_scope(
    program: &TypedTrees,
    types: &mut crate::types::typing_queries::DeclaredExpressionTypes,
    visible_operators: Option<&mut crate::source_state::operator::VisibleOperatorIndex>,
    owner: symbols::SymbolHandle,
    handle: crate::source_state::expression::ExpressionHandle,
) -> Result<Option<(SelectedOperator, OperatorForm)>, Diagnostic> {
    let span = program.expression_table.source_span(handle);
    let candidate_forms = forms(program, handle);
    selection_in_scope_for_forms(
        program,
        types,
        visible_operators,
        owner,
        candidate_forms,
        span,
    )
}

fn selection_in_scope_for_forms(
    program: &TypedTrees,
    types: &mut crate::types::typing_queries::DeclaredExpressionTypes,
    mut visible_operators: Option<&mut crate::source_state::operator::VisibleOperatorIndex>,
    owner: symbols::SymbolHandle,
    candidate_forms: [Option<OperatorForm>; 2],
    span: source_text::SourceSpan,
) -> Result<Option<(SelectedOperator, OperatorForm)>, Diagnostic> {
    'forms: for form in candidate_forms.into_iter().flatten() {
        let mut operands = [None; 3];
        for (slot, operand) in operands.iter_mut().zip(form.operands()) {
            let reference = types.get(program, owner, *operand);
            if reference.is_none()
                && !crate::source_state::closed_numeric::has_anonymous_numeric_results(
                    program, *operand,
                )
            {
                continue 'forms;
            }
            *slot = reference;
        }
        if let Some(selected) = selection_for_operands_in_scope(
            program,
            visible_operators.as_deref_mut(),
            owner,
            form,
            &operands[..form.count],
            span,
        )? {
            return Ok(Some((selected, form)));
        }
    }
    Ok(None)
}

pub(crate) fn selection_for_operands(
    program: &TypedTrees,
    owner: symbols::SymbolHandle,
    form: OperatorForm,
    operands: &[Option<crate::source_state::types::TypeReferenceHandle>],
    span: source_text::SourceSpan,
) -> Result<Option<SelectedOperator>, Diagnostic> {
    selection_for_operands_in_scope(program, None, owner, form, operands, span)
}

fn selection_for_operands_in_scope(
    program: &TypedTrees,
    mut visible_operators: Option<&mut crate::source_state::operator::VisibleOperatorIndex>,
    owner: symbols::SymbolHandle,
    form: OperatorForm,
    operands: &[Option<crate::source_state::types::TypeReferenceHandle>],
    span: source_text::SourceSpan,
) -> Result<Option<SelectedOperator>, Diagnostic> {
    let spelling = form.spelling;
    // An anonymous arithmetic tree has no declared home. Like the existing
    // builtin-meaning query, keep it builtin rather than letting every family
    // match a tuple of wildcard operands.
    if operands.iter().all(Option::is_none) {
        return Ok(None);
    }
    let mut candidates = match (form.indexed, visible_operators.as_deref_mut()) {
        (true, Some(index)) => {
            index.resolve_indexed_spelling_for_operands(program, spelling, operands, span)
        }
        (false, Some(index)) => {
            index.resolve_spelling_for_operands(program, spelling, operands, span)
        }
        (true, None) => crate::source_state::operator::resolve_indexed_spelling_for_operands(
            program, spelling, operands, span,
        ),
        (false, None) => crate::source_state::operator::resolve_spelling_for_operands(
            program, spelling, operands, span,
        ),
    };
    if candidates.len() > 1
        && matches!(
            spelling,
            language_core::operator_spelling::OperatorSpelling::ShiftLeft
                | language_core::operator_spelling::OperatorSpelling::ShiftRight
        )
    {
        // An anonymous shift operand lands to the typed partner's carrier
        // (numeric_values.md, "Policy operators"). Narrow shift candidates
        // whose parameter for the anonymous slot matches that carrier.
        let (known_operand, anonymous_slot) = match operands {
            [Some(left), None] => (Some(*left), 1usize),
            [None, Some(right)] => (Some(*right), 0usize),
            _ => (None, 0usize),
        };
        if let Some(known) = known_operand
            && let Some(carrier) = program.primitive_type_reference(known)
        {
            let mut narrowed = None;
            let mut match_count = 0usize;
            for &candidate in &candidates {
                if program
                    .operator_parameters(candidate.operator)
                    .get(anonymous_slot)
                    .and_then(|param| program.primitive_type_reference(param.type_reference))
                    == Some(carrier)
                {
                    match_count += 1;
                    if match_count == 1 {
                        narrowed = Some(candidate);
                    } else {
                        break;
                    }
                }
            }
            if match_count == 1
                && let Some(selected) = narrowed
            {
                candidates.clear();
                candidates.push(selected);
            }
        }
    }
    let bound = crate::source_state::operator::bound_trait_operator_meanings(
        program, owner, spelling, operands,
    );
    match bound.as_slice() {
        [] => {}
        [meaning] if candidates.is_empty() => {
            return select_bound_member(program, meaning, form, operands, span).map(Some);
        }
        [_] => {
            return Err(Diagnostic::error(
                "operator matches both a direct declaration and a static implementation binder",
            )
            .with_refusal_kind(TypingRefusalKind::OperatorAmbiguous)
            .with_source_span(span));
        }
        _ => {
            return Err(Diagnostic::error(
                "operator has several applicable static implementation binders",
            )
            .with_refusal_kind(TypingRefusalKind::OperatorAmbiguous)
            .with_source_span(span));
        }
    }
    if candidates.is_empty() && !form.indexed {
        if visible_operators
            .is_some_and(|index| !index.has_boundary_trait_operator(program, spelling))
        {
            return Ok(None);
        }
        let requirements = crate::source_state::operator::boundary_trait_operator_requirements(
            program, spelling, operands, span,
        );
        return match requirements.as_slice() {
            [] => Ok(None),
            [requirement] => Ok(Some(SelectedOperator {
                target: requirement.symbol,
                result_type: Some(requirement.return_type),
                label: requirement.name.clone(),
                receiver: None,
                arguments: Vec::new(),
                collection_borrow: None,
            })),
            _ => Err(Diagnostic::error(
                "operator matches several boundary-trait requirements; call one by name",
            )
            .with_refusal_kind(TypingRefusalKind::OperatorAmbiguous)
            .with_source_span(span)),
        };
    }
    let selected = match candidates.as_slice() {
        [] => return Ok(None),
        [selected] => selected,
        _ => {
            let declarations = candidates
                .iter()
                .map(|candidate| {
                    let parameters = program
                        .operator_parameters(candidate.operator)
                        .iter()
                        .map(|parameter| {
                            program
                                .display_type_reference_with_constraints(parameter.type_reference)
                        })
                        .collect::<Vec<_>>()
                        .join(", ");
                    format!(
                        "{}({parameters})",
                        program
                            .symbols
                            .display_path(candidate.operator.symbol, "::")
                    )
                })
                .collect::<Vec<_>>()
                .join("; ");
            let operands = operands
                .iter()
                .map(|reference| {
                    reference.map_or_else(
                        || "anonymous".to_owned(),
                        |reference| program.display_type_reference_with_constraints(reference),
                    )
                })
                .collect::<Vec<_>>()
                .join(", ");
            return Err(Diagnostic::error(format!(
                "ambiguous operator declarations for operands ({operands}): {declarations}"
            ))
            .with_refusal_kind(TypingRefusalKind::OperatorAmbiguous)
            .with_source_span(span));
        }
    };
    // A body is selected with its complete application, not by discarding its
    // binders. Explicit evidence and open applications remain unavailable here.
    let Some(machine) = program
        .machine_by_symbol(selected.operator.symbol)
        .filter(|machine| {
            matches!(
                machine.supply_mode,
                source_declarations::MachineSupplyMode::CheckedBody
                    | source_declarations::MachineSupplyMode::TopLevelRequirement
            ) && machine.conformance_bounds.is_empty()
        })
    else {
        return Ok(None);
    };
    let Some(arguments) = crate::source_state::operator::operator_call_arguments(
        program,
        selected.operator,
        operands,
    ) else {
        return Ok(None);
    };
    let collection_borrow = if form.indexed {
        collection_borrow(
            program,
            program.operator_parameters(selected.operator),
            operands,
        )
    } else {
        None
    };
    if collection_borrow == Some(language_core::ReferenceAccess::WriteOnly) {
        return Ok(None);
    }
    Ok(Some(SelectedOperator {
        target: machine.symbol,
        result_type: program
            .machine_states(machine)
            .first()
            .map(|state| state.return_type),
        label: machine.name.clone(),
        receiver: None,
        arguments,
        collection_borrow,
    }))
}

/// A record parameter selects the original requirement. A compatibility
/// evidence binder names the corresponding child in its resolved namespace.
fn select_bound_member(
    program: &TypedTrees,
    meaning: &BoundTraitOperatorMeaning<'_>,
    form: OperatorForm,
    operands: &[Option<TypeReferenceHandle>],
    span: source_text::SourceSpan,
) -> Result<SelectedOperator, Diagnostic> {
    let failure = |reason: &str| {
        Diagnostic::error(reason)
            .with_refusal_kind(TypingRefusalKind::OperatorApplicationInvalid)
            .with_source_span(span)
    };
    let requirement = meaning.requirement;
    if !requirement.conformance_bounds.is_empty() {
        return Err(failure(
            "token-bearing requirement needs explicit invocation evidence",
        ));
    }
    let arguments = meaning.call_arguments(program).ok_or_else(|| {
        failure("token-bearing requirement needs its complete invocation application")
    })?;
    let receiver = meaning.binder;
    let target = if program.symbols.get(receiver).kind == symbols::SymbolKind::ConformanceParameter
    {
        let mut selected = None;
        for child in program
            .symbols
            .child_handles(receiver)
            .into_iter()
            .flatten()
        {
            let declaration = program
                .evidence_requirement_declaration(child)
                .map_err(|reason| failure(&reason))?;
            if declaration.is_some_and(|signature| signature.symbol == requirement.symbol)
                && selected.replace(child).is_some()
            {
                return Err(failure(
                    "operator evidence binder repeats its declared member",
                ));
            }
        }
        selected.ok_or_else(|| failure("operator evidence binder lost its declared member"))?
    } else {
        requirement.symbol
    };
    let collection_borrow = if form.indexed {
        collection_borrow(
            program,
            program.state_signature_parameters(requirement),
            operands,
        )
    } else {
        None
    };
    Ok(SelectedOperator {
        target,
        receiver: Some(receiver),
        label: requirement.name.clone(),
        result_type: meaning.result_type(program),
        arguments,
        collection_borrow,
    })
}

/// Index and range syntax lend an owned collection when operand zero
/// of the selected declaration requires a reference.
fn collection_borrow(
    program: &TypedTrees,
    parameters: arena::RootRows<'_, crate::source_state::signature::StateParameter>,
    operands: &[Option<crate::source_state::types::TypeReferenceHandle>],
) -> Option<language_core::ReferenceAccess> {
    use crate::source_state::types::TypeReferenceNode;
    let table = &program.type_reference_table;
    let reference_access = |reference| {
        let reference =
            crate::source_state::operator::unconstrained_type_reference(program, reference)?;
        match table.type_reference(reference) {
            TypeReferenceNode::Reference { access, .. } => Some(*access),
            _ => None,
        }
    };
    let written = operands.first().copied().flatten()?;
    let parameter = parameters.first()?;
    if reference_access(written).is_some() {
        return None;
    }
    reference_access(parameter.type_reference)
}

/// A builtin operator takes unqualified operands only, in executable code and
/// in `requires` and `ensures` alike (domains.md, "Operands"). When typing
/// knows every operand's type, one of them carries a declared domain, and no
/// operator declaration accepts those types, the program breaks that rule:
/// report it and show the cast that removes the domain. An operand whose type
/// typing cannot read here, or a declaration that matches but cannot be
/// selected yet, is not decided here; the lowered-form reader refuses those.
fn qualified_builtin_operand(
    program: &TypedTrees,
    types: &mut crate::types::typing_queries::DeclaredExpressionTypes,
    visible_operators: &mut crate::source_state::operator::VisibleOperatorIndex,
    owner: symbols::SymbolHandle,
    handle: crate::source_state::expression::ExpressionHandle,
    binary: crate::source_state::expression::TableBinaryExpression,
) -> Option<Diagnostic> {
    let spelling = crate::source_state::operator::binary_operator_spelling(binary.operator)?;
    let mut operands = [None; 2];
    let mut qualified = None;
    for (position, operand) in [binary.left, binary.right].into_iter().enumerate() {
        let reference = types.get(program, owner, operand);
        if reference.is_none()
            && !crate::source_state::closed_numeric::has_anonymous_numeric_results(program, operand)
        {
            return None;
        }
        if qualified.is_none()
            && let Some(reference) = reference
            && has_declared_domain(program, reference)
        {
            qualified = Some((operand, reference));
        }
        operands[position] = reference;
    }
    let (operand, reference) = qualified?;
    let span = program.expression_table.source_span(handle);
    if !visible_operators
        .resolve_spelling_for_operands(program, spelling, &operands, span)
        .is_empty()
    {
        return None;
    }
    let (carrier, domains) = declared_domains(program, reference)?;
    let operator = binary.operator.display_name();
    let value = program.expression_table.display_name(operand);
    // A compound operand keeps its own grouping inside the suggested cast.
    let cast_operand = if value.contains(' ') {
        format!("({value})")
    } else {
        value.clone()
    };
    let removal = domains
        .iter()
        .map(|domain| format!("-{domain}"))
        .collect::<Vec<_>>()
        .join(" ");
    Some(
        Diagnostic::error(format!(
            "builtin operator `{operator}` requires unqualified operands, but `{value}` has type `{carrier} in {}` with no declared `{operator}`; strip the domain first, e.g. `({cast_operand} as {removal})`",
            domains.join(" & "),
        ))
        .with_refusal_kind(TypingRefusalKind::OperatorQualifiedBuiltinOperand)
        .with_source_span(span),
    )
}

fn has_declared_domain(
    program: &TypedTrees,
    reference: crate::source_state::types::TypeReferenceHandle,
) -> bool {
    use crate::source_state::types::{
        DomainConstraintSubject, TypeConstraintNode, TypeReferenceNode,
    };
    let table = &program.type_reference_table;
    let TypeReferenceNode::Constrained { constraints, .. } = table.type_reference(reference) else {
        return false;
    };
    table.constraint_span(*constraints).is_some_and(|span| {
        span.iter().any(|constraint| {
            matches!(
                constraint,
                TypeConstraintNode::Domain(domain)
                    if domain.subject == DomainConstraintSubject::Declared
                        && domain.symbol.is_valid()
            )
        })
    })
}

/// The carrier and the declared domains a type reference carries directly,
/// by name, or `None` when it carries none. An arithmetic policy is not a
/// declared domain: core declares the policy operators.
fn declared_domains(
    program: &TypedTrees,
    reference: crate::source_state::types::TypeReferenceHandle,
) -> Option<(String, Vec<String>)> {
    use crate::source_state::types::{
        DomainConstraintSubject, TypeConstraintNode, TypeReferenceNode,
    };
    let table = &program.type_reference_table;
    let TypeReferenceNode::Constrained {
        base_type,
        constraints,
    } = table.type_reference(reference)
    else {
        return None;
    };
    let names = table
        .constraint_span(*constraints)?
        .iter()
        .filter_map(|constraint| match constraint {
            TypeConstraintNode::Domain(domain)
                if domain.subject == DomainConstraintSubject::Declared
                    && domain.symbol.is_valid() =>
            {
                Some(domain.name.as_str().to_owned())
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    (!names.is_empty()).then(|| (table.display_name(*base_type), names))
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum SelectedMeaning {
    Declaration((SelectedOperator, OperatorForm)),
    Core(numerics::intrinsics::CoreIntegerOperatorSignature),
    Builtin,
    PolicyOperands([numerics::integer_carrier::FixedInteger; 2]),
}

fn core_application(
    program: &TypedTrees,
    types: &mut crate::types::typing_queries::DeclaredExpressionTypes,
    owner: symbols::SymbolHandle,
    binary: crate::source_state::expression::TableBinaryExpression,
) -> Option<SelectedMeaning> {
    use numerics::arithmetic::ArithmeticDomain;
    use numerics::intrinsics::{CoreIntegerOperand, CoreIntegerOperatorSignature};
    let operation = binary.operator.scalar_operation()?;
    let references = [
        types.get(program, owner, binary.left),
        types.get(program, owner, binary.right),
    ];
    if binary.policy == ArithmeticDomain::Exact
        && matches!(
            binary.operator,
            crate::source_state::expression::BinaryOperator::Equal
                | crate::source_state::expression::BinaryOperator::NotEqual
        )
        && references.iter().all(|reference| {
            reference.is_some_and(|r| {
                program.primitive_type_reference(r)
                    == Some(crate::source_state::types::PrimitiveType::Bool)
                    && crate::source_state::operator::operator_operand_is_qualified(program, r)
                        == Some(false)
            })
        })
    {
        let spelling = crate::source_state::operator::binary_operator_spelling(binary.operator)?;
        return (!crate::source_state::operator::has_scoped_operator_meaning(
            program,
            owner,
            spelling,
            &references,
        ))
        .then_some(SelectedMeaning::Builtin);
    }
    let read = |reference, expression| match reference {
        Some(reference) => {
            let (_, symbols::BuiltinTypeAtom::Integer(carrier), policy) =
                crate::source_state::operator::core_integer_operand(program, reference)?
            else {
                return None;
            };
            Some(Some(CoreIntegerOperand { carrier, policy }))
        }
        None if crate::source_state::closed_numeric::has_anonymous_numeric_results(
            program, expression,
        ) =>
        {
            Some(None)
        }
        None => None,
    };
    let left = read(references[0], binary.left)?;
    let right = read(references[1], binary.right)?;
    let carrier = left.or(right)?.carrier;
    let plain = CoreIntegerOperand {
        carrier,
        policy: ArithmeticDomain::Exact,
    };
    let operands = [left.unwrap_or(plain), right.unwrap_or(plain)];
    if binary.policy != ArithmeticDomain::Exact {
        let [left, right] = operands;
        use numerics::intrinsics::ScalarBinaryOperation as Op;
        return (matches!(
            operation,
            Op::Add
                | Op::Subtract
                | Op::Multiply
                | Op::Divide
                | Op::Remainder
                | Op::ShiftLeft
                | Op::ShiftRight
        ) && left.policy == ArithmeticDomain::Exact
            && right.policy == ArithmeticDomain::Exact
            && (binary.operator.is_shift() || left.carrier == right.carrier))
            .then_some(SelectedMeaning::PolicyOperands([
                left.carrier,
                right.carrier,
            ]));
    }
    let spelling = crate::source_state::operator::binary_operator_spelling(binary.operator)?;
    if crate::source_state::operator::has_scoped_operator_meaning(
        program,
        owner,
        spelling,
        &references,
    ) {
        return None;
    }
    if let Some(application) = CoreIntegerOperatorSignature::select(operation, operands) {
        return Some(SelectedMeaning::Core(application));
    }
    let [left, right] = operands;
    let is_comparison =
        crate::source_state::operator::comparison_operator_spelling(binary.operator).is_some();
    (left.policy == ArithmeticDomain::Exact
        && right.policy == ArithmeticDomain::Exact
        && (binary.operator.is_shift() || is_comparison || left.carrier == right.carrier))
        .then_some(SelectedMeaning::Builtin)
}

fn core_unary_application(
    program: &TypedTrees,
    types: &mut crate::types::typing_queries::DeclaredExpressionTypes,
    owner: symbols::SymbolHandle,
    unary: crate::source_state::expression::TableUnaryExpression,
) -> Option<SelectedMeaning> {
    use crate::source_state::expression::UnaryOperator;
    use language_core::operator_spelling::OperatorSpelling;
    use numerics::arithmetic::ArithmeticDomain;
    if unary.operator == UnaryOperator::Dereference {
        return None;
    }
    let reference = types.get(program, owner, unary.operand)?;
    match unary.operator {
        UnaryOperator::LogicalNot => (program.primitive_type_reference(reference)
            == Some(crate::source_state::types::PrimitiveType::Bool)
            && crate::source_state::operator::operator_operand_is_qualified(program, reference)
                == Some(false))
        .then_some(SelectedMeaning::Builtin),
        UnaryOperator::BitwiseNot => {
            let (_, symbols::BuiltinTypeAtom::Integer(_), policy) =
                crate::source_state::operator::core_integer_operand(program, reference)?
            else {
                return None;
            };
            (policy == ArithmeticDomain::Exact
                && !crate::source_state::operator::has_scoped_operator_meaning(
                    program,
                    owner,
                    OperatorSpelling::BitNot,
                    &[Some(reference)],
                ))
            .then_some(SelectedMeaning::Builtin)
        }
        UnaryOperator::Dereference => unreachable!("dereference returned early"),
    }
}

fn retain_intrinsic_application(
    program: &mut TypedTrees,
    handle: crate::source_state::expression::ExpressionHandle,
    intrinsic: crate::declaration_selection::AuthoredDeclarationSelectionIntrinsic,
) -> Result<(), Diagnostic> {
    let span = program.expression_table.source_span(handle);
    let selections = program.authored_declaration_selections();
    let mut exact_match = None;
    let mut exact_count = 0usize;
    let mut kind_match = None;
    let mut kind_count = 0usize;
    for occurrence in program
        .expression_table
        .authored_selection_occurrences(handle)
    {
        if let Some(row) = selections.get(occurrence)
            && row.kind() == Kind::Operator
        {
            kind_count += 1;
            if kind_count == 1 {
                kind_match = Some(occurrence);
            }
            if row.source_span() == span {
                exact_count += 1;
                if exact_count == 1 {
                    exact_match = Some(occurrence);
                }
            }
        }
    }
    // An expanded domain membership (`7u32 in AtMost::<10u32>`) rewrites the
    // outer node's span to the membership test while retaining the predicate's
    // own unique `Kind::Operator` selection on the same handle.
    let (occurrence, count) = if exact_count > 0 {
        (exact_match, exact_count)
    } else {
        (kind_match, kind_count)
    };
    if count == 0 && span == source_text::SourceSpan::default() {
        // Compiler-generated operations (such as inline-assembly arithmetic
        // and zero-flag updates) carry no source span and no authored
        // operator selection occurrence.
        return Ok(());
    }
    let Some(occurrence) = occurrence.filter(|_| count == 1) else {
        return Err(
            Diagnostic::error("core operator lost its unique source selection")
                .with_refusal_kind(TypingRefusalKind::OperatorSelectionConflict)
                .with_source_span(span),
        );
    };
    let target = program
        .authored_declaration_selections()
        .get(occurrence)
        .unwrap()
        .target();
    match target {
        Target::LateBound(Late::CheckedOperator) => program
            .finalize_authored_intrinsic_selection(occurrence, Late::CheckedOperator, intrinsic)
            .map_err(|error| {
                Diagnostic::error(format!(
                    "internal compiler error: failed to record core operator selection: {error:?}"
                ))
                .with_refusal_kind(TypingRefusalKind::OperatorSelectionConflict)
                .with_source_span(span)
            }),
        Target::Intrinsic(previous) if previous == intrinsic => Ok(()),
        _ => Err(
            Diagnostic::error("core operator conflicts with its selected declaration")
                .with_refusal_kind(TypingRefusalKind::OperatorSelectionConflict)
                .with_source_span(span),
        ),
    }
}

pub(crate) fn prepare_site(
    program: &mut TypedTrees,
    owners: &crate::expressions::operand_owners::CohortOperandOwners,
    types: &mut crate::types::typing_queries::DeclaredExpressionTypes,
    visible_operators: &mut crate::source_state::operator::VisibleOperatorIndex,
    handle: crate::source_state::expression::ExpressionHandle,
) -> Result<(), Diagnostic> {
    let span = program.expression_table.source_span(handle);
    let (binary, unary) = match program.expression_table.expression(handle) {
        ExpressionNode::Binary(binary) => (Some(*binary), None),
        ExpressionNode::Unary(unary) => (None, Some(*unary)),
        _ => (None, None),
    };
    let candidate_forms = forms(program, handle);
    let mut answer = None;
    let mut caller = symbols::SymbolHandle::invalid();
    for owner in owners.expression_owners(handle) {
        let selected = match selection_in_scope_for_forms(
            program,
            types,
            Some(visible_operators),
            owner,
            candidate_forms,
            span,
        )? {
            Some(selected) => Some(SelectedMeaning::Declaration(selected)),
            None => binary
                .and_then(|binary| core_application(program, types, owner, binary))
                .or_else(|| {
                    unary.and_then(|unary| core_unary_application(program, types, owner, unary))
                }),
        };
        if answer
            .as_ref()
            .is_some_and(|previous| previous != &selected)
        {
            return Err(Diagnostic::error(
                "operator occurrence has conflicting declaration contexts",
            )
            .with_refusal_kind(TypingRefusalKind::OperatorSelectionConflict)
            .with_source_span(span));
        }
        if !caller.is_valid() {
            caller = owner;
        }
        answer = Some(selected);
    }
    let Some(Some(selected)) = answer else {
        if answer.is_some()
            && let Some(binary) = binary
            && let Some(error) =
                qualified_builtin_operand(program, types, visible_operators, caller, handle, binary)
        {
            return Err(error);
        }
        return Ok(());
    };
    let selected = match selected {
        SelectedMeaning::PolicyOperands(operands) => {
            let ExpressionNode::Binary(binary) = program.expression_table.expression_mut(handle)
            else {
                unreachable!("a policy operator has a binary expression");
            };
            binary.policy_operands = Some(operands);
            return Ok(());
        }
        SelectedMeaning::Core(application) => {
            return retain_intrinsic_application(
                program,
                handle,
                crate::declaration_selection::AuthoredDeclarationSelectionIntrinsic::CoreIntegerOperator(
                    application,
                ),
            );
        }
        SelectedMeaning::Builtin => {
            return retain_intrinsic_application(
                program,
                handle,
                crate::declaration_selection::AuthoredDeclarationSelectionIntrinsic::BuiltinOperator,
            );
        }
        SelectedMeaning::Declaration(selected) => selected,
    };
    let (selected, form) = selected;
    let target = selected.target;
    let mut occurrence = None;
    let mut match_count = 0usize;
    for candidate in program
        .expression_table
        .authored_selection_occurrences(handle)
    {
        if program
            .authored_declaration_selections()
            .get(candidate)
            .is_some_and(|selection| {
                selection.kind() == Kind::Operator && selection.source_span() == span
            })
        {
            match_count += 1;
            if match_count == 1 {
                occurrence = Some(candidate);
            } else {
                break;
            }
        }
    }
    let Some(occurrence) = occurrence.filter(|_| match_count == 1) else {
        return Err(
            Diagnostic::error("operator call lost its unique authored selection")
                .with_refusal_kind(TypingRefusalKind::OperatorSelectionConflict)
                .with_source_span(span),
        );
    };
    let selection = program
        .authored_declaration_selections()
        .get(occurrence)
        .unwrap();
    match selection.target() {
        Target::LateBound(Late::CheckedOperator) => {
            program
                .finalize_late_bound_authored_declaration_selection(
                    occurrence,
                    Late::CheckedOperator,
                    target,
                )
                .map_err(|error| {
                    Diagnostic::error(format!(
                        "internal compiler error: failed to record operator selection: {error:?}"
                    ))
                    .with_refusal_kind(TypingRefusalKind::OperatorSelectionConflict)
                    .with_source_span(span)
                })?;
        }
        Target::Resolved(selected) if selected.selected_symbol() == target => {}
        _ => {
            return Err(Diagnostic::error(
                "internal compiler error: operator resolution contradicts its recorded selection",
            )
            .with_refusal_kind(TypingRefusalKind::OperatorSelectionConflict)
            .with_source_span(span));
        }
    }
    let mut operands = form.operands;
    if let Some(access) = selected.collection_borrow {
        let table = &mut program.expression_table;
        let target = operands[0];
        let span = table.source_span(target);
        let borrow = table.insert(ExpressionNode::Borrow(
            crate::source_state::expression::TableBorrowExpression { target, access },
        ));
        table.set_source_span(borrow, span);
        operands[0] = borrow;
    }
    let arguments = program
        .expression_table
        .insert_expression_handles(operands[..form.count].iter().copied());
    let (machine_arguments, application, result_type) =
        retain_application(program, &selected, caller, &selected.label, span)?;
    let receiver = if let Some(binder) = selected.receiver {
        let name = crate::source_state::name::Identifier::generated(program.symbols.name(binder));
        let mut members = arena::HandleSpan::empty();
        program
            .expression_table
            .push_name_path_member(&mut members, name);
        let mut member_symbols = arena::HandleSpan::empty();
        program
            .expression_table
            .push_name_path_member_symbol(&mut member_symbols, binder);
        let receiver = program.expression_table.insert(ExpressionNode::Name(
            crate::source_state::expression::TableNamePath::new(
                members,
                member_symbols,
                binder,
                binder,
            ),
        ));
        program.expression_table.set_source_span(receiver, span);
        receiver
    } else {
        Default::default()
    };
    *program.expression_table.expression_mut(handle) =
        ExpressionNode::Call(Box::new(TableCallExpression {
            authored_operator: Some(form.spelling),
            runtime_call: None,
            authored_call_selection: Some(occurrence),
            authored_call_binding: selected.receiver.map(|_| {
                crate::declaration_selection::ResolvedAuthoredCallBinding {
                    selected: target,
                    original: target,
                }
            }),
            authored_machine_application: application,
            build_selection: Default::default(),
            exact_coercion_target: Default::default(),
            requirement_application: Default::default(),
            receiver,
            target_symbol: target,
            static_machine_parameter: Default::default(),
            callback_result_relation: Default::default(),
            target: selected.label,
            static_requirement_dispatch: None,
            machine_arguments: machine_arguments.into(),
            quotient_operation: None,
            private_layout_operation: None,
            installed_interrupt_operation: None,
            layout_query: None,
            native_code_layout: None,
            arguments,
            evidence_arguments: Box::default(),
            operational_acknowledgement: Default::default(),
        }));
    if let Some(result_type) = result_type {
        program
            .expression_table
            .set_constructed_value_type_reference(handle, result_type);
    }

    Ok(())
}
/// Retain the same static argument/binding packet as an ordinary named call.
/// Inferred constants use their canonical value, never a re-read source token.
fn retain_application(
    program: &mut TypedTrees,
    selected: &SelectedOperator,
    caller: symbols::SymbolHandle,
    label: &crate::source_state::name::Identifier,
    span: source_text::SourceSpan,
) -> Result<
    (
        Vec<crate::source_state::expression::StaticMachineArgument>,
        crate::source_state::static_applications::StaticMachineApplicationHandle,
        Option<crate::source_state::types::TypeReferenceHandle>,
    ),
    Diagnostic,
> {
    use crate::source_state::expression::StaticMachineArgument;
    if selected.arguments.is_empty() && selected.receiver.is_none() {
        return Ok((Vec::new(), Default::default(), None));
    }
    let has_receiver = selected.receiver.is_some();
    let mut arguments = Vec::with_capacity(selected.arguments.len());
    let mut bindings = if has_receiver {
        Vec::new()
    } else {
        Vec::with_capacity(selected.arguments.len())
    };
    let mut substitutions = if has_receiver {
        Vec::new()
    } else {
        Vec::with_capacity(selected.arguments.len())
    };
    for argument in &selected.arguments {
        let (binding, reference) = operator_binding(program, argument, span)?;
        arguments.push(StaticMachineArgument {
            type_reference: reference,
            ..Default::default()
        });
        if !has_receiver {
            substitutions.push((binding.parameter, reference));
            bindings.push(binding);
        }
    }
    let application = program.expression_table.retain_static_machine_application(
        selected.target,
        label.clone(),
        &arguments,
    );
    program
        .expression_table
        .static_machine_application_mut(application)
        .lexical_owner = caller;
    // The binder's ordinary named call carries the supplied operands. Its
    // specialization owns the requirement's parameter bindings and result.
    if has_receiver {
        return Ok((arguments, application, None));
    }
    let result_type = selected.applied_result(program, &substitutions, span)?;
    program
        .expression_table
        .static_machine_application_mut(application)
        .binding_declaration = selected.target;
    program
        .expression_table
        .set_static_machine_application_bindings(application, &bindings);
    Ok((arguments, application, result_type))
}

fn operator_binding(
    program: &mut TypedTrees,
    argument: &ClosedOperatorApplicationArgument,
    span: source_text::SourceSpan,
) -> Result<(StaticMachineBinding, TypeReferenceHandle), Diagnostic> {
    let failure = |reason| {
        Diagnostic::error(reason)
            .with_refusal_kind(TypingRefusalKind::OperatorApplicationInvalid)
            .with_source_span(span)
    };
    let (parameter, reference, value) = match argument {
        ClosedOperatorApplicationArgument::Type {
            binder_symbol,
            type_reference,
        } => (
            *binder_symbol,
            *type_reference,
            StaticMachineBindingValue::Type(*type_reference),
        ),
        ClosedOperatorApplicationArgument::Const {
            binder_symbol,
            declared_carrier,
            value,
        } => {
            let decoded = value
                .decode_encoding()
                .ok_or_else(|| failure("operator application lost its canonical constant"))?;
            // A closed operand is a value in its declared carrier. Publishing a
            // named type here would require a declaration for the literal itself.
            let literal = program
                .materialize_canonical_const_expression(*declared_carrier, &decoded)
                .ok_or_else(|| {
                    failure("operator constant does not inhabit its declared carrier")
                })?;
            let reference = program
                .type_reference_table
                .insert(crate::source_state::types::TypeReferenceNode::ConstExpression(literal));
            (
                *binder_symbol,
                reference,
                StaticMachineBindingValue::Const(reference),
            )
        }
    };
    Ok((StaticMachineBinding { parameter, value }, reference))
}

impl SelectedOperator {
    fn applied_result(
        &self,
        program: &mut TypedTrees,
        substitutions: &[(symbols::SymbolHandle, TypeReferenceHandle)],
        span: source_text::SourceSpan,
    ) -> Result<Option<TypeReferenceHandle>, Diagnostic> {
        self.result_type
            .filter(|reference| reference.is_valid())
            .map(|reference| {
                program
                    .apply_callable_type(reference, substitutions, &[], self.target)
                    .map_err(|reason| {
                        Diagnostic::error(format!("operator result application: {reason}"))
                            .with_refusal_kind(TypingRefusalKind::OperatorApplicationInvalid)
                            .with_source_span(span)
                    })
            })
            .transpose()
    }
}

/// Infer an outer call's argument from the selected bracket operator before
/// the ordinary operator pass rewrites that occurrence to a call.
pub(crate) fn indexed_argument_type(
    program: &mut TypedTrees,
    caller: symbols::SymbolHandle,
    argument: crate::source_state::expression::ExpressionHandle,
) -> Result<Option<TypeReferenceHandle>, Diagnostic> {
    let mut types = crate::types::typing_queries::DeclaredExpressionTypes::default();
    let Some((selected, _)) = selection_in_scope(program, &mut types, None, caller, argument)?
    else {
        return Ok(types.get(program, caller, argument));
    };
    if selected.arguments.is_empty() {
        return Ok(selected.result_type.filter(|ty| ty.is_valid()));
    }
    // A trait-bound operator's own specialization supplies its result.
    if selected.receiver.is_some() {
        return Ok(None);
    }
    let span = program.expression_table.source_span(argument);
    let substitutions = selected
        .arguments
        .iter()
        .map(|arg| {
            operator_binding(program, arg, span)
                .map(|(binding, reference)| (binding.parameter, reference))
        })
        .collect::<Result<Vec<_>, _>>()?;
    selected.applied_result(program, &substitutions, span)
}
