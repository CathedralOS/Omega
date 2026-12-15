//! Core typed-expression translation into Stage 05 lowered expression trees.

use semantic_vocabulary::{MachineId, ScalarType};
use terminal_check_tables::Checked;

use super::binary::{arithmetic_operand_hint, binary_expression};
use super::foreign;
use crate::body::{Expression, ExpressionKind, Policy, Qualification, Strict, ValueType};
use crate::read::authority::Access;
use crate::read::{Program, Slot, refuse_at};
use crate::source_state::expression::{
    BinaryOperator, ExpressionHandle, ExpressionNode, UnaryOperator,
};
use crate::{SourceOrigin, Unserved, reject};

impl<'t> Program<'t> {
    fn core_policy_plain_left_shift(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        call: &crate::source_state::expression::TableCallExpression,
        source: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        let target = call.target_symbol;
        if !target.is_valid() {
            return Ok(None);
        }
        let [left_expr, right_expr] = self
            .typed
            .expression_table
            .expression_handles(call.arguments)
        else {
            return Ok(None);
        };
        let Some(span) = self.typed.symbols.symbol_provenance_source_span(target) else {
            return Ok(None);
        };
        if self.typed.symbols.bundled_core_file(span)
            != Some(language_core::bundled_files::BundledFile::CoreNumericPolicy)
        {
            return Ok(None);
        }
        let Some(machine) = self.typed.machine_by_own_or_state_symbol(target) else {
            return Ok(None);
        };
        let template = crate::template_of(self.typed, machine.symbol)
            .and_then(|symbol| self.typed.machine_by_symbol(symbol))
            .unwrap_or(machine);
        if template.spelling != Some(language_core::operator_spelling::OperatorSpelling::ShiftLeft)
        {
            return Ok(None);
        }
        let (_, entry) = self.declaration(id, machine.symbol)?;
        let Some([value, count]) = self.typed.state_parameters(entry).as_array() else {
            return Ok(None);
        };
        if crate::source_state::operator::operator_operand_is_qualified(
            self.typed,
            value.type_reference,
        ) != Some(false)
        {
            return Ok(None);
        }
        let value_type = self.value_type(id, value.type_reference)?;
        let count_type = self.value_type(id, count.type_reference)?;
        // Only a plain fixed integer shifted by a policy-qualified count uses
        // this Exact operation. All other overloads use their declared bodies.
        let qualification = count_type.qualification();
        let mut domains = qualification.domains.members();
        let (Some(domain), None) = (domains.next(), domains.next()) else {
            return Ok(None);
        };
        if value_type.qualification() != Qualification::NONE
            || qualification.policy.is_some()
            || !self.is_core_policy_marker(domain)
            || ![value_type, count_type].into_iter().all(|ty| {
                matches!(ty.scalar(), Some(ScalarType::Integer(integer)) if integer.width().is_some())
            })
        {
            return Ok(None);
        }
        self.visible_to(id, machine.symbol)?;
        let mut argument = |operand, formal| {
            let read = self.expression(id, slots, operand, Some(formal))?;
            if self.same_type(read.result, formal) {
                Ok(read)
            } else {
                Err(self.mistyped(
                    id,
                    read.source,
                    crate::read::rejections::Destination::Parameter,
                    Some(formal),
                    read.result,
                    "shift operand differs from its declared parameter",
                ))
            }
        };
        let left = argument(*left_expr, value_type)?;
        let right = argument(*right_expr, count_type)?;
        let right_result = right
            .result
            .and_then(|ty| ty.qualified(Qualification::NONE));
        let right_source = right.source;
        let stripped = Expression {
            call_context: None,
            kind: ExpressionKind::Requalify(Box::new(right)),
            result: right_result,
            source: right_source,
        };
        let result = left.result;
        Ok(Some(Expression {
            call_context: None,
            kind: ExpressionKind::Strict {
                operation: Strict::ShiftLeft,
                policy: None,
                left: Box::new(left),
                right: Box::new(stripped),
            },
            result,
            source,
        }))
    }

    pub(super) fn read_expression(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        handle: ExpressionHandle,
        expected: Option<ValueType>,
        mutable_destination: bool,
    ) -> Checked<Expression> {
        let typed = self.typed;
        // A constant's cast plan belongs to its materialized initializer.
        // Keep the authored handle for the use site's source location.
        let read = self.constant_value(id, handle)?;
        let node = typed.expression_table.expression(read);
        if let ExpressionNode::Call(call) = node
            && call.runtime_call.is_none()
            && call.layout_query.is_none()
        {
            self.bound_target(id, call.target_symbol)?;
        }
        let span = typed.expression_table.source_span(handle);
        let source = match node {
            ExpressionNode::Call(_) | ExpressionNode::MachineValue(_) => self.authored_node(
                id,
                crate::source_state::SourceNode::Expression(handle),
                span,
            )?,
            _ => SourceOrigin::of(span),
        };
        let unserved = |what| Err(refuse_at(id, Unserved::Expression(what)));
        let expected_scalar = expected.and_then(ValueType::scalar);
        if self.mathematical
            && let Some(ValueType::Record(universe, ..)) = expected
            && self.mathematical_fields.iter().any(|(domain, record)| {
                *record == universe
                    && matches!(domain, crate::read::mathematics::FieldDomain::Universe(_))
            })
        {
            let ty = match node {
                ExpressionNode::TypeExpression(reference) => Some(self.value_type(id, *reference)?),
                ExpressionNode::Name(path) if let Some(symbol) = path.resolved_symbol() => {
                    if let Some((_, ty)) = self
                        .scope
                        .iter()
                        .find(|(parameter, _)| *parameter == symbol)
                    {
                        Some(*ty)
                    } else if self
                        .typed
                        .unique_data_definition_by_symbol(symbol)
                        .is_some()
                    {
                        Some(self.record(id, symbol)?)
                    } else {
                        None
                    }
                }
                _ => None,
            };
            if let Some(ty) = ty {
                return Ok(Expression {
                    call_context: None,
                    kind: ExpressionKind::Applied {
                        head: crate::body::AppliedHead::Type(ty),
                        machines: Vec::new(),
                        arguments: Vec::new(),
                    },
                    result: expected,
                    source,
                });
            }
        }
        if let Some(query) = self.resolve_carrier_query(id, handle, source)? {
            return self.carrier_query_expression(id, query, source);
        }
        let type_truth = if matches!(node, ExpressionNode::Binary(_) | ExpressionNode::Member(_)) {
            let owner = self.machine_symbol(id)?;
            self.read_static_truth(id, owner, handle, crate::read::types::Reading::Value)?
        } else {
            None
        };
        // An unsuffixed number needs a numeric destination before it can acquire
        // a scalar type. A reference destination already establishes the mismatch.
        if let Some(place @ ValueType::Record(..)) = expected
            && match node {
                ExpressionNode::Integer(literal) => literal.landing().is_none(),
                ExpressionNode::Float(literal) => literal.landing().is_none(),
                _ => false,
            }
            && let Some(rejection) = self.scalar_in_reference_place(id, source, place)
        {
            return Err(rejection);
        }
        let (kind, result) = match node {
            ExpressionNode::MachineValue(value) => return self.machine_value(id, value, source),
            ExpressionNode::Block(block) => {
                return self.block_value(id, slots, block, expected, source);
            }
            // For a parameter-width integer, form the literal at a concrete width
            // of the same sign and cast it so the checker proves it fits (`<= 2^N - 1`,
            // or `<= 2^(N-1) - 1` signed; see `numeric_values.md`, "Width-indexed integers").
            ExpressionNode::Integer(literal)
                if expected_scalar
                    .and_then(|scalar| scalar.as_integer())
                    .is_some_and(|integer| {
                        matches!(
                            integer.width(),
                            Some(semantic_vocabulary::IntegerWidth::Parameter(_))
                        )
                    }) =>
            {
                Self::require_exact_integer_literal(id, literal)?;
                let integer = self.literal_carrier(id, literal, expected_scalar, source)?;
                let exact = literal
                    .value_bignum()
                    .ok_or_else(|| foreign(id, "integer literal has an unparseable value"))?;
                let kind = self.parametric_integer_expression(
                    id,
                    &exact,
                    integer,
                    source,
                    "this integer literal has value",
                )?;
                (kind, ScalarType::Integer(integer))
            }
            ExpressionNode::Integer(literal)
                if literal.landing().is_none()
                    && matches!(expected_scalar, Some(ScalarType::IeeeFloat(_))) =>
            {
                let Some(ScalarType::IeeeFloat(format)) = expected_scalar else {
                    unreachable!("float destination selected this landing");
                };
                let (value, _) = self.anonymous_float(id, handle, format)?;
                (ExpressionKind::Float(value), ScalarType::IeeeFloat(format))
            }
            ExpressionNode::Integer(literal) => {
                let (kind, integer) =
                    self.integer_literal_expression(id, literal, expected_scalar, source)?;
                let scalar = ScalarType::Integer(integer);
                if let Some(policy) = literal
                    .landing()
                    .and_then(|landing| Policy::of_domain(landing.domain))
                {
                    // Lower the base integer and its arithmetic policy separately so the
                    // checker sees where qualification changes.
                    let operand = Expression {
                        call_context: None,
                        kind,
                        result: Some(ValueType::plain(scalar)),
                        source,
                    };
                    return Ok(Expression {
                        call_context: None,
                        kind: ExpressionKind::Requalify(Box::new(operand)),
                        result: Some(ValueType::Scalar(scalar, Qualification::of_policy(policy))),
                        source,
                    });
                }
                (kind, scalar)
            }
            ExpressionNode::Boolean(value) => {
                (ExpressionKind::Boolean(*value), ScalarType::Boolean)
            }
            ExpressionNode::Name(path) => {
                self.enclosing_value_capture(id, path, source)?;
                self.undeclared_data_member(id, path, source)?;
                if let Some(constant) = self.typed.named_const_declaration(path)
                    && constant.pending_target_observation
                    && constant.evaluated_value.is_none()
                {
                    let (application, scalar_type) = self.deferred_scalar_constant(id, constant)?;
                    return Ok(Expression {
                        call_context: None,
                        kind: ExpressionKind::ScalarApplication { application },
                        result: Some(ValueType::plain(scalar_type)),
                        source,
                    });
                }
                if let Ok(Some(bound)) = self.typed.named_bound_callable_selection(path.symbol) {
                    let value = self.machine_value(id, &bound, source)?;
                    return self.held(id, slots, handle, value, expected, source);
                }
                let slot = self.slot_of(id, slots, path)?;
                // Reject runtime reads of erased bindings; they have no executable value.
                if slots[slot].erased {
                    return Err(crate::reject(
                        id,
                        source,
                        "runtime use of an erased binding",
                    ));
                }
                if slots[slot].borrowed.is_some()
                    && let Some(expected) = expected
                    && self.reference_referent(id, expected)?.is_some()
                {
                    return self.borrow_value(id, slots, handle, expected, source);
                }
                // A borrowed parameter already addresses its referent, so reading it into
                // a scalar value type would implicitly dereference it (only `$` may). With
                // no expected type, pass the place through; operator reads check separately
                // in `require_explicit_operand`.
                if slots[slot].borrowed.is_some()
                    && let ValueType::Scalar(referent, _) = slots[slot].value_type
                    && expected.is_some()
                {
                    return Err(crate::read::rejections::implicit_dereference(
                        id, source, referent,
                    ));
                }
                let mut slot_type = slots[slot].value_type;
                if let Some(expected) = expected
                    && self.is_const_reflection_binder(slots[slot].symbol)
                {
                    slot_type = crate::read::places::literal_value_type(slot_type, Some(expected));
                }
                let value = Expression {
                    call_context: None,
                    kind: ExpressionKind::Slot(slot),
                    result: Some(slot_type),
                    source,
                };
                return self.held(id, slots, handle, value, expected, source);
            }
            ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::Dereference => {
                return self
                    .referenced_place(id, slots, unary.operand, source)?
                    .ok_or_else(|| reject(id, source, "`$` requires a reference operand"));
            }
            ExpressionNode::Unary(unary) => {
                let operand = self.expression(id, slots, unary.operand, expected)?;
                match (unary.operator, operand.result) {
                    (
                        UnaryOperator::LogicalNot,
                        Some(ValueType::Scalar(ScalarType::Boolean, Qualification::NONE)),
                    ) => (ExpressionKind::Not(Box::new(operand)), ScalarType::Boolean),
                    (UnaryOperator::BitwiseNot, Some(value_type)) => {
                        if matches!(value_type.scalar(), Some(ScalarType::Integer(integer))
                            if integer.is_address())
                        {
                            return Err(reject(id, source, "arithmetic on an address"));
                        }
                        if matches!(value_type.scalar(), Some(ScalarType::Integer(integer))
                            if integer.is_unbounded())
                        {
                            return Err(reject(
                                id,
                                source,
                                "bitwise complement does not apply to unbounded integers `i` and `u`",
                            ));
                        }
                        let result = crate::policy::bitwise_not_type(value_type)
                            .ok_or_else(|| reject(id, source, "unary operand type"))?;
                        return Ok(Expression {
                            call_context: None,
                            kind: ExpressionKind::BitwiseNot(Box::new(operand)),
                            result: Some(result),
                            source,
                        });
                    }
                    _ => {
                        return Err(reject(id, source, "unary operand type"));
                    }
                }
            }
            // Fold static type propositions (closed type equations and `carriers`
            // fields) directly to Boolean constants.
            ExpressionNode::Binary(_) | ExpressionNode::Member(_)
                if type_truth == Some(crate::read::types::TypeTruth::Open) =>
            {
                return unserved(crate::read::types::OPEN_CARRIER_FAMILY);
            }
            ExpressionNode::Binary(_) | ExpressionNode::Member(_)
                if matches!(type_truth, Some(crate::read::types::TypeTruth::Known(_))) =>
            {
                let Some(crate::read::types::TypeTruth::Known(truth)) = type_truth else {
                    unreachable!("the static evaluator supplied the known truth");
                };
                (ExpressionKind::Boolean(truth), ScalarType::Boolean)
            }
            // Decimal literals are exact rationals (`numeric_values.md`): `1.0e0`
            // lands in an integer type as `1`, while `1.5` is refused as fractional.
            ExpressionNode::Float(literal)
                if literal.landing().is_none()
                    && matches!(expected_scalar, Some(ScalarType::Integer(_))) =>
            {
                let (kind, integer, _) = self.anonymous_expression_value(
                    id,
                    handle,
                    expected_scalar,
                    crate::read::types::AnonymousLanding::Implicit,
                )?;
                (kind, ScalarType::Integer(integer))
            }
            ExpressionNode::Binary(_) if self.wholly_anonymous(handle) => {
                if let Some(ScalarType::IeeeFloat(format)) = expected_scalar {
                    let (value, operators) = self.anonymous_float(id, handle, format)?;
                    if !operators.is_empty() {
                        let owner = self.machine_symbol(id)?;
                        self.complete_anonymous_operators(id, owner, &operators)?;
                    }
                    (ExpressionKind::Float(value), ScalarType::IeeeFloat(format))
                } else {
                    let (kind, integer, operators) = self.anonymous_expression_value(
                        id,
                        handle,
                        expected_scalar,
                        crate::read::types::AnonymousLanding::Implicit,
                    )?;
                    let owner = self.machine_symbol(id)?;
                    self.complete_anonymous_operators(id, owner, &operators)?;
                    (kind, ScalarType::Integer(integer))
                }
            }
            ExpressionNode::Binary(binary) => {
                // Suffixed operators (`+%`, `+|`, `+!`) set the policy on this node only
                // (`wiki/spec/language/numeric_values.md`, "Policy operators").
                let suffix = crate::body::Policy::of_domain(binary.policy);
                // Propagate expected operand types: arithmetic and shifts inherit the
                // result type, `&&`/`||` expect bool, comparisons expect none. Read a
                // typed partner first so an anonymous operand can land in its type;
                // evaluation order still follows operand position.
                let hint = match binary.operator {
                    BinaryOperator::And | BinaryOperator::Or => Some(ScalarType::Boolean),
                    BinaryOperator::Add
                    | BinaryOperator::Subtract
                    | BinaryOperator::Multiply
                    | BinaryOperator::Divide
                    | BinaryOperator::Modulo
                    | BinaryOperator::BitwiseAnd
                    | BinaryOperator::BitwiseOr
                    | BinaryOperator::BitwiseXor
                    | BinaryOperator::ShiftLeft
                    | BinaryOperator::ShiftRight => expected_scalar,
                    BinaryOperator::Equal
                    | BinaryOperator::NotEqual
                    | BinaryOperator::Less
                    | BinaryOperator::LessOrEqual
                    | BinaryOperator::Greater
                    | BinaryOperator::GreaterOrEqual
                    | BinaryOperator::CaseMembership => None,
                };
                // Address addition allows the address on either side, so wait for the peer type.
                let hint = hint.filter(|ty| {
                    binary.operator != BinaryOperator::Add
                        || !matches!(ty, ScalarType::Integer(integer) if integer.is_address())
                });
                // Case membership names a case; value equality uses the normal comparison path.
                if binary.operator == BinaryOperator::CaseMembership
                    && let Some(case) = self.named_case(binary.right)
                {
                    return self.case_test(id, slots, binary.left, case, source);
                }
                // Quoted literals are byte views (`data_and_literals.md`), so read them
                // without a scalar hint; operator selection happens below.
                let quoted = (
                    matches!(self.node(id, binary.left)?, ExpressionNode::String(_)),
                    matches!(self.node(id, binary.right)?, ExpressionNode::String(_)),
                );
                let operand = |quoted: bool, hint: Option<ScalarType>| {
                    hint.filter(|_| !quoted).map(ValueType::plain)
                };
                // Typed shift counts and comparison right operands keep their own types;
                // only anonymous operands adopt their partner's type (`numeric_values.md`).
                let shift = matches!(
                    binary.operator,
                    BinaryOperator::ShiftLeft | BinaryOperator::ShiftRight
                );
                let comparison = matches!(
                    binary.operator,
                    BinaryOperator::Equal
                        | BinaryOperator::NotEqual
                        | BinaryOperator::Less
                        | BinaryOperator::LessOrEqual
                        | BinaryOperator::Greater
                        | BinaryOperator::GreaterOrEqual
                );
                let mut left_anonymous = None;
                let mut right_anonymous = None;
                let read_right_first = !shift && {
                    let anon = self.wholly_anonymous(binary.left);
                    left_anonymous = Some(anon);
                    anon
                };
                let (left, right) = if read_right_first {
                    let right =
                        self.expression(id, slots, binary.right, operand(quoted.1, hint))?;
                    let partner = right.result.and_then(ValueType::scalar);
                    let hint = arithmetic_operand_hint(id, binary.operator, partner, hint, false)?;
                    let left = self.expression(id, slots, binary.left, operand(quoted.0, hint))?;
                    (left, right)
                } else {
                    let left = self.expression(id, slots, binary.left, operand(quoted.0, hint))?;
                    let partner = left.result.and_then(ValueType::scalar);
                    // Anonymous shift counts (`x << 8`) adopt the shifted value's type
                    // (`numeric_values.md`), and the checker verifies the count bound on
                    // the landed value. Typed counts keep their own type.
                    let independent_right = shift || comparison;
                    let hint = if independent_right {
                        let anon = self.wholly_anonymous(binary.right);
                        right_anonymous = Some(anon);
                        if anon { partner } else { None }
                    } else {
                        arithmetic_operand_hint(id, binary.operator, partner, hint, true)?
                    };
                    let right =
                        self.expression(id, slots, binary.right, operand(quoted.1, hint))?;
                    (left, right)
                };
                self.require_explicit_operand(id, slots, binary.left, &left)?;
                self.require_explicit_operand(id, slots, binary.right, &right)?;
                // Builtin equality compares raw byte views or payload-free enum tags.
                // User-selected operators are already calls (conformances.md); `!=`
                // negates the equality result.
                if suffix.is_none()
                    && matches!(
                        binary.operator,
                        BinaryOperator::Equal | BinaryOperator::NotEqual
                    )
                    && ((self.is_plain_readable_bytes(id, left.result)?
                        && self.is_plain_readable_bytes(id, right.result)?)
                        || self.intrinsic_enum_equality(id, left.result, right.result, source)?)
                {
                    let boolean = Some(ValueType::plain(ScalarType::Boolean));
                    let equal = Expression {
                        call_context: None,
                        kind: ExpressionKind::Strict {
                            operation: Strict::Equal,
                            policy: None,
                            left: Box::new(left),
                            right: Box::new(right),
                        },
                        result: boolean,
                        source,
                    };
                    return Ok(if binary.operator == BinaryOperator::NotEqual {
                        Expression {
                            call_context: None,
                            kind: ExpressionKind::Not(Box::new(equal)),
                            result: boolean,
                            source,
                        }
                    } else {
                        equal
                    });
                }
                let anonymous = if suffix.is_some() {
                    (
                        left_anonymous.unwrap_or_else(|| self.wholly_anonymous(binary.left)),
                        right_anonymous.unwrap_or_else(|| self.wholly_anonymous(binary.right)),
                    )
                } else {
                    (false, false)
                };
                return binary_expression(
                    id,
                    binary.operator,
                    left,
                    right,
                    anonymous,
                    suffix,
                    source,
                );
            }
            ExpressionNode::Call(call) => {
                if let Some(prefix) = self.mathematical_prefix(id, call, expected, source)? {
                    let mut arguments = Vec::with_capacity(prefix.len());
                    for (actual, domain) in prefix {
                        let argument = self.expression(id, slots, actual, Some(domain))?;
                        if argument.result != Some(domain) {
                            return Err(reject(
                                id,
                                argument.source,
                                "mathematical prefix argument has the wrong type",
                            ));
                        }
                        arguments.push(argument);
                    }
                    return Ok(Expression {
                        call_context: None,
                        kind: ExpressionKind::Applied {
                            head: crate::body::AppliedHead::Definition(call.target_symbol),
                            machines: Vec::new(),
                            arguments,
                        },
                        result: expected,
                        source,
                    });
                }
                if let Some(exact_shift) =
                    self.core_policy_plain_left_shift(id, slots, call, source)?
                {
                    return Ok(exact_shift);
                }
                self.expected = expected;
                return self.call_expression(id, slots, call, handle, source);
            }
            ExpressionNode::TypeExpression(_) => return Err(reject(id, source, "type expression")),
            ExpressionNode::Match(matched) => {
                return self.match_expression(id, slots, handle, matched, expected, source);
            }
            // Reference the enclosing `match` subject using the capture ID assigned in
            // stage 03; other saved subjects are malformed handoffs.
            ExpressionNode::SavedSubject(saved) => {
                match saved.component {
                    language_core::PatternComponent::Fields => {}
                    language_core::PatternComponent::Case => {
                        return Err(foreign(id, "saved subject case"));
                    }
                }
                let Some((_, captured)) = self
                    .captures
                    .iter()
                    .rev()
                    .find(|(capture, _)| *capture == saved.capture)
                else {
                    return Err(foreign(id, "saved subject"));
                };
                let subject = Expression {
                    call_context: None,
                    kind: ExpressionKind::SavedSubject(saved.capture),
                    result: captured.result,
                    source,
                };
                // Domain predicates read `self` through the declared base type after
                // the membership test checks the capture's qualifications.
                let table = &typed.expression_table;
                let carrier = table.constructed_value_type_reference(handle);
                if let Some(actual @ ValueType::Scalar(..)) = subject.result
                    && carrier.is_valid()
                {
                    let tests = table.executable_domain_tests(handle);
                    if !tests.is_empty() {
                        let carrier_identity = typed.normalized_type_identity(carrier);
                        if tests.iter().any(|test| {
                            test.subject != handle
                                && matches!(table.expression(test.subject),
                                    ExpressionNode::SavedSubject(operand) if operand.capture == saved.capture)
                                && (if test.application.is_valid() {
                                    typed.domain_definition_for_instance(test.domain, test.application)
                                } else {
                                    typed.domain_definition(test.domain)
                                }).is_some_and(|domain| {
                                    domain.target_type == carrier
                                        || (carrier_identity.is_valid()
                                            && carrier_identity
                                                == typed.normalized_type_identity(domain.target_type))
                                })
                        }) {
                            let logical = self.value_type(id, carrier)?;
                            if actual != logical {
                                self.authorized(id, actual, Access::Read)?;
                                return Ok(Expression {
                                    call_context: None,
                                    kind: ExpressionKind::Requalify(Box::new(subject)),
                                    result: Some(logical),
                                    source,
                                });
                            }
                        }
                    }
                }
                return Ok(subject);
            }
            ExpressionNode::ArrayLiteral(elements) => {
                let declared = typed
                    .expression_table
                    .constructed_value_type_reference(handle);
                let array_type = if declared.is_valid() {
                    Some(self.value_type(id, declared)?)
                } else {
                    expected
                };
                return self.array_literal(id, slots, *elements, array_type, source);
            }
            ExpressionNode::Atomic(atomic) => {
                return self.atomic_value(id, slots, atomic, expected, source);
            }
            ExpressionNode::Cast(cast) => return self.cast(id, slots, read, cast, source),
            ExpressionNode::Float(literal) => {
                let value = self.float_literal(id, literal, expected_scalar, source)?;
                (
                    ExpressionKind::Float(value),
                    ScalarType::IeeeFloat(value.format()),
                )
            }
            ExpressionNode::UndeterminedNaN(_) => return unserved("undetermined NaN"),
            ExpressionNode::Indexed(indexed) => {
                if let Some(view) =
                    self.borrowed_array_range(id, slots, handle, expected, source, None)?
                {
                    return Ok(view);
                }
                let value = self.indexed(
                    id,
                    slots,
                    indexed,
                    handle,
                    expected,
                    Access::Read,
                    crate::read::arrays::ElementRead::Whole,
                )?;
                return self.maybe_read_access_leaf(id, value);
            }
            ExpressionNode::Member(member) => {
                let value = self.member(id, slots, handle, member, source, Access::Read)?;
                let value = self.maybe_read_access_leaf(id, value)?;
                return self.held(id, slots, handle, value, expected, source);
            }
            ExpressionNode::Borrow(_) => {
                let expected = match expected {
                    Some(expected) => expected,
                    None => {
                        let reference = typed
                            .expression_table
                            .constructed_value_type_reference(handle);
                        if !typed
                            .type_reference_table
                            .contains_type_reference(reference)
                        {
                            return Err(foreign(
                                id,
                                "reference formation without its retained contextual type",
                            ));
                        }
                        self.value_type(id, reference)?
                    }
                };
                return self.borrow_value(id, slots, handle, expected, source);
            }
            ExpressionNode::Range(_) => {
                return Err(reject(
                    id,
                    source,
                    "range expression cannot be evaluated as a standalone value",
                ));
            }
            ExpressionNode::StructLiteral(literal) => {
                self.expected = expected;
                return self.record_literal(
                    id,
                    slots,
                    handle,
                    literal,
                    source,
                    mutable_destination,
                );
            }
            ExpressionNode::String(bytes) => return self.byte_literal(id, bytes, expected, source),
            ExpressionNode::ZeroValue(type_reference) => {
                if !typed.contains_type_reference(*type_reference) {
                    return Err(foreign(id, "zero value without a type reference"));
                }
                let value_type = self.local_type(id, *type_reference)?;
                return self.zero_value(id, value_type, None, source);
            }
        };
        Ok(Expression {
            call_context: None,
            kind,
            result: Some(ValueType::Scalar(result, Qualification::NONE)),
            source,
        })
    }
}
