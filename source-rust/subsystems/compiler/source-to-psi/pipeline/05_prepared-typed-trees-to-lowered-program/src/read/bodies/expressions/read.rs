//! Core typed-expression translation into Stage 05 lowered expression trees.

use semantic_vocabulary::{IntegerType, MachineId, ScalarType};
use terminal_check_tables::Checked;

use super::binary::{arithmetic_operand_hint, binary_expression};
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
        expected: Option<ValueType>,
        source: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        let target = call.target_symbol;
        if !target.is_valid() {
            return Ok(None);
        }
        let Some(span) = self.typed.symbols.symbol_provenance_source_span(target) else {
            return Ok(None);
        };
        if self.typed.symbols.bundled_core_file(span)
            != Some(language_core::bundled_files::BundledFile::CoreNumericPolicy)
        {
            return Ok(None);
        }
        let path = self.typed.symbols.display_path(target, "::");
        if !path.contains("::shl_plain_left_") {
            return Ok(None);
        }
        let [left_expr, right_expr] = self
            .typed
            .expression_table
            .expression_handles(call.arguments)
        else {
            return Ok(None);
        };
        let left = self.expression(id, slots, *left_expr, expected)?;
        let right = self.expression(id, slots, *right_expr, None)?;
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

    pub(in crate::read) fn read_expression(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        handle: ExpressionHandle,
        expected: Option<ValueType>,
        mutable_destination: bool,
    ) -> Checked<Expression> {
        let typed = self.typed;
        let node = self.node(id, handle)?;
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
        let type_truth = if matches!(node, ExpressionNode::Binary(_) | ExpressionNode::Member(_)) {
            let owner = self.machine_symbol(id)?;
            self.read_static_truth(id, owner, handle, crate::read::types::Reading::Value)?
        } else {
            None
        };
        let (kind, result) = match node {
            ExpressionNode::MachineValue(value) => return self.machine_value(id, value, source),
            ExpressionNode::Block(block) => {
                return self.block_value(id, slots, block, expected, source);
            }
            // At a parameter width no literal is a value of the carrier
            // until the checker proves it lands: the literal is formed in
            // the closed carrier of its sign and converted exactly, which
            // owes `literal <= 2^N - 1` (`2^(N-1) - 1` signed). "A generic
            // body admitting `i1` cannot assume that positive one inhabits
            // its carrier" (`numeric_values.md`, "Width-indexed integers").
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
                let Some(ScalarType::Integer(integer)) = expected_scalar else {
                    unreachable!("matched a parameter-width integer");
                };
                let formed = IntegerType::new(integer.sign(), 64)
                    .map_err(|_| refuse_at(id, Unserved::Typing("literal")))?;
                let (value, formed) =
                    self.literal(id, literal, Some(ScalarType::Integer(formed)))?;
                let operand = Expression {
                    call_context: None,
                    kind: ExpressionKind::Integer(value),
                    result: Some(ValueType::Scalar(
                        ScalarType::Integer(formed),
                        Qualification::NONE,
                    )),
                    source,
                };
                (
                    ExpressionKind::Cast(Box::new(operand)),
                    ScalarType::Integer(integer),
                )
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
                // A literal landed in another carrier than its context
                // receives, as `1u16` in a `u8` pattern or argument, is the
                // program's error at the literal: no implicit scalar
                // conversion happens at a receiving type.
                if literal.landing().is_some()
                    && let Some(expected @ ScalarType::Integer(_)) = expected_scalar
                {
                    let (_, landed) = self.integer_literal_expression(id, literal, None)?;
                    if ScalarType::Integer(landed) != expected {
                        return Err(reject(
                            id,
                            source,
                            format!(
                                "this literal has scalar carrier `{}` but its context requires \
                                 `{}`: there is no implicit scalar conversion at a receiving type",
                                crate::read::rejections::scalar_named(ScalarType::Integer(landed)),
                                crate::read::rejections::scalar_named(expected),
                            ),
                        ));
                    }
                }
                let (kind, integer) =
                    self.integer_literal_expression(id, literal, expected_scalar)?;
                let scalar = ScalarType::Integer(integer);
                if let Some(policy) = literal
                    .landing()
                    .and_then(|landing| Policy::of_domain(landing.domain))
                {
                    // Constant materialization retains the selected policy on its
                    // integer landing. Lower the carrier and the policy addition
                    // separately so the checker can see where qualification changed.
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
                // An erased binding supplies no executable value. This
                // reader does not materialize it; unsupported classification
                // still prevents artifact acceptance.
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
                // A borrowed formal's slot already addresses its referent,
                // so reading it whole as a scalar where a value type
                // receives it would be the dereference only `$` may write.
                // With no receiving type the context may take the place
                // itself (a join of references, a forwarding call), so the
                // read goes on; operator operands are checked where they are
                // read (`require_explicit_operand`).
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
                            return unserved("arithmetic on an address");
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
                            .ok_or_else(|| refuse_at(id, Unserved::Typing("unary operand type")))?;
                        return Ok(Expression {
                            call_context: None,
                            kind: ExpressionKind::BitwiseNot(Box::new(operand)),
                            result: Some(result),
                            source,
                        });
                    }
                    _ => {
                        return Err(refuse_at(id, Unserved::Typing("unary operand type")));
                    }
                }
            }
            // A condition static type propositions decide is that Boolean:
            // closed type equations, and the fields of the integer carrier
            // query (`carriers`), whose own body is never run.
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
            ExpressionNode::Binary(_)
                if self.wholly_anonymous(handle)
                    && matches!(expected_scalar, Some(ScalarType::IeeeFloat(_))) =>
            {
                let Some(ScalarType::IeeeFloat(format)) = expected_scalar else {
                    unreachable!("float destination selected this landing");
                };
                let (value, operators) = self.anonymous_float(id, handle, format)?;
                if !operators.is_empty() {
                    let owner = self.machine_symbol(id)?;
                    self.complete_anonymous_operators(id, owner, &operators)?;
                }
                (ExpressionKind::Float(value), ScalarType::IeeeFloat(format))
            }
            // A decimal literal is an exact rational, so `1.0e0` lands in an
            // integer destination as `1`, like `1`, and `1.5` is refused as a
            // fractional value (`numeric_values.md`, "Decimal literals and
            // wholly anonymous arithmetic denote exact rationals").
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
            ExpressionNode::Binary(binary) => {
                // A suffixed operator (`+%`, `+|`, `+!`) names its policy at
                // this one node (`wiki/spec/language/numeric_values.md`,
                // "Policy operators").
                let suffix = crate::body::Policy::of_domain(binary.policy);
                // What an operand expects from outside: an arithmetic or shift
                // result has its (value) operand's type, `&&`/`||` operands
                // are Boolean, comparison operands expect nothing. An
                // wholly anonymous operand lands in its partner's type, so
                // its partner is read first; reading order is not evaluation
                // order, which lowering takes from the operand positions.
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
                // Addition permits the address on either side. Its result
                // cannot choose an operand's carrier before the peer is read.
                let hint = hint.filter(|ty| {
                    binary.operator != BinaryOperator::Add
                        || !matches!(ty, ScalarType::Integer(integer) if integer.is_address())
                });
                // Membership names a case domain. Value equality instead
                // reads both operands through the ordinary comparison path,
                // including when one is a named case value.
                if binary.operator == BinaryOperator::CaseMembership
                    && let Some(case) = self.named_case(binary.right)
                {
                    return self.case_test(id, slots, binary.left, case, source);
                }
                // A quoted literal is a byte view whatever its partner is
                // (data_and_literals.md, "Quoted bytes"), so it is read
                // with no scalar expected: which operator two such operands
                // select is decided below, not where the literal lands.
                let quoted = (
                    matches!(self.node(id, binary.left)?, ExpressionNode::String(_)),
                    matches!(self.node(id, binary.right)?, ExpressionNode::String(_)),
                );
                let operand = |quoted: bool, hint: Option<ScalarType>| {
                    hint.filter(|_| !quoted).map(ValueType::plain)
                };
                // A shift's count and a comparison's right operand each keep
                // their own carrier when already typed; only a wholly
                // anonymous operand lands in its partner's carrier
                // (`numeric_values.md`, "Integer equality and order").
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
                let (left, right) = if !shift && self.wholly_anonymous(binary.left) {
                    let right =
                        self.expression(id, slots, binary.right, operand(quoted.1, hint))?;
                    let partner = right.result.and_then(ValueType::scalar);
                    let hint = arithmetic_operand_hint(id, binary.operator, partner, hint, false)?;
                    let left = self.expression(id, slots, binary.left, operand(quoted.0, hint))?;
                    (left, right)
                } else {
                    let left = self.expression(id, slots, binary.left, operand(quoted.0, hint))?;
                    let partner = left.result.and_then(ValueType::scalar);
                    // A wholly anonymous count (`x << 8`) has no carrier of
                    // its own, so it lands in the shifted value's carrier
                    // (numeric_values.md, "Policy operators": "At least one
                    // operand must already be integer-typed and the other
                    // lands to that carrier"). The count obligation is still
                    // judged on the landed value; a typed count keeps its type.
                    let independent_right = shift || comparison;
                    let right_hint = if self.wholly_anonymous(binary.right) {
                        partner
                    } else {
                        None
                    };
                    let hint = if independent_right {
                        right_hint
                    } else {
                        arithmetic_operand_hint(id, binary.operator, partner, hint, true)?
                    };
                    let right =
                        self.expression(id, slots, binary.right, operand(quoted.1, hint))?;
                    (left, right)
                };
                self.require_explicit_operand(id, slots, binary.left, &left)?;
                self.require_explicit_operand(id, slots, binary.right, &right)?;
                // Intrinsic storage equality compares byte contents or the
                // retained case identity of a payload-free sum. Selected
                // user comparisons are already calls, so they never enter
                // this raw-operator path (conformances.md, "Core equality
                // acquisition"). `!=` negates the same selected comparison.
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
                let anonymous = (
                    self.wholly_anonymous(binary.left),
                    self.wholly_anonymous(binary.right),
                );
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
                if let Some(exact_shift) =
                    self.core_policy_plain_left_shift(id, slots, call, expected, source)?
                {
                    return Ok(exact_shift);
                }
                self.expected = expected;
                return self.call_expression(id, slots, call, handle, source);
            }
            ExpressionNode::TypeExpression(_) => return unserved("type expression"),
            ExpressionNode::Match(matched) => {
                return self.match_expression(id, slots, handle, matched, expected, source);
            }
            // The subject of the enclosing `match`, named by the capture
            // identity stage 03 gave both; any other saved subject is
            // outside the subset.
            ExpressionNode::SavedSubject(saved) => {
                match saved.component {
                    language_core::PatternComponent::Fields => {}
                    language_core::PatternComponent::Case => {
                        return unserved("saved subject case");
                    }
                }
                let Some((_, captured)) = self
                    .captures
                    .iter()
                    .rev()
                    .find(|(capture, _)| *capture == saved.capture)
                else {
                    return unserved("saved subject");
                };
                let subject = Expression {
                    call_context: None,
                    kind: ExpressionKind::SavedSubject(saved.capture),
                    result: captured.result,
                    source,
                };
                // The predicate's own self reads the completed scalar through its
                // declared carrier. Its membership test already checked all required
                // qualifications against the same original capture.
                let table = &typed.expression_table;
                let carrier = table.constructed_value_type_reference(handle);
                if let Some(actual @ ValueType::Scalar(..)) = subject.result
                    && carrier.is_valid()
                    && table.executable_domain_tests(handle).iter().any(|test| {
                        test.subject != handle
                            && matches!(table.expression(test.subject),
                                ExpressionNode::SavedSubject(operand) if operand.capture == saved.capture)
                            && (if test.application.is_valid() {
                                typed.domain_definition_for_instance(test.domain, test.application)
                            } else {
                                typed.domain_definition(test.domain)
                            }).is_some_and(|domain| domain.target_type == carrier
                                || (typed.normalized_type_identity(carrier).is_valid()
                                    && typed.normalized_type_identity(carrier) == typed.normalized_type_identity(domain.target_type)))
                    })
                {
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
            ExpressionNode::Cast(cast) => return self.cast(id, slots, handle, cast, source),
            ExpressionNode::Float(literal) => {
                let value = self.float_literal(id, literal, expected_scalar)?;
                (
                    ExpressionKind::Float(value),
                    ScalarType::IeeeFloat(value.format()),
                )
            }
            ExpressionNode::UndeterminedNaN(_) => return unserved("undetermined NaN"),
            ExpressionNode::Indexed(indexed) => {
                if let Some(expected) = expected
                    && let Some(view) =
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
                            return unserved(
                                "reference formation without its retained contextual type",
                            );
                        }
                        self.value_type(id, reference)?
                    }
                };
                return self.borrow_value(id, slots, handle, expected, source);
            }
            ExpressionNode::Range(_) => return unserved("range"),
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
            ExpressionNode::ZeroValue(_) => return unserved("zero value"),
        };
        Ok(Expression {
            call_context: None,
            kind,
            result: Some(ValueType::Scalar(result, Qualification::NONE)),
            source,
        })
    }
}
