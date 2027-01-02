// Support for `bodies`: main expression lowering dispatch translating frozen
// `ExpressionNode`s and Stage 02â€“04 side-tables into `crate::body::Expression`.

use super::*;

struct PendingBinary {
    handle: ExpressionHandle,
    binary: syntax_trees::expression::TableBinaryExpression,
    result_type: Option<ValueType>,
    expected_scalar: Option<ValueType>,
    is_shift: bool,
    source: SourceOrigin,
}

impl<'a, 'ctx> BodyLowerer<'a, 'ctx> {
    fn finish_literal_field(
        &mut self,
        field: ExpressionHandle,
        value: &mut Expression,
        expected: ValueType,
        source: SourceOrigin,
    ) -> Checked<()> {
        if let Some(actual) = value.result
            && let Some(mut detail) = self.context.const_argument_mismatch(expected, actual)
        {
            if let Some(local_name) = self.scope.slot_names().last() {
                detail.push_str(&format!(
                    " while initializing `{}::entry::{local_name}`",
                    self.names.machine
                ));
            }
            return Err(crate::reject(self.machine_id, value.source, detail));
        }
        if !self.coerce_reference_field_value(value, expected, source)
            && value.result != Some(expected)
        {
            self.coerce_literal_expression(field, value, expected);
        }

        // Compare whole-value domains once both carriers are concrete. Package
        // witnesses and projected memberships are checked on the lowered form.
        if let ValueType::Record(required_record, required, _) = expected
            && let Some(ValueType::Record(actual_record, actual, _)) = value.result
            && required_record == actual_record
            && required.domains != actual.domains
        {
            let describe = |domains: crate::body::DomainSet| {
                if domains.is_empty() {
                    "no domain".to_owned()
                } else {
                    self.context.format_domain_set(domains, "value")
                }
            };
            return Err(crate::reject(
                self.machine_id,
                self.origin_for_expression(field),
                format!(
                    "this value's type carries {} and the field it initializes declares {} while reading the body of `{}`",
                    describe(actual.domains),
                    describe(required.domains),
                    self.names.machine,
                ),
            ));
        }
        Ok(())
    }

    fn lower_binary_expression(
        &mut self,
        root_handle: ExpressionHandle,
        root_result_type: Option<ValueType>,
        root_expected: Option<ValueType>,
        root_source: SourceOrigin,
    ) -> Checked<Expression> {
        let mut spine = Vec::new();
        let mut cursor = root_handle;
        let mut cur_result_type = root_result_type;
        let mut cur_expected = root_expected;
        let mut cur_source = root_source;
        let mut folded_leaf = None;
        while let ExpressionNode::Binary(binary) =
            *self.context.syntax.expressions.expression(cursor)
        {
            if matches!(
                binary.operator,
                BinaryOperator::Equal | BinaryOperator::NotEqual
            ) && let Some(folded) = self.try_lower_type_equality_binary(
                binary.operator,
                binary.left,
                binary.right,
                cur_source,
            ) {
                folded_leaf = Some(folded);
                break;
            }
            let is_value_binary = !matches!(
                binary.operator,
                BinaryOperator::And
                    | BinaryOperator::Or
                    | BinaryOperator::Equal
                    | BinaryOperator::NotEqual
                    | BinaryOperator::Less
                    | BinaryOperator::LessOrEqual
                    | BinaryOperator::Greater
                    | BinaryOperator::GreaterOrEqual
            );
            let expected_scalar = if is_value_binary {
                cur_result_type.or(cur_expected).and_then(|ty| match ty {
                    ValueType::Scalar(scalar, _) => Some(ValueType::plain(scalar)),
                    _ => None,
                })
            } else {
                None
            };
            let is_shift = matches!(
                binary.operator,
                BinaryOperator::ShiftLeft | BinaryOperator::ShiftRight
            );
            spine.push(PendingBinary {
                handle: cursor,
                binary,
                result_type: cur_result_type,
                expected_scalar,
                is_shift,
                source: cur_source,
            });
            cursor = binary.left;
            cur_expected = expected_scalar;
            if matches!(
                self.context.syntax.expressions.expression(cursor),
                ExpressionNode::Binary(_)
            ) {
                cur_source = self.origin_for_expression(cursor);
                cur_result_type = self.expression_value_type(cursor)?;
            } else {
                break;
            }
        }
        let mut left = match folded_leaf {
            Some(expr) => expr,
            None => self.lower_expression_into(cursor, Default::default(), cur_expected, false)?,
        };
        for frame in spine.into_iter().rev() {
            let right = self.lower_expression_into(
                frame.binary.right,
                Default::default(),
                if frame.is_shift {
                    None
                } else {
                    frame.expected_scalar
                },
                false,
            )?;
            left = self.finish_binary_expression(frame, left, right)?;
        }
        Ok(left)
    }

    fn finish_binary_expression(
        &mut self,
        frame: PendingBinary,
        mut left: Expression,
        mut right: Expression,
    ) -> Checked<Expression> {
        let PendingBinary {
            handle,
            binary,
            result_type,
            expected_scalar,
            is_shift,
            source,
        } = frame;
        self.coerce_accessor_read_any(&mut left)?;
        self.coerce_accessor_read_any(&mut right)?;
        if matches!(
            binary.operator,
            BinaryOperator::Equal | BinaryOperator::NotEqual
        ) {
            for operand in [&left, &right] {
                if let Some(ValueType::Record(record_id, qualification, _)) = operand.result {
                    let owner = self
                        .context
                        .record_metadata_for(record_id)
                        .and_then(|meta| meta.owner);
                    super::super::access::authorize_data_whole_access(
                        &self.context,
                        self.machine_id,
                        owner.and_then(symbol_resolved_trees::side_table::SymbolId::new),
                        true,
                        false,
                        source,
                    )?;
                    for domain in qualification.domains.members() {
                        if let Some(handle) = self
                            .context
                            .item_for_symbol(domain.declaration.arena_index())
                            && let syntax_trees::item::Item::Domain(definition) =
                                self.context.syntax.items.item(handle)
                            && let Some(plan) =
                                super::super::access::domain_policy_plan(&self.context, definition)
                            && (plan.observations.iter().any(|(_, demand)| demand.is_none())
                                || plan.readers.iter().any(|(_, readers)| readers.is_empty()))
                        {
                            return Err(crate::reject(
                                self.machine_id,
                                source,
                                format!(
                                    "equality reads the whole value, but the access policy of `{}` makes part of it inaccessible",
                                    definition.name.as_str(self.context.syntax)
                                ),
                            ));
                        }
                    }
                }
            }
        }
        if let Some(target_ty) = expected_scalar {
            let syntax = self.context.syntax;
            let is_untyped_literal =
                |expr_handle: ExpressionHandle| match syntax.expressions.expression(expr_handle) {
                    ExpressionNode::Integer(lit) => lit.landing().is_none(),
                    ExpressionNode::Float(spelling) => spelling
                        .literal(syntax)
                        .is_some_and(|lit| lit.landing().is_none()),
                    _ => false,
                };
            if is_untyped_literal(binary.left) && left.result != Some(target_ty) {
                self.coerce_literal_expression(binary.left, &mut left, target_ty);
            }
            if !is_shift && is_untyped_literal(binary.right) && right.result != Some(target_ty) {
                self.coerce_literal_expression(binary.right, &mut right, target_ty);
            }
        }
        // Short-circuit folding is only sound when the left operand is a
        // compile-time boolean constant (for example from `T == u64` type
        // equality). Folding `lhs || true` or `lhs && false` would discard
        // side effects, traps, or obligations in `lhs`, and folding
        // `lhs || false` / `lhs && true` is an unrequested optimization.
        if binary.operator == BinaryOperator::Or {
            if matches!(left.kind, ExpressionKind::Boolean(true)) {
                return Ok(Expression::new(
                    ExpressionKind::Boolean(true),
                    result_type.or_else(|| {
                        Some(ValueType::plain(ScalarType::BooleanBits(
                            semantic_vocabulary::BooleanWidth::BYTE,
                        )))
                    }),
                    source,
                ));
            }
            if right.result == result_type && matches!(left.kind, ExpressionKind::Boolean(false)) {
                return Ok(right);
            }
        } else if binary.operator == BinaryOperator::And {
            if matches!(left.kind, ExpressionKind::Boolean(false)) {
                return Ok(Expression::new(
                    ExpressionKind::Boolean(false),
                    result_type.or_else(|| {
                        Some(ValueType::plain(ScalarType::BooleanBits(
                            semantic_vocabulary::BooleanWidth::BYTE,
                        )))
                    }),
                    source,
                ));
            }
            if right.result == result_type && matches!(left.kind, ExpressionKind::Boolean(true)) {
                return Ok(right);
            }
        }
        // When expanding domain predicates (`self <= 10`), untyped integer literals
        // inherit the peer operand's integer carrier type instead of defaulting to `u64`.
        if !matches!(
            binary.operator,
            BinaryOperator::ShiftLeft | BinaryOperator::ShiftRight
        ) {
            if let (
                ExpressionNode::Integer(literal),
                Some(peer_ty @ ValueType::Scalar(peer_scalar @ ScalarType::Integer(peer_int), _)),
            ) = (
                self.context.syntax.expressions.expression(binary.right),
                left.result,
            ) && literal.landing().is_none()
                && !(peer_int.is_address()
                    && matches!(
                        binary.operator,
                        BinaryOperator::Add | BinaryOperator::Subtract
                    ))
                && right.result != Some(ValueType::plain(peer_scalar))
                && let Some(coerced) = integer_value_from_literal(literal, peer_ty)
            {
                right.kind = ExpressionKind::Integer(coerced);
                right.result = Some(ValueType::plain(peer_scalar));
            } else if let (
                ExpressionNode::Integer(literal),
                Some(peer_ty @ ValueType::Scalar(peer_scalar @ ScalarType::Integer(peer_int), _)),
            ) = (
                self.context.syntax.expressions.expression(binary.left),
                right.result,
            ) && literal.landing().is_none()
                && !(peer_int.is_address()
                    && matches!(
                        binary.operator,
                        BinaryOperator::Add | BinaryOperator::Subtract
                    ))
                && left.result != Some(ValueType::plain(peer_scalar))
                && let Some(coerced) = integer_value_from_literal(literal, peer_ty)
            {
                left.kind = ExpressionKind::Integer(coerced);
                left.result = Some(ValueType::plain(peer_scalar));
            } else if let (
                ExpressionNode::Integer(literal),
                Some(ValueType::Scalar(ScalarType::IeeeFloat(peer_fmt), _)),
            ) = (
                self.context.syntax.expressions.expression(binary.right),
                left.result,
            ) && literal.landing().is_none()
                && right.result != Some(ValueType::plain(ScalarType::IeeeFloat(peer_fmt)))
                && let Some(ieee) = float_value_from_integer_literal(literal, peer_fmt)
            {
                right.kind = ExpressionKind::Float(ieee);
                right.result = Some(ValueType::plain(ScalarType::IeeeFloat(peer_fmt)));
            } else if let (
                ExpressionNode::Integer(literal),
                Some(ValueType::Scalar(ScalarType::IeeeFloat(peer_fmt), _)),
            ) = (
                self.context.syntax.expressions.expression(binary.left),
                right.result,
            ) && literal.landing().is_none()
                && left.result != Some(ValueType::plain(ScalarType::IeeeFloat(peer_fmt)))
                && let Some(ieee) = float_value_from_integer_literal(literal, peer_fmt)
            {
                left.kind = ExpressionKind::Float(ieee);
                left.result = Some(ValueType::plain(ScalarType::IeeeFloat(peer_fmt)));
            } else if let (
                ExpressionNode::Float(spelling),
                Some(peer_ty @ ValueType::Scalar(ScalarType::IeeeFloat(peer_fmt), _)),
            ) = (
                self.context.syntax.expressions.expression(binary.right),
                left.result,
            ) && right.result != Some(peer_ty)
                && let Some(literal) = spelling.literal(self.context.syntax)
                && literal.landing().is_none()
            {
                let (_, ieee) = super::super::context::float_constant(
                    &literal,
                    Some(ScalarType::IeeeFloat(peer_fmt)),
                );
                right.kind = ExpressionKind::Float(ieee);
                right.result = Some(ValueType::plain(ScalarType::IeeeFloat(peer_fmt)));
            } else if let (
                ExpressionNode::Float(spelling),
                Some(peer_ty @ ValueType::Scalar(ScalarType::IeeeFloat(peer_fmt), _)),
            ) = (
                self.context.syntax.expressions.expression(binary.left),
                right.result,
            ) && left.result != Some(peer_ty)
                && let Some(literal) = spelling.literal(self.context.syntax)
                && literal.landing().is_none()
            {
                let (_, ieee) = super::super::context::float_constant(
                    &literal,
                    Some(ScalarType::IeeeFloat(peer_fmt)),
                );
                left.kind = ExpressionKind::Float(ieee);
                left.result = Some(ValueType::plain(ScalarType::IeeeFloat(peer_fmt)));
            }
        }
        match binary.operator {
            BinaryOperator::And => Ok(Expression::new(
                ExpressionKind::ShortCircuit {
                    conjunction: true,
                    left: std::sync::Arc::new(left),
                    right: std::sync::Arc::new(right),
                },
                result_type.or_else(|| {
                    Some(ValueType::plain(ScalarType::BooleanBits(
                        semantic_vocabulary::BooleanWidth::BYTE,
                    )))
                }),
                source,
            )),
            BinaryOperator::Or => Ok(Expression::new(
                ExpressionKind::ShortCircuit {
                    conjunction: false,
                    left: std::sync::Arc::new(left),
                    right: std::sync::Arc::new(right),
                },
                result_type.or_else(|| {
                    Some(ValueType::plain(ScalarType::BooleanBits(
                        semantic_vocabulary::BooleanWidth::BYTE,
                    )))
                }),
                source,
            )),
            other => {
                // Custom operator machine overload (e.g. `machine == f64::Marked::same`).
                let left_domain = self.expression_semantic_domain(binary.left, &left);
                let right_domain = self.expression_semantic_domain(binary.right, &right);
                // IEEE-754 unary negation (`-x`) flips the sign bit (`F32::negate` /
                // `F64::negate`) rather than subtracting from `+0.0`, which would map
                // `-(+0.0)` to `+0.0` under round-to-nearest-even.
                if binary.negation
                    && other == BinaryOperator::Subtract
                    && right_domain.is_none()
                    && let Some(ValueType::Scalar(ScalarType::IeeeFloat(right_fmt), _)) =
                        right.result
                {
                    let op_name = match right_fmt {
                        IeeeFloatFormat::Binary32 => "F32::negate",
                        IeeeFloatFormat::Binary64 => "F64::negate",
                    };
                    if let Some(operation) =
                        language_core::float_operations::canonical_exact_entry(op_name)
                    {
                        let float_type = ValueType::plain(ScalarType::IeeeFloat(right_fmt));
                        let boundary_id = self
                            .context
                            .intern_float_unary_boundary(operation, right_fmt);
                        return Ok(Expression::new(
                            ExpressionKind::Call {
                                callee: CallTarget::Boundary {
                                    boundary: boundary_id,
                                    installed_interrupt: None,
                                },
                                required_contract: None,
                                static_reach_binding: None,
                                static_reach_arguments: std::sync::Arc::from([]),
                                forwarded_binders: std::sync::Arc::from([]),
                                proof_arguments: std::sync::Arc::from([]),
                                arguments: std::sync::Arc::from([right]),
                                designated: None,
                            },
                            Some(float_type),
                            source,
                        ));
                    }
                }
                let custom_operator_target = self
                    .context
                    .resolve_call_target(
                        self.source,
                        self.boundary_call_site_scope(),
                        handle,
                        ExpressionHandle::default(),
                        result_type,
                    )
                    .or_else(|| {
                        let left_type = left.result?;
                        let right_type = right.result?;
                        self.context
                            .resolve_operator_machine(
                                self.machine_id,
                                other,
                                left_type,
                                right_type,
                                left_domain,
                                right_domain,
                                self.signatures,
                            )
                            .map(ResolvedSideTableCall::Machine)
                    });
                if let Some(resolved_target) = custom_operator_target {
                    let callee = match resolved_target {
                        ResolvedSideTableCall::Machine(machine_id) => {
                            CallTarget::Machine(machine_id)
                        }
                        ResolvedSideTableCall::Boundary(boundary_id) => CallTarget::Boundary {
                            boundary: boundary_id,
                            installed_interrupt: None,
                        },
                    };
                    let call_result = if lower_binary_operator(other).is_comparison() {
                        result_type.or_else(|| {
                            Some(ValueType::plain(ScalarType::BooleanBits(
                                semantic_vocabulary::BooleanWidth::BYTE,
                            )))
                        })
                    } else {
                        match resolved_target {
                            ResolvedSideTableCall::Machine(machine_id) => self
                                .signatures
                                .get(machine_id)
                                .and_then(|sig| sig.result)
                                .or(result_type)
                                .or(left.result),
                            ResolvedSideTableCall::Boundary(_) => result_type.or(left.result),
                        }
                    };
                    return Ok(Expression::new(
                        ExpressionKind::Call {
                            callee,
                            required_contract: None,
                            static_reach_binding: None,
                            static_reach_arguments: std::sync::Arc::from([]),
                            forwarded_binders: std::sync::Arc::from([]),
                            proof_arguments: std::sync::Arc::from([]),
                            arguments: std::sync::Arc::from([left, right]),
                            designated: None,
                        },
                        call_result,
                        source,
                    ));
                }
                if let (
                    Some(ValueType::Scalar(ScalarType::IeeeFloat(left_fmt), _)),
                    Some(ValueType::Scalar(ScalarType::IeeeFloat(right_fmt), _)),
                ) = (left.result, right.result)
                    && left_fmt == right_fmt
                {
                    let float_op_name = match other {
                        BinaryOperator::Add => Some(("Float::add", false)),
                        BinaryOperator::Subtract => Some(("Float::subtract", false)),
                        BinaryOperator::Multiply => Some(("Float::multiply", false)),
                        BinaryOperator::Divide => Some(("Float::divide", false)),
                        BinaryOperator::Equal => Some(("Float::equal", true)),
                        BinaryOperator::NotEqual => Some(("Float::not_equal", true)),
                        BinaryOperator::Less => Some(("Float::less", true)),
                        BinaryOperator::LessOrEqual => Some(("Float::less_or_equal", true)),
                        BinaryOperator::Greater => Some(("Float::greater", true)),
                        BinaryOperator::GreaterOrEqual => Some(("Float::greater_or_equal", true)),
                        _ => None,
                    };
                    if let Some((op_name, is_comparison)) = float_op_name
                        && let Some(operation) =
                            language_core::float_operations::canonical_exact_entry(op_name)
                    {
                        let float_type = ValueType::plain(ScalarType::IeeeFloat(left_fmt));
                        let boundary_id = self.context.intern_float_binary_boundary(
                            operation,
                            left_fmt,
                            is_comparison,
                        );
                        // Core float predicates return bool8. Keep the call at its exact
                        // ABI type and materialize its truth at the expression's width.
                        let call_result = if is_comparison {
                            ValueType::plain(ScalarType::BooleanBits(
                                semantic_vocabulary::BooleanWidth::BYTE,
                            ))
                        } else {
                            float_type
                        };
                        let call = Expression::new(
                            ExpressionKind::Call {
                                callee: CallTarget::Boundary {
                                    boundary: boundary_id,
                                    installed_interrupt: None,
                                },
                                required_contract: None,
                                static_reach_binding: None,
                                static_reach_arguments: std::sync::Arc::from([]),
                                forwarded_binders: std::sync::Arc::from([]),
                                proof_arguments: std::sync::Arc::from([]),
                                arguments: std::sync::Arc::from([left, right]),
                                designated: None,
                            },
                            Some(call_result),
                            source,
                        );
                        if is_comparison
                            && let Some(ValueType::Scalar(scalar, _)) = result_type
                            && scalar.is_boolean()
                            && scalar
                                != ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE)
                        {
                            return Ok(Expression::new(
                                ExpressionKind::Strict {
                                    operation: Strict::Equal,
                                    policy: None,
                                    left: std::sync::Arc::new(call),
                                    right: std::sync::Arc::new(Expression::new(
                                        ExpressionKind::Boolean(true),
                                        Some(call_result),
                                        source,
                                    )),
                                },
                                result_type,
                                source,
                            ));
                        }
                        return Ok(call);
                    }
                }
                let strict_op = lower_binary_operator(other);
                if strict_op.is_comparison() {
                    // Comparisons inspect raw scalar values; keeping a pure numeric-policy
                    // qualification (`Wrapping` / `Saturating`, no predicate domains) on a
                    // nested arithmetic operand (`cursor + lag < 32`) forces `operations.rs`
                    // to insert a `Jump` block parameter via `establish_predicates`, hiding
                    // the arithmetic expression identity from Stage 06 comparison proofs.
                    for operand in [&mut left, &mut right] {
                        if matches!(operand.kind, ExpressionKind::Strict { .. })
                            && let Some(ValueType::Scalar(scalar, qual)) = operand.result
                            && qual.policy.is_some()
                            && qual.domains.is_empty()
                        {
                            operand.result = Some(ValueType::plain(scalar));
                        }
                    }
                }
                let is_bitwise = matches!(
                    strict_op,
                    Strict::BitwiseAnd | Strict::BitwiseOr | Strict::BitwiseXor
                );
                let operand_policy = if strict_op.is_comparison() {
                    None
                } else if matches!(strict_op, Strict::ShiftLeft | Strict::ShiftRight) {
                    // A qualified count supplies only its stored integer.
                    left.result.and_then(|value| value.qualification().policy)
                } else {
                    left.result
                        .and_then(|ty| match ty {
                            ValueType::Scalar(_, qual) => qual.policy,
                            _ => None,
                        })
                        .or_else(|| {
                            right.result.and_then(|ty| match ty {
                                ValueType::Scalar(_, qual) => qual.policy,
                                _ => None,
                            })
                        })
                };
                let policy = if is_bitwise {
                    None
                } else {
                    Policy::of_domain(binary.policy).or(operand_policy)
                };
                let effective_result = if strict_op.is_comparison() {
                    result_type.or_else(|| {
                        Some(ValueType::plain(ScalarType::BooleanBits(
                            semantic_vocabulary::BooleanWidth::BYTE,
                        )))
                    })
                } else {
                    let base = if matches!(strict_op, Strict::ShiftLeft | Strict::ShiftRight) {
                        left.result.or(result_type).or(expected_scalar)
                    } else {
                        result_type.or(expected_scalar).or(left.result)
                    };
                    if let (Some(base_ty), Some(pol)) = (base, operand_policy) {
                        base_ty.qualified(crate::body::Qualification::of_policy(pol))
                    } else {
                        base
                    }
                };
                Ok(Expression::new(
                    ExpressionKind::Strict {
                        operation: strict_op,
                        policy,
                        left: std::sync::Arc::new(left),
                        right: std::sync::Arc::new(right),
                    },
                    effective_result,
                    source,
                ))
            }
        }
    }

    pub(super) fn lower_expression_into(
        &mut self,
        handle: ExpressionHandle,
        destination: syntax_trees::types::TypeReferenceHandle,
        expected: Option<ValueType>,
        suspension_position: bool,
    ) -> Checked<Expression> {
        let source = self.origin_for_expression(handle);
        let syntax = self.context.syntax;
        use syntax_trees::expression::ExpressionKind as SyntaxKind;
        let kind = syntax.expressions.kind(handle);
        let result_type = if (kind == SyntaxKind::RequirementBinding
            || (kind == SyntaxKind::Name && matches!(syntax.expressions.expression(handle),ExpressionNode::Name{members,application} if members.len()>=2 || application.as_ref().is_some_and(|arguments|arguments.member.is_valid()))))
            && expected.is_some_and(|ty|matches!(ty,ValueType::Scalar(ScalarType::Callable(_),_)) || matches!(ty,ValueType::Record(record,..) if self.context.finite_contracts.iter().any(|&(known,_,_)|known==record)))
        {
            expected
        } else if kind == SyntaxKind::StructLiteral
            && let ExpressionNode::StructLiteral(literal_handle) = syntax.expressions.expression(handle)
            && let Some(ValueType::Record(record_id, ..)) = expected
            && self
                .context
                .records
                .get(record_id)
                .is_some_and(|record| record.erased.iter().any(|field| field.value_parameter.is_some()))
        {
            let literal = self.context.syntax.expressions.struct_literal(*literal_handle);
            let destination_symbol = self
                .context
                .type_reference_type(destination)
                .and_then(|ty| self.context.typed.type_pool.row(ty))
                .map(|row| row.data_first)
                .or_else(|| {
                    self.context
                        .record_metadata_for(record_id)
                        .and_then(|meta| meta.owner)
                });
            let constructor_symbol = self
                .context
                .effective_expression_symbol(self.active_spec, handle)
                .map(symbol_resolved_trees::side_table::SymbolId::raw)
                .or_else(|| {
                    literal
                        .application_type
                        .is_valid()
                        .then(|| self.context.type_reference_type(literal.application_type))
                        .flatten()
                        .and_then(|ty| self.context.typed.type_pool.row(ty))
                        .map(|row| row.data_first)
                });
            let matches_destination = match (destination_symbol, constructor_symbol) {
                (Some(dest), Some(ctor)) => dest == ctor,
                (Some(dest), None) => self
                    .context
                    .item_for_symbol(dest)
                    .and_then(|handle| self.context.syntax.items.item(handle).as_data())
                    .is_some_and(|data| {
                        data.name.as_str(self.context.syntax)
                            == literal.constructor_name.as_str(self.context.syntax)
                    }),
                (None, _) => false,
            };
            if !matches_destination
                || (literal.application_type.is_valid()
                    && matches!(
                        self.context
                            .syntax
                            .type_references
                            .type_reference(literal.application_type),
                        syntax_trees::types::TypeReferenceNode::Generic { .. }
                    ))
            {
                return Err(Unserved::Expression("indexed constructor does not match its destination").at_machine(self.machine_id));
            }
            expected
        } else if kind == SyntaxKind::Member && matches!(
            syntax.expressions.expression(handle),
            ExpressionNode::Member(member_handle)
                if self.package_receiver(
                    self.context.syntax.expressions.member(*member_handle).receiver
                )
        )
        {
            // The stored schema owns the binder. Only the receiver can open it.
            None
        } else if matches!(kind, SyntaxKind::Call | SyntaxKind::Member)
            || (kind == SyntaxKind::Name && matches!(
                syntax.expressions.expression(handle),
                ExpressionNode::Name {
                    application: None,
                    ..
                }
            ) && self.is_local_callable(handle))
        {
            self.expression_value_type(handle).ok().flatten()
        } else if matches!(
            kind,
            SyntaxKind::Block | SyntaxKind::StructLiteral | SyntaxKind::ArrayLiteral
        ) {
            match self.expression_value_type(handle) {
                Ok(ty) => ty.or(expected),
                Err(_) if expected.is_some() => expected,
                Err(error) => return Err(error),
            }
        } else {
            self.expression_value_type(handle)?
        };

        // Stage 04 folded constants only short-circuit semantically required
        // constant sites (`const` item / generic parameter references and
        // compile-time data layout queries). Arbitrary runtime expressions
        // (`2u64 + 3u64`, constant blocks, constant array indexing, etc.) lower
        // to their real Psi operations so Stage 06 checks the unoptimized
        // program and optional folding belongs to `SparseConditionalConstantPropagation`.
        let suppress_const_fold = self.skip_top_level_const_fold;
        if suppress_const_fold {
            self.skip_top_level_const_fold = false;
        }
        if !suppress_const_fold
            && self.is_required_stage_05_const_site(handle, kind)
            && let Some(const_value) = self
                .context
                .effective_expression_const(self.active_spec, handle)
            && let Some(folded) = self.lower_prepared_const(const_value, result_type, source)?
        {
            return Ok(folded);
        }
        if kind == SyntaxKind::Call {
            return self.lower_call_expression(
                handle,
                result_type,
                expected,
                suspension_position,
                source,
            );
        }
        match syntax.expressions.expression(handle) {
            &ExpressionNode::Boolean(value) => Ok(Expression::new(
                ExpressionKind::Boolean(value),
                Some(result_type.unwrap_or_else(|| {
                    ValueType::plain(ScalarType::BooleanBits(
                        semantic_vocabulary::BooleanWidth::BYTE,
                    ))
                })),
                source,
            )),
            ExpressionNode::Integer(literal) => {
                let target_type = if literal.landing().is_none()
                    && let Some(ValueType::Scalar(
                        scalar @ (ScalarType::Integer(_) | ScalarType::IeeeFloat(_)),
                        _,
                    )) = expected
                {
                    Some(ValueType::plain(scalar))
                } else {
                    result_type
                };
                if literal.landing().is_none()
                    && let Some(ValueType::Scalar(ScalarType::IeeeFloat(format), _)) = target_type
                    && let Some(ieee) = float_value_from_integer_literal(literal, format)
                {
                    return Ok(Expression::new(
                        ExpressionKind::Float(ieee),
                        Some(ValueType::plain(ScalarType::IeeeFloat(format))),
                        source,
                    ));
                }
                let effective_type = match target_type {
                    Some(ty)
                        if !(literal.is_negative()
                            && ty
                                .scalar()
                                .and_then(|scalar| scalar.as_integer())
                                .is_some_and(|int_type| {
                                    int_type.sign() == IntegerSign::Unsigned
                                })) =>
                    {
                        ty
                    }
                    _ => {
                        let default_int = literal
                            .landing()
                            .and_then(|landing| {
                                let sign = if landing.landed_type.is_signed() {
                                    IntegerSign::Signed
                                } else {
                                    IntegerSign::Unsigned
                                };
                                match landing.landed_type.bit_width() {
                                    Some(bits) => u16::try_from(bits).ok().and_then(|bit_width| {
                                        IntegerType::new(sign, bit_width).ok()
                                    }),
                                    None => Some(IntegerType::unbounded(sign)),
                                }
                            })
                            .unwrap_or_else(|| {
                                let sign = if literal.is_negative() {
                                    IntegerSign::Signed
                                } else {
                                    IntegerSign::Unsigned
                                };
                                IntegerType::new(sign, 64).expect("i64/u64")
                            });
                        ValueType::plain(ScalarType::Integer(default_int))
                    }
                };
                let literal_kind = if let Some(integer_value) =
                    integer_value_from_literal(literal, effective_type)
                {
                    ExpressionKind::Integer(integer_value)
                } else if let Some(big) = literal.value_bignum()
                    && effective_type
                        .scalar()
                        .and_then(|scalar| scalar.as_integer())
                        .is_some_and(|int_type| int_type.admits_big(&big))
                {
                    ExpressionKind::WideInteger(std::sync::Arc::new(big))
                } else {
                    return Err(
                        Unserved::Expression("integer literal exceeds i128/u128 carrier")
                            .at_machine(self.machine_id),
                    );
                };
                if let ValueType::Scalar(scalar, qual) = effective_type
                    && !qual.is_none()
                {
                    return Ok(Expression::new(
                        ExpressionKind::Requalify(std::sync::Arc::new(Expression::new(
                            literal_kind,
                            Some(ValueType::plain(scalar)),
                            source,
                        ))),
                        Some(effective_type),
                        source,
                    ));
                }
                Ok(Expression::new(literal_kind, Some(effective_type), source))
            }
            ExpressionNode::Float(spelling) => {
                let literal = spelling.literal(self.context.syntax).ok_or_else(|| {
                    Unserved::Expression("invalid float literal spelling")
                        .at_machine(self.machine_id)
                })?;
                if literal.landing().is_none()
                    && let Some(target_ty @ ValueType::Scalar(ScalarType::Integer(int_ty), _)) =
                        result_type
                    && let Some(exact_int) = bignum::BigRational::from_decimal_str(literal.text())
                        .and_then(|exact| exact.to_integer_exact())
                {
                    let kind = if int_ty.sign() == IntegerSign::Signed {
                        exact_int
                            .to_i128()
                            .map(|value| ExpressionKind::Integer(IntegerValue::Signed(value)))
                            .unwrap_or_else(|| {
                                ExpressionKind::WideInteger(std::sync::Arc::new(exact_int))
                            })
                    } else if !exact_int.is_negative() {
                        exact_int
                            .to_u128()
                            .map(|value| ExpressionKind::Integer(IntegerValue::Unsigned(value)))
                            .unwrap_or_else(|| {
                                ExpressionKind::WideInteger(std::sync::Arc::new(exact_int))
                            })
                    } else {
                        ExpressionKind::WideInteger(std::sync::Arc::new(exact_int))
                    };
                    return Ok(Expression::new(kind, Some(target_ty), source));
                }
                let (format, ieee) = super::super::context::float_constant(
                    &literal,
                    result_type.and_then(ValueType::scalar),
                );
                Ok(Expression::new(
                    ExpressionKind::Float(ieee),
                    Some(ValueType::plain(ScalarType::IeeeFloat(format))),
                    source,
                ))
            }
            &ExpressionNode::UndeterminedNaN(float_format) => {
                let (format, ieee) = match float_format {
                    numeric_literals::FloatFormat::F32 => (
                        IeeeFloatFormat::Binary32,
                        IeeeFloatValue::Binary32(f32::NAN.to_bits()),
                    ),
                    numeric_literals::FloatFormat::F64 => (
                        IeeeFloatFormat::Binary64,
                        IeeeFloatValue::Binary64(f64::NAN.to_bits()),
                    ),
                };
                Ok(Expression::new(
                    ExpressionKind::Float(ieee),
                    Some(ValueType::plain(ScalarType::IeeeFloat(format))),
                    source,
                ))
            }
            ExpressionNode::String(bytes) => {
                if let Some(ValueType::Record(record_id, _, _)) = result_type
                    && self
                        .context
                        .records
                        .get(record_id)
                        .is_some_and(|rec| matches!(rec.shape, StorageShape::FixedArray { .. }))
                {
                    let u8_int = IntegerType::new(IntegerSign::Unsigned, 8).expect("u8");
                    let u8_val_ty = ValueType::plain(ScalarType::Integer(u8_int));
                    let elements = bytes
                        .iter()
                        .map(|&byte| {
                            let int_val = IntegerValue::Unsigned(u128::from(byte));
                            Expression::new(
                                ExpressionKind::Integer(int_val),
                                Some(u8_val_ty),
                                source,
                            )
                        })
                        .collect();
                    return Ok(Expression::new(
                        ExpressionKind::Array { elements },
                        result_type,
                        source,
                    ));
                }
                let effective_result = match result_type {
                    Some(ty) => Some(ty),
                    None => self.context.lower_type(
                        self.machine_id,
                        TypeId::STR,
                        self.spec_type_args,
                    )?,
                };
                Ok(Expression::new(
                    ExpressionKind::ByteLiteral(std::sync::Arc::from(&bytes[..])),
                    effective_result,
                    source,
                ))
            }
            &ExpressionNode::ZeroValue(type_ref) => {
                let effective_result = match result_type {
                    Some(ty) => Some(ty),
                    None => {
                        if let Some(ty) = self.context.type_reference_type(type_ref) {
                            let concrete = substitute_generic_param_type(
                                &self.context,
                                ty,
                                self.spec_type_args,
                            );
                            self.context.lower_type(
                                self.machine_id,
                                concrete,
                                self.spec_type_args,
                            )?
                        } else {
                            None
                        }
                    }
                };
                if let Some(ValueType::Record(record_id, _, _)) = effective_result {
                    let owner = self
                        .context
                        .record_metadata_for(record_id)
                        .and_then(|meta| meta.owner);
                    super::super::access::authorize_data_construction(
                        &self.context,
                        self.machine_id,
                        owner.and_then(symbol_resolved_trees::side_table::SymbolId::new),
                        source,
                    )?;
                }
                Ok(Expression::new(
                    ExpressionKind::Zero,
                    effective_result,
                    source,
                ))
            }
            &ExpressionNode::ArrayLiteral(elements_span) => {
                let element_handles: Vec<ExpressionHandle> = self
                    .context
                    .syntax
                    .expressions
                    .expression_handles(elements_span)
                    .to_vec();
                let expected_scalar_type = match expected.or(result_type) {
                    Some(ValueType::Record(record_id, _, _)) => {
                        self.context
                            .records
                            .get(record_id)
                            .and_then(|record| match record.shape {
                                StorageShape::FixedArray {
                                    element,
                                    qualification,
                                    ..
                                } => self.context.records.get(element).and_then(|elem_rec| {
                                    match elem_rec.shape {
                                        StorageShape::PrimitiveScalar {
                                            scalar_type,
                                            qualification: elem_qual,
                                        } => {
                                            let effective = crate::body::Qualification {
                                                secrecy: qualification
                                                    .secrecy
                                                    .join(elem_qual.secrecy),
                                                policy: qualification.policy.or(elem_qual.policy),
                                                domains: if qualification.domains.is_empty() {
                                                    elem_qual.domains
                                                } else {
                                                    qualification.domains
                                                },
                                            };
                                            Some(ValueType::Scalar(scalar_type, effective))
                                        }
                                        _ => None,
                                    }
                                }),
                                _ => None,
                            })
                    }
                    _ => None,
                };
                let expected_element_record = match expected.or(result_type) {
                    Some(ValueType::Record(record_id, _, _)) => self
                        .context
                        .records
                        .get(record_id)
                        .and_then(|record| match record.shape {
                            StorageShape::FixedArray {
                                element,
                                qualification,
                                ..
                            } => {
                                let is_scalar = matches!(
                                    self.context.records.get(element).map(|rec| &rec.shape),
                                    Some(StorageShape::PrimitiveScalar { .. })
                                );
                                (!is_scalar).then_some(ValueType::Record(
                                    element,
                                    qualification,
                                    Default::default(),
                                ))
                            }
                            _ => None,
                        }),
                    _ => None,
                };
                let mut elements = Vec::with_capacity(element_handles.len());
                for element_handle in element_handles {
                    let mut elem = self.lower_expression_into(
                        element_handle,
                        syntax_trees::types::TypeReferenceHandle::default(),
                        expected_scalar_type.or(expected_element_record),
                        false,
                    )?;
                    if matches!(
                        elem.kind,
                        ExpressionKind::Borrow { ref place, .. }
                            if matches!(
                                place.kind,
                                ExpressionKind::CollectionView { .. }
                                    | ExpressionKind::CollectionSubslice { .. }
                            )
                    ) && let ExpressionKind::Borrow { place, .. } = elem.kind
                    {
                        elem = std::sync::Arc::unwrap_or_clone(place);
                    }
                    if let Some(target_ty) = expected_element_record {
                        let elem_source = elem.source;
                        self.coerce_reference_field_value(&mut elem, target_ty, elem_source);
                    }
                    if let Some(ValueType::Record(target, required, _)) = expected_element_record
                        && let Some(ValueType::Record(actual, held, regions)) = elem.result
                        && actual == target
                        && held != required
                        && held.policy == required.policy
                        && held.domains.is_subset_of(&required.domains)
                    {
                        for instance in required.domains.members() {
                            if !held.domains.contains(instance)
                                && let Some(application) =
                                    self.context.nominal.iter().find(|application| {
                                        application.carrier == target
                                            && application.instance == instance
                                    })
                                && let crate::qualifications::NominalPredicate::Condition(predicate) =
                                    &application.predicate
                            {
                                let mut qualified = elem
                                    .result
                                    .ok_or_else(|| self.index_error())?
                                    .qualification();
                                qualified.domains = qualified
                                    .domains
                                    .with(instance)
                                    .ok_or_else(|| self.index_error())?;
                                elem = Expression {
                                    call_context: None,
                                    source: elem.source,
                                    result: Some(ValueType::Record(target, qualified, regions)),
                                    kind: ExpressionKind::Establish {
                                        operand: std::sync::Arc::new(elem),
                                        clauses: std::sync::Arc::from([(**predicate).clone()]),
                                        const_values: std::sync::Arc::from([]),
                                        stated: terminal_check_tables::program::EstablishedCondition::DomainMembership(Box::from(application.identity.as_ref())),
                                    },
                                };
                            }
                        }
                    }
                    if let Some(target_ty) = expected_scalar_type
                        && elem.result != Some(target_ty)
                    {
                        let preserve_elem_qual = matches!(
                            (elem.result, target_ty),
                            (
                                Some(ValueType::Scalar(_, elem_qual)),
                                ValueType::Scalar(_, target_qual),
                            ) if !elem_qual.is_none() && target_qual.is_none()
                        );
                        if !preserve_elem_qual {
                            self.coerce_literal_expression(element_handle, &mut elem, target_ty);
                        }
                    }
                    elements.push(elem);
                }
                let effective_array_result = if let Some(ValueType::Scalar(scalar_type, qual)) =
                    elements.first().and_then(|elem| elem.result)
                    && !qual.is_none()
                    && elements
                        .iter()
                        .all(|elem| elem.result == Some(ValueType::Scalar(scalar_type, qual)))
                {
                    let elem_rec = self.context.intern_scalar_element_record(scalar_type, qual);
                    let arr_rec = self.context.intern_fixed_array_record(
                        elem_rec,
                        crate::body::Qualification::NONE,
                        elements.len() as u64,
                        terminal_psi::StructuralMultiplicity::Unrestricted,
                    );
                    Some(ValueType::record(arr_rec))
                } else if let Some(ValueType::Record(elem_rec, qual, _)) =
                    elements.first().and_then(|elem| elem.result)
                    && !qual.is_none()
                    && elements.iter().all(|elem| {
                        matches!(
                            elem.result,
                            Some(ValueType::Record(rec, elem_qual, _))
                                if rec == elem_rec && elem_qual == qual
                        )
                    })
                {
                    let elem_mult = self.context.element_multiplicity(elem_rec);
                    let arr_rec = self.context.intern_fixed_array_record(
                        elem_rec,
                        qual,
                        elements.len() as u64,
                        elem_mult,
                    );
                    Some(ValueType::record(arr_rec))
                } else {
                    result_type
                };
                if let Some(ValueType::Record(record_id, _, _)) =
                    expected.or(effective_array_result)
                    && let Some(record) = self.context.records.get(record_id)
                    && let StorageShape::FixedArray {
                        length: terminal_psi::ArrayExtent::Literal(expected_length),
                        ..
                    } = record.shape
                    && elements.len() as u64 != expected_length
                {
                    return Err(crate::reject(
                        self.machine_id,
                        source,
                        format!(
                            "cannot prove array literal length ({}) matches target-dependent extent ({expected_length})",
                            elements.len(),
                        ),
                    ));
                }
                Ok(Expression::new(
                    ExpressionKind::Array {
                        elements: std::sync::Arc::from(elements),
                    },
                    effective_array_result,
                    source,
                ))
            }
            ExpressionNode::Indexed(indexed) => {
                use super::collections::Selection;
                let selection = match self.context.syntax.expressions.expression(indexed.index) {
                    ExpressionNode::Range(range) => Selection::Range(
                        range.start.is_valid().then_some(range.start),
                        range.end.is_valid().then_some(range.end),
                    ),
                    _ => Selection::Element(indexed.index),
                };
                self.lower_collection_selection(indexed.collection, selection, result_type, source)
            }
            ExpressionNode::SavedSubject(saved) => self
                .saved_subjects
                .iter()
                .rev()
                .find_map(|(capture, expr)| (*capture == saved.capture).then(|| expr.clone()))
                .ok_or_else(|| {
                    Unserved::Expression("unresolved SavedSubject capture")
                        .at_machine(self.machine_id)
                }),
            ExpressionNode::Match(match_expr) => self.lower_match_expression(
                handle,
                *match_expr,
                destination,
                expected,
                result_type,
                source,
            ),
            ExpressionNode::Name {
                members,
                application,
            } => {
                let members = *members;
                if let Some(binding) = &self.self_substitution
                    && let [name] = self
                        .context
                        .syntax
                        .expressions
                        .identifier_path_members(members)
                    && let Some((_, value)) = binding
                        .indices
                        .iter()
                        .find(|(parameter, _)| *parameter == name.as_str(self.context.syntax))
                {
                    return Ok(value.clone());
                }
                if !self.evidence.held.is_empty()
                    && let [ident] = self
                        .context
                        .syntax
                        .expressions
                        .identifier_path_members(members)
                    && let Some(slot) = self.scope.lookup_name(ident.as_str(self.context.syntax))
                    && self.evidence.held.iter().any(|(held, _)| *held == slot)
                {
                    return Err(
                        Unserved::Expression("runtime use of erased indexed evidence")
                            .at_machine(self.machine_id),
                    );
                }
                let symbol = self
                    .context
                    .effective_expression_symbol(self.active_spec, handle);
                if let Some(symbol_id) = symbol {
                    // 1. Local or formal slot bound by Stage 02 SymbolId.
                    if let Some(slot) = self.scope.lookup_symbol(symbol_id.raw()) {
                        if self.scope.markers.iter().any(|(bound, _)| *bound == slot) {
                            return Err(self.index_error());
                        }
                        if !self.erased_context && self.scope.is_erased(slot) {
                            return Err(crate::reject(
                                self.machine_id,
                                source,
                                "runtime use of an erased binding",
                            ));
                        }
                        let slot_type = self.scope.slot_type(slot).or(result_type);
                        return Ok(Expression::new(
                            ExpressionKind::Slot(slot),
                            slot_type,
                            source,
                        ));
                    }
                    // 1b. Direct data-layout query constant (`const SIZE: u64 = size_of::<T>()`):
                    // preserve as `ScalarApplication::LayoutObservation` so target-closure
                    // predicates and array extents share one observation identity.
                    if let Some(item_handle) = self.context.item_for_symbol(symbol_id.raw())
                        && let syntax_trees::item::Item::Const(const_def) =
                            self.context.syntax.items.item(item_handle)
                        && matches!(
                            self.context
                                .resolved
                                .call_route_for_expression(
                                    self.context.dense_index,
                                    const_def.value()
                                )
                                .map(|route| route.kind),
                            Some(symbol_resolved_trees::side_table::CallRouteKind::DataLayout(_))
                        )
                        && self.context.syntax.expressions.kind(const_def.value())
                            == SyntaxKind::Call
                        && let Some(layout_expr) =
                            self.try_lower_data_layout_query(const_def.value(), source)?
                    {
                        if !self.erased_context
                            && let ExpressionKind::ScalarApplication { application } =
                                layout_expr.kind
                            && let Some(crate::side_table_lowering::context::ScalarAppEntry::LayoutObservation(subject, _)) =
                                self.context
                                    .layout_observations
                                    .get(application.get().saturating_sub(1) as usize)
                                    .copied()
                            && self.context.layout_storage_records.iter().any(|row| {
                                row.record_id == subject
                                    && !self.context.prepared.fixed_layouts.iter().any(|entry| {
                                        entry.value_symbol_id == row.value_symbol_id
                                            && entry.policy_symbol_id == row.policy_symbol_id
                                            && entry.policy_const_args.as_slice()
                                                == row.policy_const_args.as_ref()
                                    })
                            })
                        {
                            let eval_app = self.context.intern_deferred_const_scalar_application(
                                self.machine_id,
                                symbol_id.raw(),
                                item_handle,
                            )?;
                            return Ok(Expression::new(ExpressionKind::ScalarApplication {
                                    application: eval_app,
                                }, layout_expr.result, source));
                        }
                        return Ok(layout_expr);
                    }
                    // 2. Stage 04 folded declaration constant.
                    if let Some(const_value) =
                        self.context.prepared.symbol_const_value(symbol_id.raw())
                    {
                        let declared_const_type = if let Some(item_handle) =
                            self.context.item_for_symbol(symbol_id.raw())
                            && let syntax_trees::item::Item::Const(const_def) =
                                self.context.syntax.items.item(item_handle)
                            && const_def.type_reference.is_valid()
                            && let Some(ty_id) =
                                self.context.type_reference_type(const_def.type_reference)
                        {
                            self.context
                                .lower_type_for_reference(
                                    self.machine_id,
                                    const_def.type_reference,
                                    ty_id,
                                    &[],
                                )?
                                .or(result_type)
                        } else {
                            result_type
                        };
                        if let Some(folded) =
                            self.lower_prepared_const(const_value, declared_const_type, source)?
                        {
                            return Ok(folded);
                        }
                    }
                    // 2b. Unfolded `Item::Const` declaration fallback.
                    if let Some(item_handle) = self.context.item_for_symbol(symbol_id.raw())
                        && let syntax_trees::item::Item::Const(const_def) =
                            self.context.syntax.items.item(item_handle)
                    {
                        return self.lower_expression(const_def.value());
                    }
                }
                // 3. Fallback by written identifier name for formals/locals or nullary sum cases.
                let path = self
                    .context
                    .syntax
                    .expressions
                    .identifier_path_members(members);
                if path.len() == 2 {
                    let type_name = path[0].as_str(self.context.syntax);
                    let bound_name = path[1].as_str(self.context.syntax);
                    if let Some(bound_expr) =
                        builtin_integer_bound_expression(type_name, bound_name, result_type, source)
                    {
                        return Ok(bound_expr);
                    }
                }
                if path.len() == 1 {
                    let ident_name = path[0].as_str(self.context.syntax);
                    if ident_name == "self"
                        && let Some(ref substituted) = self.self_substitution
                    {
                        return Ok(substituted.subject.clone());
                    }
                    if let Some(slot) = self.scope.lookup_name(ident_name) {
                        if self.scope.markers.iter().any(|(bound, _)| *bound == slot) {
                            return Err(self.index_error());
                        }
                        if !self.erased_context && self.scope.is_erased(slot) {
                            return Err(crate::reject(
                                self.machine_id,
                                source,
                                "runtime use of an erased binding",
                            ));
                        }
                        let slot_type = self.scope.slot_type(slot).or(result_type);
                        return Ok(Expression::new(
                            ExpressionKind::Slot(slot),
                            slot_type,
                            source,
                        ));
                    }
                    // 3b. Specialized `const` generic parameter (`machine f<const N: u64>`).
                    if let Some(const_expr) =
                        self.lookup_const_generic_param(ident_name, result_type, source)?
                    {
                        return Ok(const_expr);
                    }
                }
                if let Some(ValueType::Record(record_id, _, _)) = result_type
                    && let Some(record) = self.context.records.get(record_id)
                    && let StorageShape::Record(fields) = &record.shape
                    && fields.is_empty()
                {
                    return Ok(Expression::new(
                        ExpressionKind::Record {
                            mutable_omission: None,
                            fields: std::sync::Arc::from([]),
                            erased: std::sync::Arc::from([]),
                            package_witnesses: std::sync::Arc::from([]),
                        },
                        result_type,
                        source,
                    ));
                }
                let trailing_name = application
                    .as_ref()
                    .and_then(|applied| {
                        let mut next_member = applied.member;
                        let mut last_name = None;
                        while let Some(member) =
                            self.context.syntax.expressions.static_member(next_member)
                        {
                            if let Some(ident) = member.path.last() {
                                last_name = Some(ident.as_str(self.context.syntax));
                            }
                            next_member = member
                                .application
                                .as_ref()
                                .map_or(Handle::default(), |nested| nested.member);
                        }
                        last_name
                    })
                    .or_else(|| path.last().map(|ident| ident.as_str(self.context.syntax)));
                let case_record_type = result_type.or(expected);
                if let Some(ValueType::Record(record_id, _, _)) = case_record_type
                    && let Some(last_name) = trailing_name
                    && let Some(metadata) = self.context.record_metadata_for(record_id)
                    && let Some(case_index) = metadata
                        .case_names
                        .iter()
                        .position(|name| name.as_ref() == last_name)
                {
                    return Ok(Expression::new(
                        ExpressionKind::Case {
                            mutable_omission: None,
                            case: case_index,
                            fields: std::sync::Arc::from([]),
                            erased: std::sync::Arc::from([]),
                        },
                        case_record_type,
                        source,
                    ));
                }
                if let Some(ValueType::Record(record, _, _)) = expected.or(result_type)
                    && let Some(rows) = self
                        .context
                        .finite_contracts
                        .chunk_by(|a, b| a.0 == b.0)
                        .find(|group| group[0].0 == record)
                    && let Some(member) = symbol
                    && let Some(selected) = self.context.machine_source_for_symbol(member.raw())
                {
                    let rows: Vec<_> = rows
                        .iter()
                        .map(|&(_, value, contract)| (value, contract))
                        .collect();
                    let mut fields = Vec::with_capacity(rows.len());
                    for (index, (value, contract)) in rows.into_iter().enumerate() {
                        let target = {
                            let mut targets = self.context.plans_for_source(selected).filter_map(|plan| {
                                if plan.state_index != 0 {
                                    return None;
                                }
                                let [raw] = self.context.prepared.specialization_type_args(plan.spec_id?) else {
                                    return None;
                                };
                                let argument = prepared_source::side_table::decode_spec_const_value(*raw)?;
                                matches!(self.context.prepared.const_value(argument), Some(PreparedConstValue::Uint(actual)) if actual == value)
                                    .then_some(plan.machine_id)
                            });
                            targets.next().filter(|_| targets.next().is_none())
                        };
                        let Some(target) = target else {
                            return Err(Unserved::Call("missing or ambiguous constant family row")
                                .at_machine(self.machine_id));
                        };
                        let descriptor = self.context.intern_machine_descriptor(
                            target,
                            contract,
                            format!("family#{}::<{value}>", member.raw()),
                            None,
                        );
                        fields.push((
                            index,
                            Expression::new(
                                ExpressionKind::MachineValue {
                                    contract,
                                    descriptor,
                                },
                                Some(ValueType::plain(ScalarType::Callable(contract))),
                                source,
                            ),
                        ));
                    }
                    return Ok(Expression::new(
                        ExpressionKind::Record {
                            fields: std::sync::Arc::from(fields),
                            mutable_omission: None,
                            erased: std::sync::Arc::from([]),
                            package_witnesses: std::sync::Arc::from([]),
                        },
                        Some(ValueType::record(record)),
                        source,
                    ));
                }
                // 4. Machine value reference (`f` passed/stored as a callable value).
                // Prefer the expected contract when concrete, but preserve the machine's own
                // concrete signature when the expected contract mentions an uninstantiated hidden
                // package witness so package construction can infer the witness from the machine.
                let expected_has_package_witness = expected.is_some_and(|ty| {
                    let ValueType::Scalar(ScalarType::Callable(contract_id), _) = ty else {
                        return false;
                    };
                    if self.context.package_schemas.is_empty() {
                        return false;
                    }
                    let Some(contract) = self.context.callables.contracts.get(contract_id) else {
                        return false;
                    };
                    let is_witness_record =
                        |rec_id: semantic_vocabulary::StructuralTypeId| -> bool {
                        let direct = self
                            .context
                            .package_schemas
                            .iter()
                            .any(|schema| schema.witnesses.contains(&rec_id));
                        if direct {
                            return true;
                        }
                        let Some(row) = self.context.records.get(rec_id) else {
                            return false;
                        };
                        if let StorageShape::Reference { referent, .. } = row.shape
                            && self
                                .context
                                .package_schemas
                                .iter()
                                .any(|schema| schema.witnesses.contains(&referent))
                        {
                            return true;
                        }
                        self.context.package_schemas.iter().any(|schema| {
                            schema.witnesses.iter().any(|&witness_id| {
                                self.context
                                    .records
                                    .get(witness_id)
                                    .is_some_and(|wrow| {
                                        !wrow.identity.is_empty()
                                            && row.identity.contains(wrow.identity.as_ref())
                                    })
                            })
                        })
                    };
                    contract
                        .signature
                        .parameters
                        .iter()
                        .chain(contract.signature.result.iter())
                        .any(|vt| matches!(vt, ValueType::Record(rec_id, ..) if is_witness_record(*rec_id)))
                });
                let result_type = if expected_has_package_witness {
                    if let (
                        Some(ValueType::Scalar(ScalarType::Callable(expr_contract_id), expr_qual)),
                        Some(ValueType::Scalar(ScalarType::Callable(expected_contract_id), _)),
                    ) = (result_type, expected)
                        && expr_contract_id != expected_contract_id
                        && let (Some(expr_contract), Some(expected_contract)) = (
                            self.context
                                .callables
                                .contracts
                                .get(expr_contract_id)
                                .cloned(),
                            self.context
                                .callables
                                .contracts
                                .get(expected_contract_id)
                                .cloned(),
                        )
                        && (expr_contract.signature.operational
                            != expected_contract.signature.operational
                            || expr_contract.signature.reaches
                                != expected_contract.signature.reaches
                            || expr_contract.signature.invokes
                                != expected_contract.signature.invokes
                            || expr_contract.signature.crashes
                                != expected_contract.signature.crashes
                            || expr_contract.signature.termination
                                != expected_contract.signature.termination
                            || expr_contract.envelope.invocations
                                != expected_contract.envelope.invocations)
                    {
                        // Keep the concrete witness-substituted parameter/result types from
                        // `result_type` while preserving the expected field/alias contract's
                        // operational ceilings so distinct callable aliases sharing a `TypeId`
                        // never intern a bogus descriptor against a colliding alias.
                        let mut merged_signature = expr_contract.signature;
                        merged_signature.operational = expected_contract.signature.operational;
                        merged_signature.reaches = expected_contract.signature.reaches;
                        merged_signature.invokes = expected_contract.signature.invokes;
                        merged_signature.crashes = expected_contract.signature.crashes;
                        merged_signature.termination = expected_contract.signature.termination;
                        let merged_contract_id = self.context.intern_callable_contract(
                            expr_contract.identity.as_ref().to_owned(),
                            merged_signature,
                            expr_contract.requires_origins,
                            expected_contract.envelope.invocations,
                        );
                        Some(ValueType::Scalar(
                            ScalarType::Callable(merged_contract_id),
                            expr_qual,
                        ))
                    } else {
                        result_type.or(expected.filter(|ty| {
                            matches!(ty, ValueType::Scalar(ScalarType::Callable(_), _))
                        }))
                    }
                } else {
                    expected
                        .filter(|ty| matches!(ty, ValueType::Scalar(ScalarType::Callable(_), _)))
                        .or(result_type)
                };
                if let Some(ValueType::Scalar(ScalarType::Callable(contract_id), _)) = result_type {
                    let target_machine = self
                        .active_spec
                        .and_then(|spec_id| {
                            let slot = self.context.dense_index.expression_slot(handle)?;
                            let local_index = self
                                .context
                                .prepared
                                .local_expression_index(spec_id, slot)?;
                            match self
                                .context
                                .prepared
                                .closed_call_target(spec_id, local_index)?
                            {
                                prepared_source::side_table::PreparedCallTarget::Machine {
                                    spec_id: target,
                                } => self.context.machine_for_spec(target),
                                _ => None,
                            }
                        })
                        .or_else(|| {
                            symbol.and_then(|selected| self.context.selected_machine_id(selected))
                        });
                    if let Some(machine_id) = target_machine {
                        let app_name = path
                            .last()
                            .map(|ident| ident.as_str(self.context.syntax).to_owned())
                            .unwrap_or_else(|| format!("machine#{}", machine_id.get()));
                        let descriptor = self.context.intern_machine_descriptor(
                            machine_id,
                            contract_id,
                            app_name,
                            None,
                        );
                        return Ok(Expression::new(
                            ExpressionKind::MachineValue {
                                contract: contract_id,
                                descriptor,
                            },
                            result_type,
                            source,
                        ));
                    }
                }
                if !self.erased_context
                    && let Some(symbol) = symbol
                {
                    if let Some(&(_, def_handle)) = self
                        .context
                        .resolved
                        .mathematical_definitions
                        .iter()
                        .find(|(candidate, _)| *candidate == symbol)
                    {
                        let def = self.context.syntax.root_mathematical_definition(def_handle);
                        let name = def.name.as_str(self.context.syntax);
                        let message = match def.body {
                            syntax_trees::item::MathematicalDefinitionBody::Assumption => {
                                format!(
                                    "mathematical assumption `{name}` has no executable realization"
                                )
                            }
                            syntax_trees::item::MathematicalDefinitionBody::Definition(_)
                            | syntax_trees::item::MathematicalDefinitionBody::DependentArrow {
                                ..
                            } => {
                                format!(
                                    "transparent machine equation `{name}` has no executable realization"
                                )
                            }
                        };
                        return Err(crate::reject(self.machine_id, source, message));
                    }
                    if let Some(item_handle) = self.context.item_for_symbol(symbol.raw())
                        && let syntax_trees::item::Item::Machine(machine_decl) =
                            self.context.syntax.items.item(item_handle)
                        && !self.context.allow_external_chi_boundaries
                        && crate::side_table_lowering::declarations::is_standalone_mathematical_assumption(
                            &self.context,
                            symbol.raw(),
                            machine_decl,
                        )
                    {
                        return Err(crate::reject(
                            self.machine_id,
                            source,
                            format!(
                                "mathematical assumption `{}` has no executable realization",
                                machine_decl.name.as_str(self.context.syntax)
                            ),
                        ));
                    }
                }
                let mut error =
                    Unserved::Expression("unresolved identifier in side-table lowering")
                        .at_machine(self.machine_id);
                error.source_span = Some(self.context.syntax.expressions.source_span(handle));
                Err(error)
            }
            ExpressionNode::RequirementBinding(binding) => {
                let Some(ValueType::Scalar(ScalarType::Callable(contract_id), _)) = result_type
                else {
                    return Err(Unserved::Expression(
                        "requirement binding missing Callable contract type",
                    )
                    .at_machine(self.machine_id));
                };
                let requirement_name = binding.requirement.as_str(self.context.syntax).to_owned();
                let target_machine = self
                    .context
                    .effective_expression_symbol(self.active_spec, handle)
                    .and_then(|sym| self.context.machine_for_symbol(sym.raw()))
                    .or_else(|| {
                        binding
                            .machine
                            .is_valid()
                            .then(|| {
                                self.context
                                    .effective_expression_symbol(self.active_spec, binding.machine)
                                    .and_then(|sym| self.context.machine_for_symbol(sym.raw()))
                            })
                            .flatten()
                    })
                    .ok_or_else(|| {
                        Unserved::Expression("unresolved target machine in RequirementBinding")
                            .at_machine(self.machine_id)
                    })?;
                let trait_name = binding.trait_name.as_str(self.context.syntax);
                let descriptor = self.context.intern_machine_descriptor(
                    target_machine,
                    contract_id,
                    format!("{trait_name}::{requirement_name}"),
                    Some(requirement_name),
                );
                Ok(Expression::new(
                    ExpressionKind::MachineValue {
                        contract: contract_id,
                        descriptor,
                    },
                    result_type,
                    source,
                ))
            }
            ExpressionNode::Atomic(atomic) => {
                let place = self.lower_expression(atomic.value)?;
                let mut operands = Vec::new();
                if atomic.result.is_valid() {
                    operands.push(self.lower_expression(atomic.result)?);
                }
                let event = match atomic.ordering {
                    language_core::atomic::AtomicOrderingPlan::Load(ordering) => {
                        terminal_psi::AtomicAccessEvent::Load { ordering }
                    }
                    language_core::atomic::AtomicOrderingPlan::Store(ordering) => {
                        terminal_psi::AtomicAccessEvent::Store { value: 0, ordering }
                    }
                    language_core::atomic::AtomicOrderingPlan::ReadModifyWrite(ordering) => {
                        terminal_psi::AtomicAccessEvent::ReadModifyWrite {
                            operation: terminal_psi::AtomicReadModifyWrite::FetchAdd,
                            operand: 0,
                            ordering,
                        }
                    }
                    language_core::atomic::AtomicOrderingPlan::Swap(ordering) => {
                        terminal_psi::AtomicAccessEvent::Swap { value: 0, ordering }
                    }
                    language_core::atomic::AtomicOrderingPlan::CompareExchange {
                        success,
                        failure,
                    } => terminal_psi::AtomicAccessEvent::CompareExchange {
                        expected: 0,
                        replacement: operands.len().saturating_sub(1),
                        success,
                        failure,
                    },
                    language_core::atomic::AtomicOrderingPlan::CompareExchangeOnce {
                        success,
                        failure,
                    } => {
                        let observation = match atomic.result_custody {
                            language_core::atomic::AtomicExpressionResultCustody::Exchange(
                                language_core::atomic::AtomicCompareExchangeOutcomeIdentity::AtomicTryExchangeOnceOutcome,
                            ) => language_core::atomic::AtomicCompareExchangeObservationAxis::NonObserving,
                            _ => language_core::atomic::AtomicCompareExchangeObservationAxis::Observing,
                        };
                        terminal_psi::AtomicAccessEvent::CompareExchangeOnce {
                            custody: language_core::atomic::AtomicCompareExchangeOnceResultCustody::for_observation(
                                observation,
                            ),
                            expected: 0,
                            replacement: operands.len().saturating_sub(1),
                            success,
                            failure,
                        }
                    }
                };
                Ok(Expression::new(
                    ExpressionKind::Atomic(AtomicOperation::Access(AtomicAccess {
                        place: std::sync::Arc::new(place),
                        event,
                        operands: std::sync::Arc::from(operands),
                        result: atomic.result_custody,
                        installs: None,
                    })),
                    result_type,
                    source,
                ))
            }
            ExpressionNode::Binary(_) => {
                self.lower_binary_expression(handle, result_type, expected, source)
            }
            ExpressionNode::Unary(unary) => {
                let operand = self.lower_expression(unary.operand)?;
                let operand_result = operand.result;
                let kind = match unary.operator {
                    UnaryOperator::LogicalNot => ExpressionKind::Not(std::sync::Arc::new(operand)),
                    UnaryOperator::BitwiseNot => {
                        ExpressionKind::BitwiseNot(std::sync::Arc::new(operand))
                    }
                    UnaryOperator::Dereference => {
                        if let ExpressionKind::Slot(slot) = operand.kind
                            && self.scope.is_borrowed(slot)
                            && !matches!(self.context.syntax.expressions.expression(unary.operand),
                                ExpressionNode::Unary(inner) if inner.operator == UnaryOperator::Dereference)
                        {
                            return Ok(operand);
                        }
                        ExpressionKind::Referent(std::sync::Arc::new(operand))
                    }
                };
                let result = if unary.operator == UnaryOperator::Dereference {
                    match (result_type, operand_result) {
                        (_, Some(ValueType::Record(record, _, _)))
                            if let Some(StorageShape::Reference { referent, .. }) =
                                self.context.records.get(record).map(|row| &row.shape)
                                && matches!(
                                    self.context.records.get(*referent).map(|row| &row.shape),
                                    Some(StorageShape::Reference { .. })
                                ) =>
                        {
                            Some(ValueType::record(*referent))
                        }
                        (Some(ValueType::Record(rec, qual, regions)), Some(op_ty))
                            if qual.is_none() && !op_ty.qualification().is_none() =>
                        {
                            Some(ValueType::Record(rec, op_ty.qualification(), regions))
                        }
                        (Some(ValueType::Scalar(scalar, qual)), Some(op_ty))
                            if qual.is_none() && !op_ty.qualification().is_none() =>
                        {
                            Some(ValueType::Scalar(scalar, op_ty.qualification()))
                        }
                        (rt, _) => rt,
                    }
                } else {
                    result_type
                };
                Ok(Expression::new(kind, result, source))
            }
            ExpressionNode::Cast(cast_handle) => {
                let cast = self.context.syntax.expressions.cast(*cast_handle);
                let restricted_view = cast.form.is_recast()
                    && (!cast.semantic_domain.is_empty()
                        || self
                            .context
                            .type_reference_has_constrained_descendant(destination));
                let value =
                    self.lower_cast_expression(handle, *cast, result_type, expected, source)?;
                if restricted_view {
                    self.check_recast_domain(&value)?;
                }
                Ok(value)
            }
            ExpressionNode::Call(_) => unreachable!("call handled by the dispatch column"),
            ExpressionNode::StructLiteral(literal_handle) => {
                let literal = self
                    .context
                    .syntax
                    .expressions
                    .struct_literal(*literal_handle);
                let result_type = match (result_type, expected) {
                    (
                        Some(ValueType::Record(expr_id, _, _)),
                        Some(ValueType::Record(expected_id, exp_qual, exp_mult)),
                    ) if expr_id != expected_id
                        && (self
                            .context
                            .qualified_record_bases
                            .contains(&(expr_id, expected_id))
                            || self.context.records.get(expr_id).is_some_and(|expr_rec| {
                                self.context
                                    .records
                                    .get(expected_id)
                                    .is_some_and(|exp_rec| {
                                        exp_rec
                                            .identity
                                            .strip_prefix(expr_rec.identity.as_ref())
                                            .is_some_and(|rest| {
                                                rest.starts_with('[') && rest.ends_with(']')
                                            })
                                    })
                            })
                            || (!literal.application_type.is_valid()
                                && (self
                                    .context
                                    .record_metadata_for(expr_id)
                                    .and_then(|meta| meta.owner)
                                    .is_some_and(|owner| {
                                        self.context
                                            .record_metadata_for(expected_id)
                                            .and_then(|meta| meta.owner)
                                            == Some(owner)
                                    })
                                    || self
                                        .context
                                        .trait_record(expr_id)
                                        .zip(self.context.trait_record(expected_id))
                                        .is_some_and(|((actual, _), (expected, _))| {
                                            actual == expected
                                        })))) =>
                    {
                        Some(ValueType::Record(expected_id, exp_qual, exp_mult))
                    }
                    _ => result_type,
                };
                let Some(ValueType::Record(record_id, _, _)) = result_type else {
                    return Err(
                        Unserved::Expression("struct literal missing Record result type")
                            .at_machine(self.machine_id),
                    );
                };
                let metadata = self
                    .context
                    .record_metadata_for(record_id)
                    .ok_or_else(|| {
                        Unserved::Expression("missing metadata for RecordType")
                            .at_machine(self.machine_id)
                    })?
                    .clone();
                super::super::access::authorize_data_construction(
                    &self.context,
                    self.machine_id,
                    metadata
                        .owner
                        .and_then(symbol_resolved_trees::side_table::SymbolId::new),
                    source,
                )?;
                let literal_fields = self
                    .context
                    .syntax
                    .expressions
                    .struct_fields(literal.fields)
                    .to_vec();

                if !metadata.case_names.is_empty() {
                    // Sum case construction: `Choice::B { v: 10 }`
                    let ctor_name = literal.constructor_name.as_str(self.context.syntax);
                    let symbol = self
                        .context
                        .effective_expression_symbol(self.active_spec, handle);
                    let case_index = self
                        .context
                        .case_index(record_id, symbol, ctor_name)
                        .ok_or_else(|| {
                            Unserved::Expression("unknown sum case in struct literal")
                                .at_machine(self.machine_id)
                        })?;
                    let case_field_types: Vec<Option<ValueType>> = self
                        .context
                        .records
                        .get(record_id)
                        .and_then(|rec| match &rec.shape {
                            StorageShape::Sum(cases) => cases.get(case_index),
                            _ => None,
                        })
                        .map(|case_ty| {
                            case_ty
                                .fields
                                .iter()
                                .map(|field| Some(field.value_type))
                                .collect()
                        })
                        .unwrap_or_default();
                    let erased = self.record_witnesses(
                        record_id,
                        Some(case_index),
                        destination,
                        Some(&literal_fields),
                        source,
                    )?;
                    let allow_mutable_omission = self.allow_mutable_omission;
                    self.allow_mutable_omission = false;
                    let payload_names = &metadata.case_field_names[case_index];
                    let mut fields = Vec::with_capacity(literal_fields.len());
                    for (ordinal, field) in literal_fields.iter().enumerate() {
                        let field_name = field.name.as_str(self.context.syntax);
                        if self.is_erased_field(record_id, Some(case_index), field_name) {
                            continue;
                        }
                        let field_index = payload_names
                            .iter()
                            .position(|name| name.as_ref() == field_name)
                            .or_else(|| erased.is_empty().then_some(ordinal))
                            .ok_or_else(|| {
                                Unserved::Expression("unknown field in erased constructor")
                                    .at_machine(self.machine_id)
                            })?;
                        let expected_field_type =
                            case_field_types.get(field_index).copied().flatten();
                        let mut value = self.lower_expression_into(
                            field.value,
                            syntax_trees::types::TypeReferenceHandle::invalid(),
                            expected_field_type,
                            false,
                        )?;
                        if let Some(Some(expected_ty)) = case_field_types.get(field_index) {
                            self.finish_literal_field(
                                field.value,
                                &mut value,
                                *expected_ty,
                                source,
                            )?;
                        }
                        fields.push((field_index, value));
                    }
                    self.allow_mutable_omission = allow_mutable_omission;
                    let authored_count = fields.len();
                    let has_omissions = authored_count < case_field_types.len();
                    if !literal.zero_omitted_fields
                        && has_omissions
                        && let Some((missing_index, _)) =
                            case_field_types
                                .iter()
                                .enumerate()
                                .find(|(field_index, _)| {
                                    !fields.iter().any(|(present, _)| present == field_index)
                                })
                        && let Some(field_name) = payload_names.get(missing_index)
                    {
                        return Err(crate::reject(
                            self.machine_id,
                            source,
                            format!("this literal omits `{field_name}`"),
                        ));
                    }
                    let mutable_omission = if literal.zero_omitted_fields && has_omissions {
                        for (field_index, expected) in case_field_types.iter().enumerate() {
                            if fields.iter().any(|(present, _)| *present == field_index) {
                                continue;
                            }
                            if let Some(expected_ty) = *expected {
                                if self.type_has_zero_representation(expected_ty) {
                                    fields.push((
                                        field_index,
                                        self.zero_default_expression(
                                            expected_ty,
                                            allow_mutable_omission,
                                            source,
                                        ),
                                    ));
                                } else if !allow_mutable_omission
                                    && let ValueType::Record(rec_id, ..) = expected_ty
                                    && matches!(
                                        self.context.records.get(rec_id).map(|rec| &rec.shape),
                                        Some(StorageShape::Reference { .. })
                                    )
                                {
                                    return Err(crate::reject(
                                        self.machine_id,
                                        source,
                                        "zeroed storage supplies no borrowed reference",
                                    ));
                                }
                            }
                        }
                        allow_mutable_omission.then_some(authored_count)
                    } else {
                        None
                    };
                    Ok(Expression::new(
                        ExpressionKind::Case {
                            mutable_omission,
                            case: case_index,
                            fields: std::sync::Arc::from(fields),
                            erased: std::sync::Arc::from(erased),
                        },
                        result_type,
                        source,
                    ))
                } else {
                    // Record construction: `Point { x: 1, y: 2 }` or nominal trait record
                    // construction: `Increment { apply: next }`.
                    let erased = self.record_witnesses(
                        record_id,
                        None,
                        destination,
                        Some(&literal_fields),
                        source,
                    )?;
                    let target_trait_record = self
                        .context
                        .trait_record(record_id)
                        .map(|(owner, name)| (owner, name.to_owned()));
                    let record_field_types: Vec<Option<ValueType>> = self
                        .context
                        .records
                        .get(record_id)
                        .map(|rec| {
                            rec.fields()
                                .iter()
                                .map(|field| Some(field.value_type))
                                .collect()
                        })
                        .unwrap_or_default();
                    let allow_mutable_omission = self.allow_mutable_omission;
                    self.allow_mutable_omission = false;
                    let mut fields = Vec::with_capacity(literal_fields.len());
                    for (ordinal, field) in literal_fields.iter().enumerate() {
                        let field_name = field.name.as_str(self.context.syntax);
                        if self.is_erased_field(record_id, None, field_name) {
                            continue;
                        }
                        let qualified_field_name = field.qualifier.as_ref().map(|qualifier| {
                            format!("{}::{field_name}", qualifier.as_str(self.context.syntax))
                        });
                        let field_index = qualified_field_name
                            .as_deref()
                            .and_then(|qualified| {
                                metadata
                                    .field_names
                                    .iter()
                                    .position(|name| name.as_ref() == qualified)
                            })
                            .or_else(|| {
                                metadata
                                    .field_names
                                    .iter()
                                    .position(|name| name.as_ref() == field_name)
                            })
                            .or_else(|| erased.is_empty().then_some(ordinal))
                            .ok_or_else(|| {
                                Unserved::Expression("unknown field in erased constructor")
                                    .at_machine(self.machine_id)
                            })?;
                        // Fail-closed nominal trait check: a callable field projected from
                        // another nominal trait (`Other { apply: source.apply }`) must not be
                        // rebound to a different trait, and a named machine must satisfy the
                        // target trait requirement.
                        if let Some((target_owner, ref target_trait)) = target_trait_record
                            && self
                                .context
                                .trait_field_is_machine_requirement(target_owner, field_name)
                        {
                            match self.context.syntax.expressions.expression(field.value) {
                                ExpressionNode::Member(member_handle) => {
                                    let member =
                                        self.context.syntax.expressions.member(*member_handle);
                                    let receiver_expression =
                                        self.lower_expression(member.receiver)?;
                                    let recv_base = match receiver_expression.kind {
                                        ExpressionKind::Borrow { place, .. } => {
                                            std::sync::Arc::unwrap_or_clone(place)
                                        }
                                        _ => receiver_expression,
                                    };
                                    if let Some(ValueType::Record(src_rec_id, _, _)) =
                                        recv_base.result
                                        && let Some((source_owner, src_trait)) =
                                            self.context.trait_record(src_rec_id)
                                        && !self
                                            .context
                                            .typed
                                            .qualifications
                                            .inherits(target_owner.raw(), source_owner.raw())
                                    {
                                        return Err(crate::reject(
                                            self.machine_id,
                                            self.origin_for_expression(field.value),
                                            format!(
                                                "cannot rebind nominal trait callable to another trait: this value has the machine contract `{src_trait}::{field_name}` but the field it initializes requires `{target_trait}::{field_name}`"
                                            ),
                                        ));
                                    }
                                }
                                ExpressionNode::Name { .. } => {
                                    let target_machine = self
                                        .context
                                        .effective_expression_symbol(self.active_spec, field.value)
                                        .and_then(|selected| {
                                            self.context.selected_machine_id(selected)
                                        });
                                    if let Some(target_machine_id) = target_machine
                                        && let Some(target_plan) =
                                            self.context.machine_plan(target_machine_id)
                                        && let Some(target_decl) =
                                            self.context.machine_decl(target_plan.source)
                                    {
                                        let qualifier = field
                                            .qualifier
                                            .as_ref()
                                            .map(|name| name.as_str(self.context.syntax));
                                        let required = self
                                            .context
                                            .qualified_trait_owner(target_owner, qualifier);
                                        let allowed = |candidate| {
                                            required.is_some_and(|owner| {
                                                self.context
                                                    .typed
                                                    .qualifications
                                                    .inherits(owner.raw(), candidate)
                                            })
                                        };
                                        let satisfies_via_conformance = target_plan
                                            .source
                                            .conformance()
                                            .and_then(|item| self.context.conformance_owner(item))
                                            .is_some_and(|owner| allowed(owner.raw()))
                                            && target_decl.name.as_str(self.context.syntax)
                                                == field_name;
                                        let satisfies_target = satisfies_via_conformance
                                            || self
                                                .context
                                                .syntax
                                                .items
                                                .satisfies_clauses(target_decl.satisfies)
                                                .iter()
                                                .any(|clause| {
                                                    self.context
                                                        .resolved
                                                        .satisfied_trait(
                                                            clause.trait_name.source_span(),
                                                        )
                                                        .is_some_and(|owner| allowed(owner.raw()))
                                                        && clause.requirement.as_ref().is_none_or(
                                                            |requirement| {
                                                                requirement
                                                                    .as_str(self.context.syntax)
                                                                    == field_name
                                                            },
                                                        )
                                                });
                                        if !satisfies_target {
                                            return Err(crate::reject(
                                                self.machine_id,
                                                self.origin_for_expression(field.value),
                                                "a named callable type requires a selection bound to that exact requirement",
                                            ));
                                        }
                                    }
                                }
                                ExpressionNode::Match(_)
                                | ExpressionNode::Block(_)
                                | ExpressionNode::SavedSubject(_)
                                | ExpressionNode::ArrayLiteral(_)
                                | ExpressionNode::Atomic(_)
                                | ExpressionNode::Binary(_)
                                | ExpressionNode::Boolean(_)
                                | ExpressionNode::Cast(_)
                                | ExpressionNode::Call(_)
                                | ExpressionNode::Float(_)
                                | ExpressionNode::UndeterminedNaN(_)
                                | ExpressionNode::Indexed(_)
                                | ExpressionNode::Integer(_)
                                | ExpressionNode::Membership(_)
                                | ExpressionNode::Borrow(_)
                                | ExpressionNode::Range(_)
                                | ExpressionNode::RequirementBinding(_)
                                | ExpressionNode::StructLiteral(_)
                                | ExpressionNode::String(_)
                                | ExpressionNode::Unary(_)
                                | ExpressionNode::TypeExpression(_)
                                | ExpressionNode::ZeroValue(_) => {}
                            }
                        }
                        let expected_field_type = self
                            .context
                            .records
                            .get(record_id)
                            .and_then(|record| record.fields().get(field_index))
                            .map(|field| field.value_type);
                        let mut value = self.lower_expression_into(
                            field.value,
                            syntax_trees::types::TypeReferenceHandle::invalid(),
                            expected_field_type,
                            false,
                        )?;
                        let target_dest = if literal.application_type.is_valid() {
                            literal.application_type
                        } else {
                            destination
                        };
                        self.check_record_field_lifetime(
                            record_id,
                            target_dest,
                            field_name,
                            &value,
                        )?;
                        if let Some(Some(expected_ty)) = record_field_types.get(field_index) {
                            self.finish_literal_field(
                                field.value,
                                &mut value,
                                *expected_ty,
                                source,
                            )?;
                        }
                        fields.push((field_index, value));
                    }
                    self.allow_mutable_omission = allow_mutable_omission;
                    let authored_count = fields.len();
                    let has_omissions = authored_count < record_field_types.len();
                    if !literal.zero_omitted_fields
                        && has_omissions
                        && let Some((missing_index, _)) = record_field_types
                            .iter()
                            .enumerate()
                            .find(|(field_index, _)| {
                                !fields.iter().any(|(present, _)| present == field_index)
                            })
                        && let Some(field_name) = metadata.field_names.get(missing_index)
                    {
                        return Err(crate::reject(
                            self.machine_id,
                            source,
                            format!("this literal omits `{field_name}`"),
                        ));
                    }
                    let mutable_omission = if literal.zero_omitted_fields && has_omissions {
                        for (field_index, expected) in record_field_types.iter().enumerate() {
                            if fields.iter().any(|(present, _)| *present == field_index) {
                                continue;
                            }
                            if let Some(expected_ty) = *expected {
                                if self.type_has_zero_representation(expected_ty) {
                                    fields.push((
                                        field_index,
                                        self.zero_default_expression(
                                            expected_ty,
                                            allow_mutable_omission,
                                            source,
                                        ),
                                    ));
                                } else if !allow_mutable_omission
                                    && let ValueType::Record(rec_id, ..) = expected_ty
                                    && matches!(
                                        self.context.records.get(rec_id).map(|rec| &rec.shape),
                                        Some(StorageShape::Reference { .. })
                                    )
                                {
                                    return Err(crate::reject(
                                        self.machine_id,
                                        source,
                                        "zeroed storage supplies no borrowed reference",
                                    ));
                                }
                            }
                        }
                        allow_mutable_omission.then_some(authored_count)
                    } else if has_omissions {
                        let missing = metadata
                            .field_names
                            .iter()
                            .enumerate()
                            .find_map(|(field_index, name)| {
                                (!fields.iter().any(|(present, _)| *present == field_index))
                                    .then_some(name.as_ref())
                            })
                            .unwrap_or("a field");
                        return Err(crate::reject(
                            self.machine_id,
                            source,
                            format!("this literal omits `{missing}`"),
                        ));
                    } else {
                        None
                    };
                    let package_witnesses =
                        self.package_arguments(record_id, &mut fields, source)?;
                    Ok(Expression::new(
                        ExpressionKind::Record {
                            mutable_omission,
                            package_witnesses: std::sync::Arc::from(package_witnesses),
                            fields: std::sync::Arc::from(fields),
                            erased: std::sync::Arc::from(erased),
                        },
                        result_type,
                        source,
                    ))
                }
            }
            ExpressionNode::Member(member_handle) => {
                let member = self.context.syntax.expressions.member(*member_handle);
                if let Some(ValueType::Scalar(ScalarType::Callable(contract), _)) =
                    result_type.or(expected)
                    && let Some(symbol) = self
                        .context
                        .effective_expression_symbol(self.active_spec, handle)
                    && let Some(target) = self.context.selected_machine_id(symbol)
                {
                    let descriptor = self.context.intern_machine_descriptor(
                        target,
                        contract,
                        member.member.as_str(self.context.syntax).to_owned(),
                        None,
                    );
                    return Ok(Expression::new(
                        ExpressionKind::MachineValue {
                            contract,
                            descriptor,
                        },
                        Some(ValueType::plain(ScalarType::Callable(contract))),
                        source,
                    ));
                }
                if let Some(folded_query) =
                    self.try_fold_integer_query_member(member, result_type, source)?
                {
                    return Ok(folded_query);
                }
                if let ExpressionNode::Name { members, .. } =
                    self.context.syntax.expressions.expression(member.receiver)
                    && let [recv_ident] = self
                        .context
                        .syntax
                        .expressions
                        .identifier_path_members(*members)
                {
                    let recv_name = recv_ident.as_str(self.context.syntax);
                    let member_name = member.member.as_str(self.context.syntax);
                    let parameter_names = self.effective_type_parameter_names();
                    if let Some(ordinal) = parameter_names
                        .iter()
                        .position(|&param_name| param_name == recv_name)
                        && let Some(&raw_arg) = self.spec_type_args.get(ordinal)
                        && let Some(const_id) =
                            prepared_source::side_table::decode_spec_const_value(raw_arg)
                        && let Some(field_val) = self
                            .context
                            .prepared
                            .const_record_field(const_id, member_name)
                        && let Some(expr) =
                            self.lower_prepared_const(field_val, result_type, source)?
                    {
                        return Ok(expr);
                    }
                }
                let raw_base = self.lower_expression(member.receiver)?;
                let base = match raw_base.kind {
                    ExpressionKind::Borrow { place, .. } => std::sync::Arc::unwrap_or_clone(place),
                    _ => raw_base,
                };
                let Some(ValueType::Record(raw_record_id, _, _)) = base.result else {
                    return Err(Unserved::Expression("member access on non-record receiver")
                        .at_machine(self.machine_id));
                };
                let (base, record_id) = self.project_record(base, raw_record_id);
                let member_name = member.member.as_str(self.context.syntax).to_owned();
                if let Some(record_row) = self.context.records.get(record_id)
                    && matches!(
                        record_row.shape,
                        StorageShape::FixedArray { .. }
                            | StorageShape::ElementView { .. }
                            | StorageShape::ByteSequence(_)
                    )
                    && let Some(measure) =
                        crate::declaration_selection::CollectionMeasure::from_authored_spelling(
                            member_name.as_str(),
                        )
                {
                    let len_type = result_type.unwrap_or_else(|| {
                        ValueType::plain(ScalarType::Integer(
                            IntegerType::new(IntegerSign::Unsigned, 64).expect("u64"),
                        ))
                    });
                    return Ok(Expression::new(
                        ExpressionKind::CollectionMeasure {
                            base: std::sync::Arc::new(base),
                            measure,
                        },
                        Some(len_type),
                        source,
                    ));
                }

                let metadata = self.context.record_metadata_for(record_id).ok_or_else(|| {
                    Unserved::Expression("missing record metadata for member access")
                        .at_machine(self.machine_id)
                })?;

                // Sum variant payload projection (`SavedSubject.field` with `case_variant`).
                if member.case_variant.is_some()
                    || (metadata.field_names.is_empty() && !metadata.case_names.is_empty())
                {
                    let case_index = if let Some(variant_ident) = &member.case_variant {
                        let raw_variant = variant_ident.as_str(self.context.syntax);
                        self.context
                            .case_index(record_id, None, raw_variant)
                            .ok_or_else(|| {
                                Unserved::Expression("unknown sum case_variant on member access")
                                    .at_machine(self.machine_id)
                            })?
                    } else if let ExpressionNode::SavedSubject(saved) =
                        self.context.syntax.expressions.expression(member.receiver)
                        && saved.pattern_head.is_valid()
                    {
                        self.resolve_case_index(record_id, saved.pattern_head)?
                    } else if let Some((pat_expr, pat_case)) = self.active_pattern_case
                        && member.receiver == pat_expr
                    {
                        pat_case
                    } else if let Some(active_case) = self.active_dispatch_case
                        && metadata
                            .case_field_names
                            .get(active_case)
                            .is_some_and(|fields| {
                                fields
                                    .iter()
                                    .any(|name| name.as_ref() == member_name.as_str())
                            })
                    {
                        active_case
                    } else {
                        metadata
                            .case_field_names
                            .iter()
                            .position(|fields| {
                                fields
                                    .iter()
                                    .any(|name| name.as_ref() == member_name.as_str())
                            })
                            .ok_or_else(|| {
                                Unserved::Expression("unknown sum payload field on member access")
                                    .at_machine(self.machine_id)
                            })?
                    };
                    let field_index = if let Some(position) = member.position {
                        position as usize
                    } else {
                        metadata
                            .case_field_names
                            .get(case_index)
                            .and_then(|fields| {
                                fields
                                    .iter()
                                    .position(|name| name.as_ref() == member_name.as_str())
                            })
                            .ok_or_else(|| {
                                Unserved::Expression("unknown payload field name on sum case")
                                    .at_machine(self.machine_id)
                            })?
                    };
                    let field_source = if matches!(source, SourceOrigin::Authored(_)) {
                        source
                    } else {
                        SourceOrigin::of(member.member.source_span())
                    };
                    super::super::access::authorize_data_field_access(
                        &self.context,
                        self.machine_id,
                        metadata
                            .owner
                            .and_then(symbol_resolved_trees::side_table::SymbolId::new),
                        &member_name,
                        self.data_access_mode,
                        field_source,
                    )?;
                    let effective_result = self
                        .context
                        .records
                        .get(record_id)
                        .and_then(|record| match &record.shape {
                            StorageShape::Sum(cases) => cases.get(case_index),
                            _ => None,
                        })
                        .and_then(|case_type| case_type.fields.get(field_index))
                        .map(|field| field.value_type)
                        .or(result_type);
                    return Ok(Expression::new(
                        ExpressionKind::Payload {
                            base: std::sync::Arc::new(base),
                            case: case_index,
                            field: field_index,
                        },
                        effective_result,
                        source,
                    ));
                }

                let is_access_view = self
                    .context
                    .views
                    .iter()
                    .find(|view| view.carrier == record_id);
                let field_index = if is_access_view.is_none()
                    && let Some(position) = member.position
                {
                    position as usize
                } else {
                    let qualified_member_name = member.qualifier.as_ref().map(|qualifier| {
                        format!("{}::{member_name}", qualifier.as_str(self.context.syntax))
                    });
                    match qualified_member_name
                        .as_deref()
                        .and_then(|qualified| {
                            metadata
                                .field_names
                                .iter()
                                .position(|name| name.as_ref() == qualified)
                        })
                        .or_else(|| {
                            metadata
                                .field_names
                                .iter()
                                .position(|name| name.as_ref() == member_name.as_str())
                        }) {
                        Some(index) => index,
                        None => {
                            if let Some(view) = is_access_view
                                && view
                                    .placement
                                    .access()
                                    .plan()
                                    .entries()
                                    .iter()
                                    .any(|entry| {
                                        entry.field() == member_name
                                            && matches!(
                                                entry.access(),
                                                access_vocabulary::FieldAccess::Inaccessible
                                            )
                                    })
                            {
                                return Err(crate::reject(
                                    self.machine_id,
                                    source,
                                    format!(
                                        "field `{member_name}` is inaccessible under its access policy"
                                    ),
                                ));
                            }
                            return Err(Unserved::Expression("unknown field name on record")
                                .at_machine(self.machine_id));
                        }
                    }
                };
                let field_source = if matches!(source, SourceOrigin::Authored(_)) {
                    source
                } else {
                    SourceOrigin::of(member.member.source_span())
                };
                super::super::access::authorize_data_field_access(
                    &self.context,
                    self.machine_id,
                    metadata
                        .owner
                        .and_then(symbol_resolved_trees::side_table::SymbolId::new),
                    &member_name,
                    self.data_access_mode,
                    field_source,
                )?;
                let effective_result = self
                    .context
                    .records
                    .get(record_id)
                    .and_then(|record| record.fields().get(field_index))
                    .map(|field| field.value_type)
                    .map(|stored| self.opened_field(record_id, &base, stored, field_source))
                    .transpose()?
                    .or(result_type);
                Ok(Expression::new(
                    ExpressionKind::Field {
                        base: std::sync::Arc::new(base),
                        field: field_index,
                    },
                    effective_result,
                    field_source,
                ))
            }
            ExpressionNode::Borrow(borrow) => {
                let saved_access_mode = self.data_access_mode;
                self.data_access_mode = match borrow.access {
                    language_core::ReferenceAccess::Shared => {
                        super::super::access::DataAccessMode::Read
                    }
                    language_core::ReferenceAccess::Mutable => {
                        super::super::access::DataAccessMode::ReadWrite
                    }
                    language_core::ReferenceAccess::WriteOnly => {
                        super::super::access::DataAccessMode::WriteOnly
                    }
                };
                let place_result = self.lower_expression(borrow.target);
                self.data_access_mode = saved_access_mode;
                let place = place_result?;
                self.borrow_selection(borrow.target, borrow.access, place, result_type, source)
            }
            ExpressionNode::Block(block) => {
                let prev_block_floor = self.block_floor.replace(self.scope.slot_count());
                let block_result = (|| -> Checked<Expression> {
                    let block_stmt_handles: Vec<StatementHandle> = self
                        .context
                        .syntax
                        .statements
                        .block_statements(block.statements)
                        .to_vec();
                    let mut block_statements = Vec::with_capacity(block_stmt_handles.len());
                    let mut diverged = false;
                    for stmt_handle in block_stmt_handles {
                        if diverged {
                            return Err(crate::reject(
                                self.machine_id,
                                source,
                                "statement after an unconditional arm",
                            ));
                        }
                        let before_len = block_statements.len();
                        self.lower_statement(stmt_handle, false, &mut block_statements)?;
                        if block_statements[before_len..].iter().any(|stmt| {
                            matches!(
                                stmt,
                                Statement::Arm {
                                    guard: ArmGuard::Always,
                                    ..
                                }
                            )
                        }) {
                            diverged = true;
                        }
                    }
                    let value = if block.tail.is_valid() {
                        if diverged {
                            return Err(crate::reject(
                                self.machine_id,
                                SourceOrigin::of(
                                    self.context.syntax.expressions.source_span(block.tail),
                                ),
                                "statement after an unconditional arm",
                            ));
                        }
                        Some(std::sync::Arc::new(self.lower_expression_into(
                            block.tail,
                            destination,
                            expected.or(result_type),
                            suspension_position,
                        )?))
                    } else {
                        None
                    };
                    let effective_result = value
                        .as_deref()
                        .and_then(|tail| self.normal_result(block.tail, tail))
                        .or(result_type);
                    Ok(Expression::new(
                        ExpressionKind::Block {
                            statements: std::sync::Arc::from(block_statements),
                            value,
                        },
                        effective_result,
                        source,
                    ))
                })();
                self.block_floor = prev_block_floor;
                block_result
            }
            ExpressionNode::Membership(membership_handle) => {
                let membership = self
                    .context
                    .syntax
                    .expressions
                    .membership(*membership_handle);
                let members = self
                    .context
                    .syntax
                    .expressions
                    .identifier_path_members(membership.domain);
                let mut predicate = self.lower_membership(
                    self.context
                        .effective_expression_symbol(self.active_spec, handle),
                    membership.value,
                    members,
                    membership.domain_arguments,
                    source,
                )?;
                // An expanded domain can end in a stored value or a call. Keep
                // that carrier intact and materialize the membership's own truth.
                if let Some(ValueType::Scalar(scalar, _)) = result_type
                    && scalar.is_boolean()
                    && predicate.result != result_type
                {
                    // The case test itself produces fresh truth. Select its
                    // carrier directly without a second pair of operations.
                    if matches!(predicate.kind, ExpressionKind::IsCase { .. }) {
                        predicate.result = result_type;
                        return Ok(predicate);
                    }
                    for _ in 0..2 {
                        predicate = Expression::new(
                            ExpressionKind::Not(std::sync::Arc::new(predicate)),
                            result_type,
                            source,
                        );
                    }
                }
                Ok(predicate)
            }
            ExpressionNode::Range(_) | ExpressionNode::TypeExpression(_) => Err(
                Unserved::Expression("expression variant not yet lowered on side-table path")
                    .at_machine(self.machine_id),
            ),
        }
    }
}

pub(in super::super) fn lower_binary_operator(operator: BinaryOperator) -> Strict {
    match operator {
        BinaryOperator::Add => Strict::Add,
        BinaryOperator::Subtract => Strict::Subtract,
        BinaryOperator::Multiply => Strict::Multiply,
        BinaryOperator::Divide => Strict::Divide,
        BinaryOperator::Modulo => Strict::Remainder,
        BinaryOperator::ShiftLeft => Strict::ShiftLeft,
        BinaryOperator::ShiftRight => Strict::ShiftRight,
        BinaryOperator::BitwiseAnd => Strict::BitwiseAnd,
        BinaryOperator::BitwiseOr => Strict::BitwiseOr,
        BinaryOperator::BitwiseXor => Strict::BitwiseXor,
        BinaryOperator::Equal => Strict::Equal,
        BinaryOperator::NotEqual => Strict::NotEqual,
        BinaryOperator::Less => Strict::Less,
        BinaryOperator::LessOrEqual => Strict::LessOrEqual,
        BinaryOperator::Greater => Strict::Greater,
        BinaryOperator::GreaterOrEqual => Strict::GreaterOrEqual,
        BinaryOperator::And | BinaryOperator::Or => unreachable!("short-circuit handled above"),
    }
}

pub(super) fn is_place_expression(expression: &Expression) -> bool {
    match &expression.kind {
        ExpressionKind::Slot(_) => true,
        ExpressionKind::Field { base, .. }
        | ExpressionKind::Payload { base, .. }
        | ExpressionKind::Index { base, .. } => is_place_expression(base),
        _ => false,
    }
}

pub(super) fn is_addressable_place_expression(expression: &Expression) -> bool {
    match &expression.kind {
        ExpressionKind::Slot(_) | ExpressionKind::Referent(_) | ExpressionKind::SavedSubject(_) => {
            true
        }
        ExpressionKind::Field { base, .. }
        | ExpressionKind::Payload { base, .. }
        | ExpressionKind::Index { base, .. }
        | ExpressionKind::ByteElement { base, .. } => is_addressable_place_expression(base),
        _ => false,
    }
}
