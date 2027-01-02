// Destination-directed expression typing, locator literal inference, and binding recording.

use super::*;

impl<'input> SideTableTyper<'input> {
    pub(super) fn apply_at_destination(
        &mut self,
        expression: ExpressionHandle,
        expected: TypeId,
        actual: TypeId,
        destination: Destination,
    ) -> Option<TypeId> {
        let expected = self.refine_type_with_active_secrecy(expected);
        let actual = self.refine_type_with_active_secrecy(actual);
        if self.in_mathematical_definition
            && actual == TypeId::BOOL
            && self.is_type_witness_type(expected)
        {
            return Some(expected);
        }
        if expected == actual {
            if !self.receiving.machine.is_empty()
                && matches!(destination, Destination::Field { .. })
                && self.is_boundary_slot_expression(expression, actual, 0)
            {
                self.record_diagnostic(
                    TypeRefusalKind::ContractMismatch,
                    self.ast.expressions.source_span(expression),
                    Some(expected),
                    Some(actual),
                    "boundary slot view cannot be materialized in a runtime record; wrap it in an ordinary proxy conformance instead".into(),
                );
                return None;
            }
            return Some(expected);
        }
        let expression_slot = self.dense_index.expression_slot(expression);
        if self.is_never_type(actual) {
            if let Some(slot) = expression_slot {
                self.write_coercion(CoercionEntry {
                    expression_slot: slot,
                    kind: CoercionKind::NeverToExpected,
                    source_type: actual,
                    target_type: expected,
                });
            }
            return Some(expected);
        }
        if let (Some((exp_carrier, exp_mod)), Some((act_carrier, act_mod))) = (
            self.typed.type_pool.classified_scalar_parts(expected),
            self.typed.type_pool.classified_scalar_parts(actual),
        ) && exp_mod == act_mod
            && act_carrier == TypeId::BOOL
            && self.is_boolean_carrier(exp_carrier)
            && Self::is_intrinsic_truth(self.ast.expressions.expression(expression))
        {
            if let Some(slot) = expression_slot {
                self.write_expression_type(slot, expected);
            }
            return Some(expected);
        }
        match (
            self.typed.type_pool.kind(expected),
            self.typed.type_pool.kind(actual),
        ) {
            // Only fresh truth results take a width here. A binding or a call
            // already has a carrier, even if its type is the default truth type.
            (Some(TypeKind::Bool | TypeKind::GenericInstance), Some(TypeKind::Bool))
                if actual == TypeId::BOOL
                    && self.is_boolean_carrier(expected)
                    && Self::is_intrinsic_truth(self.ast.expressions.expression(expression)) =>
            {
                if let Some(slot) = expression_slot {
                    self.write_expression_type(slot, expected);
                }
                Some(expected)
            }
            (Some(TypeKind::GenericInstance), Some(TypeKind::GenericInstance))
                if self.is_open_boolean(expected) && self.is_open_boolean(actual) =>
            {
                // Distinct width binders cannot act as type wildcards.
                self.record_refusal(
                    TypeRefusalKind::TypeMismatch,
                    self.ast.expressions.source_span(expression),
                    Some(expected),
                    Some(actual),
                );
                None
            }
            (Some(TypeKind::Int), Some(TypeKind::UntypedInt)) => {
                if let Some(slot) = expression_slot {
                    self.write_expression_type(slot, expected);
                    self.write_coercion(CoercionEntry {
                        expression_slot: slot,
                        kind: CoercionKind::UntypedIntMaterialize,
                        source_type: actual,
                        target_type: expected,
                    });
                    self.land_numeric_arms(expression, expected);
                }
                Some(expected)
            }
            (_, Some(TypeKind::UntypedInt))
                if self.is_generic_width_integer(expected).is_some() =>
            {
                if let Some(slot) = expression_slot {
                    self.write_expression_type(slot, expected);
                    self.write_coercion(CoercionEntry {
                        expression_slot: slot,
                        kind: CoercionKind::UntypedIntMaterialize,
                        source_type: actual,
                        target_type: expected,
                    });
                    self.land_numeric_arms(expression, expected);
                }
                Some(expected)
            }
            (Some(TypeKind::Int), Some(TypeKind::UntypedFloat))
                if self.is_exact_integer_float_literal(expression) =>
            {
                if let Some(slot) = expression_slot {
                    self.write_expression_type(slot, expected);
                    self.write_coercion(CoercionEntry {
                        expression_slot: slot,
                        kind: CoercionKind::UntypedIntMaterialize,
                        source_type: actual,
                        target_type: expected,
                    });
                    self.land_numeric_arms(expression, expected);
                }
                Some(expected)
            }
            (Some(TypeKind::UntypedFloat), Some(TypeKind::UntypedInt)) => {
                if let Some(slot) = expression_slot {
                    self.write_expression_type(slot, expected);
                }
                Some(expected)
            }
            (Some(TypeKind::Float), Some(TypeKind::UntypedFloat | TypeKind::UntypedInt)) => {
                if let Some(slot) = expression_slot {
                    self.write_expression_type(slot, expected);
                    self.write_coercion(CoercionEntry {
                        expression_slot: slot,
                        kind: CoercionKind::UntypedFloatMaterialize,
                        source_type: actual,
                        target_type: expected,
                    });
                    self.land_numeric_arms(expression, expected);
                }
                Some(expected)
            }
            _ => self.check_structural_destination(
                expression,
                expression_slot,
                expected,
                actual,
                destination,
            ),
        }
    }

    fn check_structural_destination(
        &mut self,
        expression: ExpressionHandle,
        expression_slot: Option<u32>,
        expected: TypeId,
        actual: TypeId,
        destination: Destination,
    ) -> Option<TypeId> {
        // Read-only byte-pool string literal `"..."` coerces to `@[u8]` / `@'a [u8]` or `[u8; N]`.
        if actual == TypeId::STR && self.byte_literal_destination(expected) {
            if let Some(slot) = expression_slot {
                self.write_expression_type(slot, expected);
            }
            return Some(expected);
        }

        // Mutable-to-shared reference reborrow coercion, existential reference opening
        // (`@mutable T` -> `@mutable some S`), and shared auto-borrow of temporary values (`T` -> `@T`).
        if let (Some(expected_row), Some(actual_row)) = (
            self.typed.type_pool.row(expected),
            self.typed.type_pool.row(actual),
        ) {
            if expected_row.kind == TypeKind::Reference
                && actual_row.kind == TypeKind::Reference
                && expected_row.data_first == actual_row.data_first
                && expected_row.data_second == REFERENCE_ACCESS_SHARED
                && actual_row.data_second == REFERENCE_ACCESS_MUTABLE
            {
                if let Some(slot) = expression_slot {
                    self.write_coercion(CoercionEntry {
                        expression_slot: slot,
                        kind: CoercionKind::MutableToSharedReference,
                        source_type: actual,
                        target_type: expected,
                    });
                }
                return Some(expected);
            }
            if expected_row.kind == TypeKind::Reference
                && actual_row.kind == TypeKind::Reference
                && (expected_row.data_second == actual_row.data_second
                    || (expected_row.data_second == REFERENCE_ACCESS_SHARED
                        && actual_row.data_second == REFERENCE_ACCESS_MUTABLE))
                && let (Some(exp_inner), Some(act_inner)) = (
                    TypeId::new(expected_row.data_first),
                    TypeId::new(actual_row.data_first),
                )
                && ((self.is_generic_parameter_type(exp_inner)
                    && !self.is_rigid_active_generic_parameter(exp_inner))
                    || self.typed.type_pool.types_compatible(exp_inner, act_inner)
                    || self.same_atomic_carrier(exp_inner, act_inner)
                    || (self.typed.type_pool.row(exp_inner).is_some_and(|er| {
                        self.typed.type_pool.row(act_inner).is_some_and(|ar| {
                            er.kind == TypeKind::Array
                                && ar.kind == TypeKind::Array
                                && self.typed.type_pool.array_extent(exp_inner)
                                    == self.typed.type_pool.array_extent(act_inner)
                                && TypeId::new(er.data_first).is_some_and(|ee| {
                                    TypeId::new(ar.data_first).is_some_and(|ae| {
                                        self.typed.type_pool.types_compatible(ee, ae)
                                    })
                                })
                        })
                    })))
            {
                return Some(expected);
            }
            if expected_row.kind == TypeKind::Array
                && actual_row.kind == TypeKind::Array
                && self.typed.type_pool.array_extent(expected)
                    == self.typed.type_pool.array_extent(actual)
                && let (Some(exp_elem), Some(act_elem)) = (
                    TypeId::new(expected_row.data_first),
                    TypeId::new(actual_row.data_first),
                )
                && self.typed.type_pool.types_compatible(exp_elem, act_elem)
            {
                return Some(expected);
            }
            if expected_row.kind == TypeKind::Reference
                && expected_row.data_second == REFERENCE_ACCESS_SHARED
                && actual_row.kind != TypeKind::Reference
                && let Some(exp_inner) = TypeId::new(expected_row.data_first)
                && (self.typed.type_pool.types_compatible(exp_inner, actual)
                    || (self.is_generic_parameter_type(exp_inner)
                        && !self.is_rigid_active_generic_parameter(exp_inner)))
            {
                return Some(expected);
            }
            if expected_row.kind == TypeKind::Machine
                && actual_row.kind == TypeKind::Machine
                && self.types_compatible_with_generic_expected(expected, actual, 0)
            {
                return Some(expected);
            }
            let is_empty_untyped_array = actual_row.kind == TypeKind::Array
                && self.typed.type_pool.array_extent(actual) == FixedArrayExtent::Literal(0)
                && TypeId::new(actual_row.data_first) == Some(TypeId::UNIT);
            if expected_row.kind == TypeKind::Array
                && is_empty_untyped_array
                && self.typed.type_pool.array_extent(expected) == FixedArrayExtent::Literal(0)
            {
                return Some(expected);
            }
            if expected_row.kind == TypeKind::Slice
                && actual_row.kind == TypeKind::Array
                && (is_empty_untyped_array
                    || expected_row.data_first == actual_row.data_first
                    || match (
                        TypeId::new(expected_row.data_first),
                        TypeId::new(actual_row.data_first),
                    ) {
                        (Some(exp_elem), Some(act_elem)) => {
                            self.types_compatible_for_conformance(exp_elem, act_elem, 0)
                                || match (
                                    self.typed.type_pool.row(exp_elem),
                                    self.typed.type_pool.row(act_elem),
                                ) {
                                    (Some(er), Some(ar)) => {
                                        matches!(
                                            er.kind,
                                            TypeKind::Data | TypeKind::GenericInstance
                                        ) && matches!(
                                            ar.kind,
                                            TypeKind::Data | TypeKind::GenericInstance
                                        ) && er.data_first == ar.data_first
                                    }
                                    _ => false,
                                }
                        }
                        _ => false,
                    })
            {
                if let Some(slot) = expression_slot {
                    self.write_coercion(CoercionEntry {
                        expression_slot: slot,
                        kind: CoercionKind::ArrayToSlice,
                        source_type: actual,
                        target_type: expected,
                    });
                }
                return Some(expected);
            }
        }

        // Fixed-array with const-parameter extent (e.g. `@[T; Count]`) accepts a concrete
        // fixed-array literal extent (e.g. `@[u8; 4]`) when element types are compatible;
        // and same-nominal generic data/sum types (e.g. `Vector<previous, previous_total>` ->
        // `Vector<N, Total>`) accept when reference access is compatible.
        let exp_peeled = self.typed.type_pool.peel_references(expected);
        let act_peeled = self.typed.type_pool.peel_references(actual);
        if exp_peeled != act_peeled
            && let (Some(exp_peeled_row), Some(act_peeled_row)) = (
                self.typed.type_pool.row(exp_peeled),
                self.typed.type_pool.row(act_peeled),
            )
        {
            if exp_peeled_row.kind == TypeKind::Array && act_peeled_row.kind == TypeKind::Array {
                let exp_extent = self.typed.type_pool.array_extent(exp_peeled);
                let act_extent = self.typed.type_pool.array_extent(act_peeled);
                let distinct_active_const_parameters = matches!(
                    (exp_extent, act_extent),
                    (
                        FixedArrayExtent::ConstParameter { symbol_slot: exp_sym },
                        FixedArrayExtent::ConstParameter { symbol_slot: act_sym }
                    ) if exp_sym != act_sym
                        && self.active_generic_params.iter().any(|param| {
                            param.is_const
                                && param.param_symbol.map(SymbolId::raw) == Some(exp_sym)
                        })
                        && self.active_generic_params.iter().any(|param| {
                            param.is_const
                                && param.param_symbol.map(SymbolId::raw) == Some(act_sym)
                        })
                );
                if !distinct_active_const_parameters
                    && (matches!(
                        exp_extent,
                        FixedArrayExtent::ConstParameter { .. }
                            | FixedArrayExtent::Expression { .. }
                    ) || matches!(
                        act_extent,
                        FixedArrayExtent::ConstParameter { .. }
                            | FixedArrayExtent::Expression { .. }
                    ))
                    && let (Some(exp_elem), Some(act_elem)) = (
                        TypeId::new(exp_peeled_row.data_first),
                        TypeId::new(act_peeled_row.data_first),
                    )
                    && (self.typed.type_pool.types_compatible(exp_elem, act_elem)
                        || self.is_generic_parameter_type(exp_elem))
                {
                    return Some(expected);
                }
            }
            if matches!(
                exp_peeled_row.kind,
                TypeKind::Data | TypeKind::GenericInstance
            ) && matches!(
                act_peeled_row.kind,
                TypeKind::Data | TypeKind::GenericInstance
            ) && exp_peeled_row.data_first == act_peeled_row.data_first
            {
                let args_compatible = if exp_peeled_row.kind == TypeKind::GenericInstance
                    && act_peeled_row.kind == TypeKind::GenericInstance
                {
                    if exp_peeled_row.data_third != act_peeled_row.data_third {
                        false
                    } else {
                        let exp_arguments = self
                            .typed
                            .type_pool
                            .arguments_slice(exp_peeled_row.data_second, exp_peeled_row.data_third);
                        let act_arguments = self
                            .typed
                            .type_pool
                            .arguments_slice(act_peeled_row.data_second, act_peeled_row.data_third);
                        let owner_sym = exp_peeled_row.data_first;
                        exp_arguments
                            .iter()
                            .zip(act_arguments.iter())
                            .enumerate()
                            .all(|(arg_index, (&e_raw, &a_raw))| {
                                match (TypeId::new(e_raw), TypeId::new(a_raw)) {
                                    (Some(expected_arg), Some(actual_arg)) => {
                                        let is_const_parameter = self
                                            .generic_params
                                            .is_const_param(owner_sym, arg_index as u32);
                                        if is_const_parameter {
                                            return self.const_arguments_compatible(
                                                expected_arg,
                                                actual_arg,
                                            );
                                        }
                                        let const_int_compat = matches!(
                                            (
                                                self.typed.type_pool.kind(expected_arg),
                                                self.typed.type_pool.kind(actual_arg),
                                            ),
                                            (Some(TypeKind::ConstInteger), Some(TypeKind::Int))
                                                | (
                                                    Some(TypeKind::Int),
                                                    Some(TypeKind::ConstInteger)
                                                )
                                        );
                                        expected_arg == actual_arg
                                            || const_int_compat
                                            || self.is_generic_parameter_type(expected_arg)
                                            || self.is_generic_parameter_type(actual_arg)
                                            || self.types_compatible_for_conformance(
                                                expected_arg,
                                                actual_arg,
                                                0,
                                            )
                                    }
                                    (None, _) | (_, None) => false,
                                }
                            })
                    }
                } else {
                    // Sum variant without explicit type args (e.g. `Choice::Empty`) against `Choice<T>`.
                    true
                };
                let ref_access_ok = match (
                    self.typed.type_pool.row(expected),
                    self.typed.type_pool.row(actual),
                ) {
                    (Some(er), Some(ar))
                        if er.kind == TypeKind::Reference && ar.kind == TypeKind::Reference =>
                    {
                        er.data_second == ar.data_second
                            || (er.data_second == REFERENCE_ACCESS_SHARED
                                && ar.data_second == REFERENCE_ACCESS_MUTABLE)
                    }
                    (Some(er), Some(ar)) => {
                        er.kind != TypeKind::Reference && ar.kind != TypeKind::Reference
                    }
                    _ => false,
                };
                if args_compatible && ref_access_ok {
                    return Some(expected);
                }
            }
        }

        if actual == TypeId::UNTYPED_INT && self.is_generic_parameter_type(expected) {
            return Some(expected);
        }

        // `@[mutable] T` -> `@[mutable] Accessor<T>` for `LayoutStorage` field projections
        // passed to `|layout|::read` / `|layout|::write` / `|layout|::swap`.
        if let (Some(er), Some(ar)) = (
            self.typed.type_pool.row(expected),
            self.typed.type_pool.row(actual),
        ) && er.kind == TypeKind::Reference
            && ar.kind == TypeKind::Reference
            && (er.data_second == ar.data_second
                || (er.data_second == REFERENCE_ACCESS_SHARED
                    && ar.data_second == REFERENCE_ACCESS_MUTABLE))
            && let (Some(exp_inner), Some(act_inner)) =
                (TypeId::new(er.data_first), TypeId::new(ar.data_first))
            && let Some(exp_inner_row) = self.typed.type_pool.row(exp_inner)
            && exp_inner_row.kind == TypeKind::GenericInstance
            && exp_inner_row.data_third == 1
            && self.resolved.intrinsic(exp_inner_row.data_first)
                == Some(IntrinsicDeclaration::Accessor)
            && let Some(&arg_raw) = self
                .typed
                .type_pool
                .arguments_slice(exp_inner_row.data_second, 1)
                .first()
            && let Some(accessor_elem) = TypeId::new(arg_raw)
            && self
                .typed
                .type_pool
                .types_compatible(accessor_elem, act_inner)
        {
            return Some(expected);
        }

        // `LayoutStorage<T, L>` initialized directly from a fresh literal of its underlying
        // carrier `T` (e.g. `mutable record: LayoutStorage<Envelope<...>, EnvelopeLayout<...>> = Envelope { .. }`).
        let is_fresh_literal = matches!(
            self.ast.expressions.expression(expression),
            ExpressionNode::StructLiteral(_)
                | ExpressionNode::ArrayLiteral(_)
                | ExpressionNode::Integer(_)
                | ExpressionNode::Float(_)
                | ExpressionNode::Boolean(_)
                | ExpressionNode::String(_)
                | ExpressionNode::ZeroValue(_)
        );
        if is_fresh_literal
            && let Some(exp_row) = self.typed.type_pool.row(expected)
            && exp_row.kind == TypeKind::GenericInstance
            && exp_row.data_third >= 1
            && self.resolved.intrinsic(exp_row.data_first)
                == Some(IntrinsicDeclaration::LayoutStorage)
            && let Some(&carrier_raw) = self
                .typed
                .type_pool
                .arguments_slice(exp_row.data_second, exp_row.data_third)
                .first()
            && let Some(carrier_ty) = TypeId::new(carrier_raw)
            && self.overload_argument_compatible(carrier_ty, actual, 0)
        {
            let const_args_match = if let (Some(cr), Some(ar)) = (
                self.typed.type_pool.row(carrier_ty),
                self.typed.type_pool.row(actual),
            ) && cr.kind == TypeKind::GenericInstance
                && ar.kind == TypeKind::GenericInstance
                && cr.data_first == ar.data_first
                && cr.data_third == ar.data_third
            {
                let owner_sym = cr.data_first;
                let exp_arguments = self
                    .typed
                    .type_pool
                    .arguments_slice(cr.data_second, cr.data_third);
                let act_arguments = self
                    .typed
                    .type_pool
                    .arguments_slice(ar.data_second, ar.data_third);
                exp_arguments.iter().zip(act_arguments).enumerate().all(
                    |(arg_index, (&e_raw, &a_raw))| {
                        let is_const_parameter = self
                            .generic_params
                            .is_const_param(owner_sym, arg_index as u32);
                        if !is_const_parameter {
                            return true;
                        }
                        match (TypeId::new(e_raw), TypeId::new(a_raw)) {
                            (Some(expected_arg), Some(actual_arg)) => {
                                self.const_arguments_compatible(expected_arg, actual_arg)
                            }
                            (None, _) | (_, None) => false,
                        }
                    },
                )
            } else {
                true
            };
            if const_args_match {
                return Some(expected);
            }
        }

        // Machine signature compatibility when arity, parameters, and return types match
        // (including dependent const-indexed generic return types like `Indexed<limit>`).
        if let (Some(exp_row), Some(act_row)) = (
            self.typed.type_pool.row(expected),
            self.typed.type_pool.row(actual),
        ) && exp_row.kind == TypeKind::Machine
            && act_row.kind == TypeKind::Machine
            && exp_row.data_second == act_row.data_second
            && let (Some(exp_ret), Some(act_ret)) = (
                TypeId::new(exp_row.data_third),
                TypeId::new(act_row.data_third),
            )
            && self.overload_argument_compatible(exp_ret, act_ret, 0)
        {
            let exp_parameters = self
                .typed
                .type_pool
                .arguments_slice(exp_row.data_first, exp_row.data_second);
            let act_parameters = self
                .typed
                .type_pool
                .arguments_slice(act_row.data_first, act_row.data_second);
            let params_match = exp_parameters.iter().zip(act_parameters.iter()).all(|(&expected_raw, &actual_raw)| {
                matches!(
                    (TypeId::new(expected_raw), TypeId::new(actual_raw)),
                    (Some(et), Some(at)) if self.callable_access_matches(et, at) && self.overload_argument_compatible(et, at, 0)
                )
            });
            if params_match {
                return Some(expected);
            }
        }

        // Case-level / requires-level type equations (e.g. `requires Kind == u32 || Kind == u64`
        // or `data Owner<T> requires (self in Owner::Var) && T == Concrete`), also through matching references.
        let eq_direct = self.active_type_equations.iter().any(|&(gp, concrete)| {
            (gp == expected && self.overload_argument_compatible(concrete, actual, 0))
                || (gp == actual && self.overload_argument_compatible(expected, concrete, 0))
        });
        let eq_through_ref = if !eq_direct
            && let (Some(er), Some(ar)) = (
                self.typed.type_pool.row(expected),
                self.typed.type_pool.row(actual),
            )
            && er.kind == TypeKind::Reference
            && ar.kind == TypeKind::Reference
            && (er.data_second == ar.data_second
                || (er.data_second == REFERENCE_ACCESS_SHARED
                    && ar.data_second == REFERENCE_ACCESS_MUTABLE))
        {
            self.active_type_equations.iter().any(|&(gp, concrete)| {
                (gp == exp_peeled && self.overload_argument_compatible(concrete, act_peeled, 0))
                    || (gp == act_peeled
                        && self.overload_argument_compatible(exp_peeled, concrete, 0))
            })
        } else {
            false
        };
        if eq_direct || eq_through_ref {
            return Some(expected);
        }

        // Parameterized integer width `u<N>` / `i<N>` against a fixed-width integer of the same signedness.
        if let Some(signed) = self.is_generic_width_integer(expected)
            && let Some(act_row) = self.typed.type_pool.row(actual)
            && ((act_row.kind == TypeKind::Int && act_row.data_first == signed)
                || act_row.kind == TypeKind::UntypedInt)
        {
            return Some(expected);
        }
        if let Some(signed) = self.is_generic_width_integer(actual)
            && let Some(exp_row) = self.typed.type_pool.row(expected)
            && exp_row.kind == TypeKind::Int
            && exp_row.data_first == signed
        {
            return Some(expected);
        }

        if self.trait_application_satisfies(actual, expected) {
            if !self.receiving.machine.is_empty()
                && matches!(destination, Destination::Field { .. })
                && self.is_boundary_slot_expression(expression, actual, 0)
            {
                self.record_diagnostic(
                    TypeRefusalKind::ContractMismatch,
                    self.ast.expressions.source_span(expression),
                    Some(expected),
                    Some(actual),
                    "boundary slot view cannot be materialized in a runtime record; wrap it in an ordinary proxy conformance instead".into(),
                );
                return None;
            }
            return Some(expected);
        }

        if self.refuse_implicit_read(expression, actual, expected) {
            return None;
        }
        let is_different_provider_schema =
            self.typed.type_pool.row(expected).is_some_and(|row| {
                matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance)
                    && self.find_trait_schema(row.data_first).is_some()
            }) && self.typed.type_pool.row(actual).is_some_and(|row| {
                matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance)
                    && self.conformance_owners.contains(&row.data_first)
            });
        let message = if is_different_provider_schema {
            "provider belongs to a different schema than declared (TypeMismatch)".to_owned()
        } else {
            let mut msg = self.refusal_message(
                TypeRefusalKind::TypeMismatch,
                Some(expected),
                Some(actual),
                destination,
                Some(expression),
            );
            self.explain_generic_mismatch(destination, expected, actual, &mut msg);
            msg
        };
        self.record_diagnostic(
            TypeRefusalKind::TypeMismatch,
            self.ast.expressions.source_span(expression),
            Some(expected),
            Some(actual),
            message,
        );
        None
    }

    /// Select the type used to check an unannotated record literal's fields.
    /// A case takes its destination from the enclosing data declaration.
    pub(super) fn record_destination(
        &mut self,
        literal: &syntax_trees::expression::TableStructLiteral,
        constructor: SymbolId,
        variant: Option<(u32, &str)>,
        expected: Option<TypeId>,
    ) -> TypeId {
        let owner = variant.map_or(constructor.raw(), |(owner, _)| owner);
        if let Some(expected) = expected {
            let candidate = self
                .unwrap_layout_storage_value_type(expected)
                .unwrap_or(expected);
            if let Some(row) = self.typed.type_pool.row(candidate)
                && row.data_first == owner
                && (row.kind == TypeKind::GenericInstance
                    || (variant.is_some() && row.kind == TypeKind::Data))
            {
                return candidate;
            }
        }
        let inferred = match variant {
            Some((_, case)) => self.infer_locator_literal(owner, case, literal),
            None => self.symbol_type(constructor),
        };
        inferred.unwrap_or_else(|| self.typed.type_pool.intern_data(owner))
    }

    /// Close the three const indices on the installed external binding types.
    /// An unused byte coordinate has zero width. The selected variant still
    /// undergoes ordinary field typing and the host checks the exact layout.
    pub(super) fn infer_locator_literal(
        &mut self,
        owner: u32,
        case: &str,
        literal: &syntax_trees::expression::TableStructLiteral,
    ) -> Option<TypeId> {
        if !self
            .data_sources
            .get(owner)
            .is_some_and(|source| self.resolved.external_binding_sources.contains(source))
        {
            return None;
        }
        let name = self.data_names.get(owner).copied()?;
        let mut widths = [0; 3];
        let locator = match (name, case) {
            ("ForeignBinding", "Syscall") => None,
            ("ForeignBinding", "DllImport") => {
                let [field] = self.ast.expressions.struct_fields(literal.fields) else {
                    return None;
                };
                let ExpressionNode::StructLiteral(import_handle) =
                    self.ast.expressions.expression(field.value)
                else {
                    return None;
                };
                Some(self.ast.expressions.struct_literal(*import_handle))
            }
            ("DllImport" | "ForeignExport", _) => Some(literal),
            _ => return None,
        };
        if let Some(locator) = locator {
            for field in self.ast.expressions.struct_fields(locator.fields) {
                let index = match (name, field.name.as_str(self.ast)) {
                    ("ForeignExport", "export" | "symbol" | "name") => 0,
                    ("ForeignExport", "version") => 1,
                    ("ForeignExport", "section") => 2,
                    (_, "ordinal") => continue,
                    ("ForeignExport", _) => return None,
                    (_, "library" | "object" | "install_name" | "module") => 0,
                    (_, "export" | "symbol" | "name") => 1,
                    (_, "version") => 2,
                    _ => return None,
                };
                widths[index] = match self.ast.expressions.expression(field.value) {
                    ExpressionNode::String(bytes) => bytes.len() as u64,
                    ExpressionNode::ArrayLiteral(elements) => elements.len() as u64,
                    ExpressionNode::Match(_)
                    | ExpressionNode::Block(_)
                    | ExpressionNode::SavedSubject(_)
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
                    | ExpressionNode::Member(_)
                    | ExpressionNode::Borrow(_)
                    | ExpressionNode::Name { .. }
                    | ExpressionNode::Range(_)
                    | ExpressionNode::RequirementBinding(_)
                    | ExpressionNode::StructLiteral(_)
                    | ExpressionNode::Unary(_)
                    | ExpressionNode::TypeExpression(_)
                    | ExpressionNode::ZeroValue(_) => return None,
                };
            }
        }
        let arguments = widths.map(|width| self.typed.type_pool.intern_const_u64(width).raw());
        Some(
            self.typed
                .type_pool
                .intern_generic_instance(owner, &arguments),
        )
    }

    // A case binding may be a projection of a saved match subject. Preserve
    // the selected declaration before distinct qualifiers share a pooled type.
    pub(super) fn record_binding(
        &mut self,
        expression: ExpressionHandle,
        type_id: TypeId,
        declared: TypeReferenceHandle,
    ) {
        let pool = &self.typed.type_pool;
        if declared.is_valid()
            && (pool.kind(pool.peel_references(type_id)) == Some(TypeKind::GenericInstance)
                || self
                    .binding_domain(self.unwrap_transparent_alias_ref(declared))
                    .is_some())
            && let Some(slot) = self.dense_index.expression_slot(expression)
            && let Some(reference) = self.dense_index.type_reference_slot(declared)
        {
            self.write_binding_reference(slot, reference);
        }
    }
}
