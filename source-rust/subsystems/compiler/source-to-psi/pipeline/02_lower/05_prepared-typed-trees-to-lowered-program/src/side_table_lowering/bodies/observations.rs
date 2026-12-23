// Support for `bodies`: lowers authenticated core observation calls (code/data
// layout queries, byte-sequence predicates, little-endian loads/stores, bit
// operations, and streaming CPU hints) while preserving argument loans.
use super::{
    BodyLowerer, Expression, ExpressionKind, SourceOrigin, StorageShape, ValueType,
    element_value_type_for_record,
};
use crate::lower::places::borrowed_access;
use crate::{Unserved, refuse};
use language_core::ReferenceAccess;
use language_core::sealed_intrinsics::CpuHintPrimitive;
use semantic_vocabulary::{
    IeeeFloatFormat, IntegerSign, IntegerType, ScalarBitOperation, ScalarType,
};
use symbol_resolved_trees::side_table::CoreObservation;
use syntax_trees::expression::{ExpressionHandle, TableCallExpression};
use terminal_check_tables::{Checked, Construct, Refusal};
use terminal_psi::ArrayExtent;

fn lower_builtin_layout_operand(
    machine_id: semantic_vocabulary::MachineId,
    spelling: &str,
) -> Checked<Option<Option<ValueType>>> {
    match spelling {
        "unit" | "Unit" => Ok(Some(None)),
        "bool" => Ok(Some(Some(ValueType::plain(ScalarType::Boolean)))),
        "char" => Ok(Some(Some(ValueType::plain(ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 32).expect("u32"),
        ))))),
        "f32" => Ok(Some(Some(ValueType::plain(ScalarType::IeeeFloat(
            IeeeFloatFormat::Binary32,
        ))))),
        "f64" => Ok(Some(Some(ValueType::plain(ScalarType::IeeeFloat(
            IeeeFloatFormat::Binary64,
        ))))),
        "address" => Ok(Some(Some(ValueType::plain(ScalarType::Integer(
            IntegerType::address(64).expect("64-bit address type"),
        ))))),
        "usize" => Ok(Some(Some(ValueType::plain(ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 64).expect("usize"),
        ))))),
        "isize" => Ok(Some(Some(ValueType::plain(ScalarType::Integer(
            IntegerType::new(IntegerSign::Signed, 64).expect("isize"),
        ))))),
        other => {
            let Some(fixed) = numerics::integer_carrier::FixedInteger::from_decimal_spelling(other)
            else {
                return Ok(None);
            };
            let sign = if fixed.is_signed() {
                IntegerSign::Signed
            } else {
                IntegerSign::Unsigned
            };
            let width = u16::try_from(fixed.width())
                .ok()
                .and_then(|bits| IntegerType::new(sign, bits).ok())
                .ok_or_else(|| {
                    refuse(
                        machine_id,
                        Construct::Machine,
                        Unserved::Type("unsupported integer width in layout query"),
                    )
                })?;
            Ok(Some(Some(ValueType::plain(ScalarType::Integer(width)))))
        }
    }
}

impl BodyLowerer<'_, '_> {
    /// Lowers `code_layout::<SelectedMachine<Args>>()` into `ExpressionKind::NativeCodeLayout`.
    pub(super) fn try_lower_native_code_layout_query(
        &mut self,
        handle: ExpressionHandle,
        call: &TableCallExpression,
        result_type: Option<ValueType>,
        expected: Option<ValueType>,
        source: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        use prepared_source::side_table::PreparedCallTarget;
        use symbol_resolved_trees::side_table::IntrinsicDeclaration;
        use syntax_trees::expression::ExpressionNode;

        let target_symbol = self
            .context
            .effective_expression_symbol(self.active_spec, handle)
            .or_else(|| {
                call.callee
                    .is_valid()
                    .then(|| {
                        self.context
                            .effective_expression_symbol(self.active_spec, call.callee)
                    })
                    .flatten()
            });
        if target_symbol.and_then(|sym| self.context.resolved.intrinsic(sym.raw()))
            != Some(IntrinsicDeclaration::CodeLayout)
        {
            return Ok(None);
        }
        let syntax = self.context.syntax;
        if !syntax
            .expressions
            .expression_handles(call.arguments)
            .is_empty()
            || !call.evidence_arguments.is_empty()
            || call.receiver.is_valid()
        {
            return Err(crate::reject(
                self.machine_id,
                source,
                "`code_layout` requires no value, receiver, or evidence arguments",
            ));
        }
        let machine = self
            .context
            .dense_index
            .expression_slot(handle)
            .and_then(|slot| {
                let spec_id = self.active_spec?;
                let local_index = self.context.prepared.local_expression_index(spec_id, slot)?;
                match self.context.prepared.closed_call_target(spec_id, local_index)? {
                    PreparedCallTarget::Machine { spec_id: target } => {
                        self.context.machine_for_spec(target)
                    }
                    _ => None,
                }
            })
            .or_else(|| {
                let args = if !call.machine_arguments.is_empty() {
                    &call.machine_arguments[..]
                } else if call.callee.is_valid()
                    && let ExpressionNode::Name {
                        application: Some(application),
                        ..
                    } = syntax.expressions.expression(call.callee)
                {
                    &application.arguments[..]
                } else {
                    &[]
                };
                let [operand] = args else {
                    return None;
                };
                let symbol = self
                    .context
                    .resolved
                    .static_argument_symbol(self.context.dense_index, operand)?;
                self.context.machine_for_symbol(symbol.raw())
            })
            .ok_or_else(|| {
                crate::reject(
                    self.machine_id,
                    source,
                    "`code_layout` requires one exact executable machine application; data and proof-only declarations have no native realization",
                )
            })?;
        let resolved_result = match result_type {
            Some(ValueType::Record(record, qualification, regions)) => {
                let regions = if let Some(ValueType::Record(expected_record, _, expected_regions)) =
                    expected
                    && expected_record == record
                    && expected_regions != crate::body::Regions::NONE
                {
                    expected_regions
                } else {
                    regions
                };
                Some(ValueType::Record(record, qualification, regions))
            }
            other => other,
        };
        Ok(Some(Expression {
            call_context: None,
            kind: ExpressionKind::NativeCodeLayout { machine },
            result: resolved_result,
            source,
        }))
    }

    /// Lowers zero-argument `size_of::<T>()` and `align_of::<T>()` calls that
    /// were deferred past Stage 04 into `ScalarApplication::LayoutObservation`.
    pub(super) fn try_lower_data_layout_query(
        &mut self,
        handle: ExpressionHandle,
        call: &TableCallExpression,
        source: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        use language_core::data_layout_queries::DataLayoutQueryKind;
        use symbol_resolved_trees::side_table::CallRouteKind;
        use syntax_trees::expression::ExpressionNode;
        use terminal_psi::LayoutMeasurement;

        let Some(CallRouteKind::DataLayout(query)) = self
            .context
            .resolved
            .call_route_for_expression(self.context.dense_index, handle)
            .map(|route| route.kind)
        else {
            return Ok(None);
        };
        if !self
            .context
            .syntax
            .expressions
            .expression_handles(call.arguments)
            .is_empty()
        {
            return Ok(None);
        }
        let acknowledgement = call.operational_acknowledgement;
        if acknowledgement.suspend_modality.is_guaranteed()
            || acknowledgement.block_modality.is_guaranteed()
        {
            return Err(refuse(
                self.machine_id,
                Construct::Machine,
                Unserved::Expression("layout queries never suspend or block"),
            ));
        }
        if call.receiver.is_valid()
            || !call.lifetime_arguments.is_empty()
            || !call.evidence_arguments.is_empty()
        {
            return Err(refuse(
                self.machine_id,
                Construct::Machine,
                Unserved::Call("invalid layout query call form"),
            ));
        }
        let syntax = self.context.syntax;
        let args = if call.callee.is_valid()
            && let ExpressionNode::Name {
                application: Some(application),
                ..
            } = syntax.expressions.expression(call.callee)
        {
            if application.member.is_valid()
                || !application.lifetime_arguments.is_empty()
                || !call.machine_arguments.is_empty()
            {
                return Err(refuse(
                    self.machine_id,
                    Construct::Machine,
                    Unserved::Call("invalid layout query type argument"),
                ));
            }
            &application.arguments[..]
        } else {
            &call.machine_arguments[..]
        };
        let [operand] = args else {
            return Err(refuse(
                self.machine_id,
                Construct::Machine,
                Unserved::Call("layout query expects exactly one type argument"),
            ));
        };
        let measurement = match query {
            DataLayoutQueryKind::Size => LayoutMeasurement::Size,
            DataLayoutQueryKind::Alignment => LayoutMeasurement::Alignment,
        };
        let u64_type = self.unsigned_type(64)?;
        if !self.open_generic_layout_slots.is_empty() && operand.application.is_none() {
            let operand_sym = if operand.type_reference.is_valid() {
                self.context
                    .resolved
                    .type_symbol(self.context.dense_index, operand.type_reference)
            } else {
                self.context
                    .resolved
                    .static_argument_symbol(self.context.dense_index, operand)
            };
            if let Some(sym) = operand_sym
                && let Some(&(_, _, slot)) = self
                    .open_generic_layout_slots
                    .iter()
                    .find(|&&(param_sym, kind, _)| param_sym == sym && kind == measurement)
            {
                return Ok(Some(Expression {
                    call_context: None,
                    kind: ExpressionKind::Slot(slot),
                    result: Some(u64_type),
                    source,
                }));
            }
        }
        let spec_type_args: Vec<u32> = self
            .active_spec
            .map(|spec_id| {
                self.context
                    .prepared
                    .specialization_type_args(spec_id)
                    .to_vec()
            })
            .unwrap_or_default();
        let lowered_value_type = if operand.type_reference.is_valid() {
            let type_id = self
                .context
                .type_reference_type(operand.type_reference)
                .ok_or_else(|| {
                    refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Type("layout query type operand missing TypeId"),
                    )
                })?;
            let lowered = self.context.lower_type_for_reference(
                self.machine_id,
                operand.type_reference,
                type_id,
                &spec_type_args,
            )?;
            if let Some(value) = lowered {
                let concrete_type =
                    crate::side_table_lowering::declarations::substitute_generic_param_type(
                        self.context,
                        type_id,
                        &spec_type_args,
                    );
                Some(self.context.stored_field_type(
                    self.machine_id,
                    operand.type_reference,
                    concrete_type,
                    value,
                )?)
            } else {
                None
            }
        } else if let Some(carrier) = self
            .context
            .dense_index
            .expression_slot(handle)
            .and_then(|slot| self.context.typed.applied_call_argument(slot, 0))
            .and_then(|ty| self.context.boolean_scalar(ty))
        {
            Some(ValueType::plain(carrier))
        } else if !operand.path.is_empty() && operand.application.is_none() {
            let last_ident = operand.path.last().expect("non-empty path");
            // A transparent alias is a declaration, not a data symbol. Use
            // the selected type declaration even for a file-qualified name.
            if let Some(symbol) = self
                .context
                .resolved
                .static_argument_symbol(self.context.dense_index, operand)
            {
                let active_tparams = self.context.active_type_parameters.or_else(|| {
                    let plan = self.context.machine_plan(self.machine_id)?;
                    Some(self.context.effective_machine_type_parameters(
                        Some(plan.source),
                        self.context.machine_decl(plan.source)?,
                    ))
                });
                if let Some(span) = active_tparams
                    && let Some(tp_index) =
                        syntax
                            .items
                            .type_parameters(span)
                            .iter()
                            .position(|parameter| {
                                matches!(
                                    parameter.kind,
                                    syntax_trees::declarations::TypeParameterKind::Type
                                ) && self
                                    .context
                                    .resolved
                                    .parameter_symbol(parameter.name.source_span())
                                    == Some(symbol)
                            })
                    && let Some(&raw_arg) = spec_type_args.get(tp_index)
                    && let Some(arg_type) = typed_trees::side_table::TypeId::new(raw_arg)
                {
                    let arg_ref = self
                        .context
                        .active_spec_type_arg_refs
                        .get(tp_index)
                        .copied()
                        .filter(|handle| handle.is_valid());
                    let lowered = if let Some(handle) = arg_ref {
                        self.context.lower_type_for_reference(
                            self.machine_id,
                            handle,
                            arg_type,
                            &[],
                        )?
                    } else {
                        self.context.lower_type(self.machine_id, arg_type, &[])?
                    };
                    if let Some(value) = lowered {
                        if let Some(handle) = arg_ref {
                            Some(self.context.stored_field_type(
                                self.machine_id,
                                handle,
                                arg_type,
                                value,
                            )?)
                        } else if let Some(access) = self.context.reference_access(arg_type) {
                            let descriptor = self.context.intern_reference_record(
                                self.machine_id,
                                value,
                                crate::lower::places::borrowed_access(access),
                            )?;
                            Some(ValueType::record(descriptor))
                        } else {
                            Some(value)
                        }
                    } else {
                        None
                    }
                } else if self
                    .context
                    .item_for_symbol(symbol.raw())
                    .is_some_and(|item| {
                        matches!(
                            syntax.items.item(item),
                            syntax_trees::item::Item::Data(_)
                                | syntax_trees::item::Item::TypeAlias(_)
                        )
                    })
                {
                    self.context
                        .lower_named_type_symbol(self.machine_id, symbol.raw(), None)?
                } else if operand.path.len() == 1
                    && let Some(builtin) = lower_builtin_layout_operand(
                        self.machine_id,
                        last_ident.as_str(self.context.syntax),
                    )?
                {
                    builtin
                } else {
                    return Err(refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Type("layout query requires a type declaration"),
                    ));
                }
            } else if operand.path.len() == 1 {
                let spelling = last_ident.as_str(self.context.syntax);
                lower_builtin_layout_operand(self.machine_id, spelling)?.ok_or_else(|| {
                    refuse(
                        self.machine_id,
                        Construct::Machine,
                        Unserved::Type("unresolved layout query type operand"),
                    )
                })?
            } else {
                return Err(refuse(
                    self.machine_id,
                    Construct::Machine,
                    Unserved::Type("unresolved qualified layout query type operand"),
                ));
            }
        } else if let Some(type_id) = self
            .context
            .dense_index
            .expression_slot(call.callee)
            .and_then(|slot| self.context.typed.expression_type(slot))
        {
            let lowered = self
                .context
                .lower_type(self.machine_id, type_id, &spec_type_args)?;
            if let Some(value) = lowered {
                let concrete_type =
                    crate::side_table_lowering::declarations::substitute_generic_param_type(
                        self.context,
                        type_id,
                        &spec_type_args,
                    );
                if let Some(access) = self.context.reference_access(concrete_type) {
                    let descriptor = self.context.intern_reference_record(
                        self.machine_id,
                        value,
                        crate::lower::places::borrowed_access(access),
                    )?;
                    Some(ValueType::record(descriptor))
                } else {
                    Some(value)
                }
            } else {
                None
            }
        } else {
            return Err(refuse(
                self.machine_id,
                Construct::Machine,
                Unserved::Type("unsupported applied layout query type operand"),
            ));
        };
        let Some(value_type) = lowered_value_type else {
            let unit_bytes = match measurement {
                LayoutMeasurement::Size => 0u128,
                LayoutMeasurement::Alignment => 1u128,
            };
            return Ok(Some(Expression {
                call_context: None,
                kind: crate::body::ExpressionKind::Integer(
                    semantic_vocabulary::IntegerValue::Unsigned(unit_bytes),
                ),
                result: Some(u64_type),
                source,
            }));
        };
        let subject = match value_type {
            ValueType::Record(record_id, _, _) => record_id,
            ValueType::Scalar(scalar_type, _) => self
                .context
                .intern_scalar_element_record(scalar_type, crate::body::Qualification::NONE),
            ValueType::Rigid(_) => {
                return Err(refuse(
                    self.machine_id,
                    Construct::Machine,
                    Unserved::Call("layout query requires a concrete type"),
                ));
            }
        };
        if let Some(bytes) = self.context.closed_layout_query_bytes(subject, measurement) {
            return Ok(Some(Expression {
                call_context: None,
                kind: crate::body::ExpressionKind::Integer(
                    semantic_vocabulary::IntegerValue::Unsigned(u128::from(bytes)),
                ),
                result: Some(u64_type),
                source,
            }));
        }
        let application =
            self.context
                .intern_layout_observation(self.machine_id, subject, measurement)?;
        Ok(Some(Expression {
            call_context: None,
            kind: ExpressionKind::ScalarApplication { application },
            result: Some(u64_type),
            source,
        }))
    }

    pub(super) fn lower_core_observation(
        &mut self,
        operation: CoreObservation,
        call: &TableCallExpression,
        source: SourceOrigin,
    ) -> Checked<Expression> {
        let arguments = self
            .context
            .syntax
            .expressions
            .expression_handles(call.arguments);
        let (kind, result) = match (operation, arguments) {
            (CoreObservation::Bytes(predicate), &[view]) => (
                ExpressionKind::ByteSequencePredicate {
                    base: self.byte_argument(view, ReferenceAccess::Shared)?,
                    predicate,
                },
                Some(ValueType::plain(ScalarType::Boolean)),
            ),
            (CoreObservation::LoadLittleEndian(bits), &[view, offset]) => (
                ExpressionKind::ByteWordLoad {
                    base: self.byte_argument(view, ReferenceAccess::Shared)?,
                    index: self.unsigned_argument(offset, 64)?,
                    bits,
                },
                Some(self.unsigned_type(bits)?),
            ),
            (CoreObservation::StoreLittleEndian(bits), &[view, offset, value]) => (
                ExpressionKind::ByteWordStore {
                    base: self.byte_argument(view, ReferenceAccess::Mutable)?,
                    index: self.unsigned_argument(offset, 64)?,
                    value: self.unsigned_argument(value, bits)?,
                    bits,
                },
                None,
            ),
            (operation, &[destination, value]) => {
                let (primitive, element, length) = match operation {
                    CoreObservation::StoreStreamU8x16 => (
                        CpuHintPrimitive::StoreStreamU8x16,
                        self.unsigned_type(8)?,
                        16,
                    ),
                    CoreObservation::StoreStreamF32x8 => (
                        CpuHintPrimitive::StoreStreamF32x8,
                        ValueType::plain(ScalarType::IeeeFloat(IeeeFloatFormat::Binary32)),
                        8,
                    ),
                    _ => return Err(self.invalid_core_argument()),
                };
                let operands = vec![
                    self.array_loan(destination, ReferenceAccess::Mutable, element, length)?,
                    self.array_loan(value, ReferenceAccess::Shared, element, length)?,
                ];
                (
                    ExpressionKind::CpuHint {
                        primitive,
                        operands,
                    },
                    None,
                )
            }
            (CoreObservation::PrefetchReadT0, &[operand]) => (
                ExpressionKind::CpuHint {
                    primitive: CpuHintPrimitive::PrefetchReadT0,
                    operands: vec![*self.byte_argument(operand, ReferenceAccess::Shared)?],
                },
                None,
            ),
            (CoreObservation::PrefetchReadNta, &[operand]) => (
                ExpressionKind::CpuHint {
                    primitive: CpuHintPrimitive::PrefetchReadNta,
                    operands: vec![*self.byte_argument(operand, ReferenceAccess::Shared)?],
                },
                None,
            ),
            (CoreObservation::CpuPause, &[]) => (
                ExpressionKind::CpuHint {
                    primitive: CpuHintPrimitive::CpuPause,
                    operands: Vec::new(),
                },
                None,
            ),
            (operation, &[argument]) => {
                let (operation, bits) = match operation {
                    CoreObservation::TrailingZeros(bits) => {
                        (ScalarBitOperation::TrailingZeros, bits)
                    }
                    CoreObservation::LeadingZeros(bits) => (ScalarBitOperation::LeadingZeros, bits),
                    CoreObservation::SwapBytes(bits) => (ScalarBitOperation::SwapBytes, bits),
                    CoreObservation::CountOnes(bits) => (ScalarBitOperation::CountOnes, bits),
                    _ => return Err(self.invalid_core_argument()),
                };
                (
                    ExpressionKind::IntegerBitOp {
                        operation,
                        operand: self.unsigned_argument(argument, bits)?,
                    },
                    Some(self.unsigned_type(bits)?),
                )
            }
            _ => return Err(self.invalid_core_argument()),
        };
        Ok(Expression {
            call_context: None,
            kind,
            result,
            source,
        })
    }

    /// An explicit loan already names the array place. A stored reference must
    /// be followed before the replacement, so the write reaches its backing.
    fn array_loan(
        &mut self,
        handle: ExpressionHandle,
        expected: ReferenceAccess,
        expected_element: ValueType,
        expected_length: u64,
    ) -> Checked<Expression> {
        let operand = self.lower_expression(handle)?;
        let shape = |record| self.context.records.get(record).map(|record| &record.shape);
        let source = operand.source;
        let (place, home, window) = match operand.kind {
            ExpressionKind::Borrow {
                access,
                place,
                home,
                window,
            } if access == expected => (place, home, window),
            ExpressionKind::Borrow { .. } => return Err(self.invalid_core_argument()),
            _ => {
                let Some(ValueType::Record(record, ..)) = operand.result else {
                    return Err(self.invalid_core_argument());
                };
                let place = match (&operand.kind, shape(record)) {
                    (_, Some(StorageShape::Reference { referent, access }))
                        if *access == borrowed_access(expected) =>
                    {
                        Expression {
                            source,
                            call_context: None,
                            result: Some(ValueType::record(*referent)),
                            kind: ExpressionKind::Referent(Box::new(operand)),
                        }
                    }
                    (ExpressionKind::Slot(slot), Some(StorageShape::FixedArray { .. }))
                        if self.scope.borrowed_access(*slot) == Some(expected) =>
                    {
                        operand
                    }
                    _ => return Err(self.invalid_core_argument()),
                };
                (Box::new(place), None, None)
            }
        };
        let Some(ValueType::Record(record, ..)) = place.result else {
            return Err(self.invalid_core_argument());
        };
        let Some(StorageShape::FixedArray {
            element,
            qualification,
            length: ArrayExtent::Literal(length),
        }) = shape(record)
        else {
            return Err(self.invalid_core_argument());
        };
        if *length != expected_length
            || element_value_type_for_record(self.context, *element, *qualification)
                != Some(expected_element)
        {
            return Err(self.invalid_core_argument());
        }
        Ok(Expression {
            source,
            result: place.result,
            call_context: None,
            kind: ExpressionKind::Borrow {
                place,
                access: expected,
                home,
                window,
            },
        })
    }

    fn byte_argument(
        &mut self,
        handle: ExpressionHandle,
        expected: ReferenceAccess,
    ) -> Checked<Box<Expression>> {
        let operand = self.lower_expression(handle)?;
        match &operand.kind {
            ExpressionKind::Borrow { access, .. } if *access == expected => Ok(Box::new(operand)),
            ExpressionKind::Borrow { .. } => Err(self.invalid_core_argument()),
            _ => Ok(Box::new(Expression {
                source: operand.source,
                result: operand.result,
                call_context: None,
                kind: ExpressionKind::Borrow {
                    place: Box::new(operand),
                    access: expected,
                    home: None,
                    window: None,
                },
            })),
        }
    }

    fn unsigned_type(&self, bits: u16) -> Checked<ValueType> {
        let integer = IntegerType::new(IntegerSign::Unsigned, bits)
            .map_err(|_| self.invalid_core_argument())?;
        Ok(ValueType::plain(ScalarType::Integer(integer)))
    }

    fn unsigned_argument(
        &mut self,
        handle: ExpressionHandle,
        bits: u16,
    ) -> Checked<Box<Expression>> {
        let expected = self.unsigned_type(bits)?;
        let mut operand = self.lower_expression(handle)?;
        if operand.result != Some(expected) {
            self.coerce_literal_expression(handle, &mut operand, expected);
        }
        if operand.result.and_then(ValueType::scalar) != expected.scalar() {
            return Err(self.invalid_core_argument());
        }
        Ok(Box::new(operand))
    }

    fn invalid_core_argument(&self) -> Refusal {
        refuse(
            self.machine_id,
            Construct::Machine,
            Unserved::Call("core observation argument differs from its declaration"),
        )
    }
}
