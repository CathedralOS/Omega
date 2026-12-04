use super::*;

impl<'t> Program<'t> {
    pub(in crate::read) fn call(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        target: SymbolHandle,
        arguments: &[ExpressionHandle],
        source: SourceOrigin,
        expected: Option<crate::body::ValueType>,
    ) -> Checked<Expression> {
        self.call_from(id, slots, target, arguments, source, expected, None)
    }

    pub(in crate::read) fn call_selected(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        target: SymbolHandle,
        arguments: &[ExpressionHandle],
        source: SourceOrigin,
        expected: Option<crate::body::ValueType>,
        selection: Option<StaticMachineTarget>,
    ) -> Checked<Expression> {
        self.call_selected_in_slot(
            id, slots, None, target, arguments, source, expected, selection,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub(in crate::read) fn call_selected_in_slot(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        slot: Option<SymbolHandle>,
        target: SymbolHandle,
        arguments: &[ExpressionHandle],
        source: SourceOrigin,
        expected: Option<crate::body::ValueType>,
        selection: Option<StaticMachineTarget>,
    ) -> Checked<Expression> {
        self.call_from_in_slot(
            id, slots, slot, target, arguments, source, expected, selection,
        )
    }

    pub(super) fn check_lent_actuals(
        &self,
        id: MachineId,
        slots: &[Slot],
        read: &[Expression],
    ) -> Checked<()> {
        lent_storage_is_untouched(
            id,
            read,
            &self.captures,
            |place| place.result.is_some_and(|held| self.is_borrowed_view(held)),
            |slot| {
                slots
                    .get(slot)
                    .is_some_and(|held| held.borrowed == Some(ReferenceAccess::Shared))
            },
            |record, field| match record {
                ValueType::Record(row, _, _) => match &self.data_type(id, row).ok()?.shape {
                    crate::StorageShape::Record(fields) => fields.get(field).map(|field| field.id),
                    _ => None,
                },
                _ => None,
            },
        )
    }

    pub(super) fn packed_integer(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        target: SymbolHandle,
        primitive: language_core::sealed_intrinsics::PackedIntegerPrimitive,
        immediates: &[semantic_vocabulary::ScalarTerm],
        arguments: &[ExpressionHandle],
        source: SourceOrigin,
    ) -> Checked<Expression> {
        use language_core::sealed_intrinsics::PackedIntegerPrimitive;
        use semantic_vocabulary::{
            IntegerValue, PackedIntegerBinaryOperation, PackedIntegerUnaryOperation, ScalarTerm,
        };
        let (checked_primitive, signature) =
            self.packed_integer_signature(id, target, immediates)?;
        if checked_primitive != primitive || arguments.len() != primitive.inputs() {
            return Err(refuse_at(
                id,
                Unserved::Typing("packed operation argument count"),
            ));
        }
        let mut indices = Vec::with_capacity(immediates.len());
        for term in immediates {
            let ScalarTerm::Integer {
                value: IntegerValue::Unsigned(value),
                ..
            } = term
            else {
                return Err(refuse_at(
                    id,
                    Unserved::Call("packed immediate must be a concrete constant below 16"),
                ));
            };
            let index = u8::try_from(*value)
                .ok()
                .filter(|&index| {
                    let max_imm = if matches!(
                        primitive,
                        PackedIntegerPrimitive::ShiftRightI32x4
                            | PackedIntegerPrimitive::RoundingShiftRightI32x4
                            | PackedIntegerPrimitive::ShiftLeftU32x4
                            | PackedIntegerPrimitive::ShiftRightLogicalU32x4
                    ) {
                        32
                    } else {
                        16
                    };
                    index < max_imm
                })
                .ok_or_else(|| {
                    crate::reject(id, source, "packed operation immediate out of range")
                })?;
            indices.push(index);
        }
        let operation = match primitive {
            PackedIntegerPrimitive::WrappingAddI16x8 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::WrappingAddI16x8,
                )
            }
            PackedIntegerPrimitive::WrappingSubI16x8 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::WrappingSubI16x8,
                )
            }
            PackedIntegerPrimitive::UnpackLowWords
            | PackedIntegerPrimitive::UnpackHighWords
            | PackedIntegerPrimitive::UnpackLowDoublewords
            | PackedIntegerPrimitive::UnpackHighDoublewords
            | PackedIntegerPrimitive::UnpackLowQuadwords
            | PackedIntegerPrimitive::UnpackHighQuadwords => {
                let lanes = primitive.interleaved_lanes().ok_or_else(|| {
                    refuse_at(
                        id,
                        Unserved::Call("packed interleave has no lane selection"),
                    )
                })?;
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::ShuffleI16x8 { lanes },
                )
            }
            PackedIntegerPrimitive::ShiftRightI16x8 => {
                let [count] = indices.as_slice() else {
                    return Err(refuse_at(
                        id,
                        Unserved::Call("packed shift requires 1 shift count"),
                    ));
                };
                crate::body::PackedIntegerOperation::Unary(
                    PackedIntegerUnaryOperation::ShiftRightArithmeticI16x8 { count: *count },
                )
            }
            PackedIntegerPrimitive::WidenU8x8ToI16x8 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::WidenU8x8ToI16x8,
            ),
            PackedIntegerPrimitive::NarrowI16x8ToU8x8Saturating => {
                crate::body::PackedIntegerOperation::Unary(
                    PackedIntegerUnaryOperation::NarrowI16x8ToU8x8Saturating,
                )
            }
            PackedIntegerPrimitive::WidenU8x4ToI16x8 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::WidenU8x4ToI16x8,
            ),
            PackedIntegerPrimitive::NarrowI16x8ToU8x4Saturating => {
                crate::body::PackedIntegerOperation::Unary(
                    PackedIntegerUnaryOperation::NarrowI16x8ToU8x4Saturating,
                )
            }
            PackedIntegerPrimitive::LoadI16x4ZeroExtend => {
                crate::body::PackedIntegerOperation::Unary(
                    PackedIntegerUnaryOperation::LoadI16x4ZeroExtend,
                )
            }
            PackedIntegerPrimitive::WrappingAddU8x16 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::WrappingAddU8x16,
                )
            }
            PackedIntegerPrimitive::MinI16x8 => {
                crate::body::PackedIntegerOperation::Binary(PackedIntegerBinaryOperation::MinI16x8)
            }
            PackedIntegerPrimitive::CmpGtI16x8 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::CmpGtI16x8,
            ),
            PackedIntegerPrimitive::BitAndI16x8 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::BitAndI16x8,
            ),
            PackedIntegerPrimitive::BitAndNotI16x8 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::BitAndNotI16x8,
            ),
            PackedIntegerPrimitive::AbsDiffI16x8 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::AbsDiffI16x8,
            ),
            PackedIntegerPrimitive::WrappingMulI16x8 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::WrappingMulI16x8,
                )
            }
            PackedIntegerPrimitive::ShuffleBytesU8x16 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::ShuffleBytesU8x16,
                )
            }
            PackedIntegerPrimitive::BitOrU8x16 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::BitOrU8x16,
            ),
            PackedIntegerPrimitive::WrappingAddI32x4 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::WrappingAddI32x4,
                )
            }
            PackedIntegerPrimitive::WrappingMulI32x4 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::WrappingMulI32x4,
                )
            }
            PackedIntegerPrimitive::ShiftRightI32x4 => {
                let [count] = indices.as_slice() else {
                    return Err(refuse_at(
                        id,
                        Unserved::Call("packed shift requires 1 shift count"),
                    ));
                };
                crate::body::PackedIntegerOperation::Unary(
                    PackedIntegerUnaryOperation::ShiftRightArithmeticI32x4 { count: *count },
                )
            }
            PackedIntegerPrimitive::WidenI16x4ToI32x4 => {
                crate::body::PackedIntegerOperation::Unary(
                    PackedIntegerUnaryOperation::WidenI16x4ToI32x4,
                )
            }
            PackedIntegerPrimitive::NarrowI32x4ToI16x4Saturating => {
                crate::body::PackedIntegerOperation::Unary(
                    PackedIntegerUnaryOperation::NarrowI32x4ToI16x4Saturating,
                )
            }
            PackedIntegerPrimitive::WrappingSubI32x4 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::WrappingSubI32x4,
                )
            }
            PackedIntegerPrimitive::PackI32x4PairToI16x8Saturating => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::PackI32x4PairToI16x8Saturating,
                )
            }
            PackedIntegerPrimitive::Deinterleave3U8x16 => {
                crate::body::PackedIntegerOperation::Unary(
                    PackedIntegerUnaryOperation::Deinterleave3U8x16,
                )
            }
            PackedIntegerPrimitive::Interleave3U8x16 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::Interleave3U8x16,
            ),
            PackedIntegerPrimitive::Deinterleave4U8x16 => {
                crate::body::PackedIntegerOperation::Unary(
                    PackedIntegerUnaryOperation::Deinterleave4U8x16,
                )
            }
            PackedIntegerPrimitive::Interleave4U8x16 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::Interleave4U8x16,
            ),
            PackedIntegerPrimitive::Interleave4U8x8 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::Interleave4U8x8,
            ),
            PackedIntegerPrimitive::ConcatU8x8 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::ConcatU8x8,
            ),
            PackedIntegerPrimitive::NarrowPairI16x8ToU8x16Saturating => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::NarrowPairI16x8ToU8x16Saturating,
                )
            }
            PackedIntegerPrimitive::WidenDupU8x4ToI16x8 => {
                crate::body::PackedIntegerOperation::Unary(
                    PackedIntegerUnaryOperation::WidenDupU8x4ToI16x8,
                )
            }
            PackedIntegerPrimitive::RoundingShiftRightI32x4 => {
                let [count] = indices.as_slice() else {
                    return Err(refuse_at(
                        id,
                        Unserved::Call("packed rounding shift requires 1 shift count"),
                    ));
                };
                crate::body::PackedIntegerOperation::Unary(
                    PackedIntegerUnaryOperation::RoundingShiftRightArithmeticI32x4 {
                        count: *count,
                    },
                )
            }
            PackedIntegerPrimitive::WidenLowI16x8ToI32x4 => {
                crate::body::PackedIntegerOperation::Unary(
                    PackedIntegerUnaryOperation::WidenLowI16x8ToI32x4,
                )
            }
            PackedIntegerPrimitive::WidenHighI16x8ToI32x4 => {
                crate::body::PackedIntegerOperation::Unary(
                    PackedIntegerUnaryOperation::WidenHighI16x8ToI32x4,
                )
            }
            PackedIntegerPrimitive::AbsI16x8 => {
                crate::body::PackedIntegerOperation::Unary(PackedIntegerUnaryOperation::AbsI16x8)
            }
            PackedIntegerPrimitive::WrappingAddU32x4 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::WrappingAddU32x4,
                )
            }
            PackedIntegerPrimitive::UdotU8x16ToU32x4 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::UdotU8x16ToU32x4,
                )
            }
            PackedIntegerPrimitive::BitXorU64x2 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::BitXorU64x2,
            ),
            PackedIntegerPrimitive::ClmulStepU64x2 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::ClmulStepU64x2,
            ),
            PackedIntegerPrimitive::AddF32x4 => crate::body::PackedIntegerOperation::FloatBinary(
                semantic_vocabulary::PackedFloatBinaryOperation::AddF32x4,
            ),
            PackedIntegerPrimitive::SubF32x4 => crate::body::PackedIntegerOperation::FloatBinary(
                semantic_vocabulary::PackedFloatBinaryOperation::SubF32x4,
            ),
            PackedIntegerPrimitive::MulF32x4 => crate::body::PackedIntegerOperation::FloatBinary(
                semantic_vocabulary::PackedFloatBinaryOperation::MulF32x4,
            ),
            PackedIntegerPrimitive::FmaF32x4 => crate::body::PackedIntegerOperation::FloatTernary(
                semantic_vocabulary::PackedFloatTernaryOperation::FmaF32x4,
            ),
            PackedIntegerPrimitive::CmpEqU8x16 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::CmpEqU8x16,
            ),
            PackedIntegerPrimitive::CmpGtI8x16 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::CmpGtI8x16,
            ),
            PackedIntegerPrimitive::BitAndU8x16 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::BitAndU8x16,
            ),
            PackedIntegerPrimitive::MovemaskU8x16 => crate::body::PackedIntegerOperation::Unary(
                PackedIntegerUnaryOperation::MovemaskU8x16,
            ),
            PackedIntegerPrimitive::LoadLeU32x4 => {
                crate::body::PackedIntegerOperation::Unary(PackedIntegerUnaryOperation::LoadLeU32x4)
            }
            PackedIntegerPrimitive::UnpackLowDoublewordsU32x4 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::UnpackLowDoublewordsU32x4,
                )
            }
            PackedIntegerPrimitive::UnpackHighDoublewordsU32x4 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::UnpackHighDoublewordsU32x4,
                )
            }
            PackedIntegerPrimitive::UnpackLowQuadwordsU32x4 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::UnpackLowQuadwordsU32x4,
                )
            }
            PackedIntegerPrimitive::UnpackHighQuadwordsU32x4 => {
                crate::body::PackedIntegerOperation::Binary(
                    PackedIntegerBinaryOperation::UnpackHighQuadwordsU32x4,
                )
            }
            PackedIntegerPrimitive::ShiftLeftU32x4 => {
                let [count] = indices.as_slice() else {
                    return Err(refuse_at(
                        id,
                        Unserved::Call("packed shift requires 1 shift count"),
                    ));
                };
                crate::body::PackedIntegerOperation::Unary(
                    PackedIntegerUnaryOperation::ShiftLeftU32x4 { count: *count },
                )
            }
            PackedIntegerPrimitive::ShiftRightLogicalU32x4 => {
                let [count] = indices.as_slice() else {
                    return Err(refuse_at(
                        id,
                        Unserved::Call("packed shift requires 1 shift count"),
                    ));
                };
                crate::body::PackedIntegerOperation::Unary(
                    PackedIntegerUnaryOperation::ShiftRightLogicalU32x4 { count: *count },
                )
            }
            PackedIntegerPrimitive::BitAndU32x4 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::BitAndU32x4,
            ),
            PackedIntegerPrimitive::BitAndNotU32x4 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::BitAndNotU32x4,
            ),
            PackedIntegerPrimitive::BitXorU32x4 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::BitXorU32x4,
            ),
            PackedIntegerPrimitive::BitOrU32x4 => crate::body::PackedIntegerOperation::Binary(
                PackedIntegerBinaryOperation::BitOrU32x4,
            ),
            PackedIntegerPrimitive::Dot1F32x8 => crate::body::PackedIntegerOperation::FloatBinary(
                semantic_vocabulary::PackedFloatBinaryOperation::Dot1F32x8,
            ),
            PackedIntegerPrimitive::Dot1F32x64 => {
                crate::body::PackedIntegerOperation::FloatTernary(
                    semantic_vocabulary::PackedFloatTernaryOperation::Dot1F32x64,
                )
            }
            PackedIntegerPrimitive::Dot4F32x1024x2048 => {
                crate::body::PackedIntegerOperation::FloatTernary(
                    semantic_vocabulary::PackedFloatTernaryOperation::Dot4F32x1024x2048,
                )
            }
        };
        let free = self.machine_lifetimes(target);
        let mut bound = crate::read::regions::Substitution::new();
        let mut operands = Vec::with_capacity(arguments.len());
        for (position, argument) in arguments.iter().enumerate() {
            let declared = signature.parameters[position];
            let borrowed = &signature.borrowed[position];
            let contextual = self.argument_context(declared, &free, &bound);
            let (mut lent, _) = self.lent(id, slots, *argument, borrowed, contextual)?;
            lent.result = self.borrowed_argument_type(id, slots, &lent, contextual, borrowed)?;
            let ExpressionKind::Borrow { place, .. } = &lent.kind else {
                return Err(refuse_at(
                    id,
                    Unserved::Typing("packed operand without a shared loan"),
                ));
            };
            let actual = self.loan_regions(id, slots, place)?;
            self.unify_regions(id, &free, borrowed.regions, actual, &mut bound)?;
            if let Some(actual) = lent.result {
                self.unify(id, &free, declared, actual, &mut bound)?;
            }
            let expected = self.substitute(declared, &bound);
            if !self.same_type(lent.result, expected) {
                return Err(self.mistyped(
                    id,
                    argument_source(&lent),
                    crate::read::rejections::Destination::Parameter,
                    Some(expected),
                    lent.result,
                    "packed operation operand",
                ));
            }
            operands.push(lent);
        }
        self.check_lent_actuals(id, slots, &operands)?;
        Ok(Expression {
            source,
            call_context: None,
            result: signature.result,
            kind: ExpressionKind::PackedInteger {
                operation,
                operands,
            },
        })
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn call_from(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        target: SymbolHandle,
        arguments: &[ExpressionHandle],
        source: SourceOrigin,
        expected: Option<crate::body::ValueType>,
        selection: Option<StaticMachineTarget>,
    ) -> Checked<Expression> {
        self.call_from_in_slot(
            id, slots, None, target, arguments, source, expected, selection,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn call_from_in_slot(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        slot: Option<SymbolHandle>,
        target: SymbolHandle,
        arguments: &[ExpressionHandle],
        source: SourceOrigin,
        expected: Option<crate::body::ValueType>,
        selection: Option<StaticMachineTarget>,
    ) -> Checked<Expression> {
        if selection.is_some_and(|selection| selection.target != target) {
            return Err(refuse_at(
                id,
                Unserved::Call("static call changed its selected target"),
            ));
        }
        if !target.is_valid() {
            return Err(refuse_at(id, Unserved::Spelling("callee without a symbol")));
        }
        // Resolve executable entries to their machine owner. Trait requirements
        // also use state symbols, but keep their own signature identity.
        let target = if self.typed.machine_by_own_or_state_symbol(target).is_some() {
            self.call_target_symbol(id, target)?
        } else {
            target
        };
        match selection {
            Some(selection) => {
                let occurrence = self
                    .typed
                    .authored_declaration_selections()
                    .get(selection.occurrence)
                    .ok_or_else(|| {
                        refuse_at(
                            id,
                            Unserved::Call("static call argument lost its authored selection"),
                        )
                    })?;
                self.visible_to_from(id, target, Some(*occurrence))?;
            }
            None => self.visible_to(id, target)?,
        }
        if let Some(fence) = self.atomic_fence(id, slots, target, arguments, source)? {
            return Ok(fence);
        }
        if let Some(observation) = self.byte_observation(id, slots, target, arguments, source)? {
            return Ok(observation);
        }
        if let Some((boundary, signature)) =
            self.read_slot_boundary_declaration(id, slot, target)?
        {
            return self.call_with_signature(
                id,
                slots,
                (
                    CallTarget::Boundary {
                        boundary,
                        installed_interrupt: None,
                    },
                    None,
                ),
                signature,
                arguments,
                source,
                expected,
            );
        }
        // The callee's formals are the arguments' expected types, so its
        // signature is read first; reading order is not evaluation order.
        if let Some(applied) = self.inherited_application_arguments(id, target)? {
            let callee = self.application(
                id,
                target,
                ApplicationTypes::Machine(applied.types, applied.type_sources),
            )?;
            let operands = self.const_operands(id, slots, &applied.values, source)?;
            self.call_of_values(
                id,
                slots,
                (callee.into(), None),
                arguments,
                source,
                expected,
                &operands,
                &applied.const_sources,
            )
        } else {
            let boundary_provider = selection.and_then(|selected| {
                let parameter = self.typed.data_type_parameter_by_symbol(selected.binder)?;
                let crate::source_state::data::TypeParameterKind::Machine {
                    contract:
                        crate::source_state::data::MachineParameterContract::Nominal {
                            trait_definition,
                            requirement,
                            ..
                        },
                } = &parameter.kind
                else {
                    return None;
                };
                self.typed
                    .trait_definition_by_symbol(*trait_definition)
                    .filter(|owner| owner.is_boundary)?;
                Some((*trait_definition, *requirement))
            });
            let callee = if let Some((declaring_trait, required)) = boundary_provider
                && let Some(declared) = self.typed.machine_by_symbol(target)
                && let Some((owner, conformed)) = self.conformer_requirement(id, declared)?
                && owner == declaring_trait
                && self.applies_requirement(conformed.symbol, required)
            {
                self.provider(target, owner, conformed.symbol)?
            } else {
                self.machine(target)?
            };
            self.call_of(
                id,
                slots,
                (callee.into(), None),
                arguments,
                source,
                expected,
            )
        }
    }

    /// A lexical helper uses its enclosing declaration's exact static binders.
    /// The same tuple reader handles both explicit and inherited applications.
    pub(super) fn inherited_application_arguments(
        &mut self,
        id: MachineId,
        target: SymbolHandle,
    ) -> Checked<Option<crate::read::applications::ApplicationArguments<'t>>> {
        if !self.checking_generic_entry(id) {
            return Ok(None);
        }
        let Some(caller) = self.symbols.get(id).copied() else {
            return Ok(None);
        };
        let Some(machine) = self.typed.machine_by_symbol(target) else {
            return Ok(None);
        };
        let parameters = self.typed.machine_type_parameters(machine);
        // Siblings and recursive helpers inherit the same declarations too.
        // Match those declarations, rather than requiring the caller to own
        // the callee; ordinary visibility still controls which helper is callable.
        if (parameters.is_empty() && !self.shares_enclosing_map(id, target))
            || !machine.conformance_bounds.is_empty()
            || !parameters.iter().all(|parameter| {
                self.typed.symbols.get(parameter.symbol).parent != target
                    && self
                        .typed
                        .declaration_type_parameters(caller)
                        .iter()
                        .any(|actual| actual == parameter)
            })
        {
            return Ok(None);
        }
        // The theorem and this lexical step share the very same mathematical
        // binders. Its open declaration checks the step at those binders.
        if self.open_type_template(machine) && self.in_named_law(machine) {
            return Ok(None);
        }
        self.application_arguments(
            id,
            caller,
            target,
            StaticMachineApplicationHandle::invalid(),
            &[],
        )
        .map(Some)
    }

    /// Resolve the same exact entry identity for direct and selected calls.
    /// Selection decides which contract is exposed; it does not change which
    /// source machine owns this entry state.
    pub(in crate::read) fn call_target_symbol(
        &self,
        id: MachineId,
        target: SymbolHandle,
    ) -> Checked<SymbolHandle> {
        Ok(match self.typed.symbols.get(target).kind {
            SymbolKind::Machine => target,
            SymbolKind::State => {
                let parent = self.typed.symbols.get(target).parent;
                let (_, state) = self.declaration(id, parent)?;
                if state.symbol != target {
                    return Err(crate::read::rejections::call_inside_a_machine_body(id));
                }
                parent
            }
            other => {
                return Err(refuse_at(id, Unserved::Call(symbol_kind(other))));
            }
        })
    }
}
